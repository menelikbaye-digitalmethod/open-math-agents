import OMAStatements.S_oeis_a070864

open OMA.S_oeis_a070864

-- Block k starts at k * (k + 2) and ends at offset 2 * k + 2.
private def blockValue (k d : ℕ) : ℕ :=
  if d ≤ 2 ∨ d % 2 = 0 then 2 * k + 1 else 2 * k + 3

private theorem block_formula : ∀ n, 1 ≤ n → ∀ k d,
    n = k * k + 2 * k + d → d ≤ 2 * k + 2 → a n = blockValue k d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro pos k d eq bound
    cases k with
    | zero =>
      have h : n = d := by simpa using eq
      subst n
      interval_cases d <;> simp [a, blockValue]
      omega
    | succ j =>
      have square : (j + 1) * (j + 1) = j * j + 2 * j + 1 := by ring
      change n = (j + 1) * (j + 1) + 2 * (j + 1) + d at eq
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have recurse (b e x : ℕ) (hv : a (m + 2) = x) (hx : 0 < x ∧ x < m + 3)
          (h : m + 3 - x = b * b + 2 * b + e) (he : e ≤ 2 * b + 2) :
          a (m + 3) = 2 + blockValue b e := by
        rw [a, dif_pos (by simpa only [hv] using hx), hv,
          ih _ (by omega) (by omega) b e h he]
      cases d with
      | zero =>
        have hv := ih (m + 2) (by omega) (by omega) j (2 * j + 2) (by omega) (by omega)
        simp only [blockValue, if_pos (Or.inr (by omega : (2 * j + 2) % 2 = 0))] at hv
        rw [recurse j 2 _ hv (by omega) (by omega) (by omega)]
        simp [blockValue]
        omega
      | succ e =>
        have hv := ih (m + 2) (by omega) (by omega) (j + 1) e (by omega) (by omega)
        by_cases low : e ≤ 2 ∨ e % 2 = 0
        · simp only [blockValue, if_pos low] at hv
          by_cases inside : e + 1 ≤ 2 * j + 2
          · rw [recurse j (e + 1) _ hv (by omega) (by omega) inside]
            unfold blockValue
            split_ifs <;> omega
          · rw [recurse (j + 1) (e - 2 * j - 2) _ hv (by omega) (by omega) (by omega)]
            unfold blockValue
            split_ifs <;> omega
        · simp only [blockValue, if_neg low] at hv
          rw [recurse j (e - 1) _ hv (by omega) (by omega) (by omega)]
          unfold blockValue
          split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a070864.main := by
  intro n hn
  dsimp only
  set k := Nat.sqrt (n + 1) - 1
  have hs : 2 ≤ Nat.sqrt (n + 1) := Nat.le_sqrt.mpr (by omega)
  have hk : Nat.sqrt (n + 1) = k + 1 := by omega
  have lower := Nat.sqrt_le' (n + 1)
  have upper := Nat.lt_succ_sqrt' (n + 1)
  rw [hk, show (k + 1) ^ 2 = k * k + 2 * k + 1 by ring] at lower
  rw [hk, Nat.succ_eq_add_one, show (k + 1 + 1) ^ 2 = k * k + 4 * k + 4 by ring] at upper
  have start : k * (k + 2) = k * k + 2 * k := by ring
  rw [block_formula n (by omega) k (n - k * (k + 2)) (by omega) (by omega)]
  unfold blockValue
  split_ifs <;> omega
