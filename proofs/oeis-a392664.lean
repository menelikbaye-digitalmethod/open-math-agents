import OMAStatements.S_oeis_a392664

/- Xin Chen and Yudian Chen, OEIS A392664. First Lean proof in #22059.
   This two-row induction builds on the earlier proofs in #48746 and #55066. -/
open OMA.S_oeis_a392664

private lemma inside (n k : ℕ) (h : 1 < k) (hk : k < n + 1) :
    T (n+1) k = (-3 * ((n : ℤ) + 1) + 3*k + 1) * T n (k-1) +
      (-3*k + 3 + 1) * T n k := by
  simp [T, h.ne', hk.ne, h, hk]

-- Both entries beside an endpoint obey the same affine recurrence.
private lemma edges (n : ℕ) (hn : 2 ≤ n) :
    T (n+1) 2 = 4 - 3*n - 2*T n 2 ∧
    T (n+1) n = 4 - 3*n - 2*T n (n-1) := by
  have b : T n 1 = 1 ∧ T n n = 1 := by
    cases n <;> simp_all [T]
  rw [inside n 2 (by omega) (by omega), inside n n (by omega) (by omega)]
  constructor <;> norm_num [b.1, b.2] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a392664.main := by
  intro r
  induction r using Nat.twoStepInduction with
  | zero => intros; omega
  | one => simp
  | more n ih _ =>
    intro k he lo hi
    by_cases small : n ≤ 2
    · interval_cases n <;> interval_cases k <;> first | decide | exact False.elim ((by decide : ¬ Even 3) he)
    have pos := fun j hj hj' => ih j (by simpa [Nat.even_add_one] using he) hj hj'
    by_cases boundary : k = 1 ∨ k = n + 2
    · simp [T, boundary]
    -- Two substitutions at either edge give E(n+2) = 4 E(n) + 3n - 7.
    have e := edges n (by omega)
    have f := edges (n+1) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at f
    rcases (by omega : k = 2 ∨ k = n+1 ∨ (2 < k ∧ k ≤ n)) with rfl | rfl | ⟨a,b⟩
    · linarith [e.1, f.1, pos 2 (by omega) (by omega)]
    · linarith [e.2, f.2, pos (n-1) (by omega) (by omega)]
    · -- All interior entries of the intervening odd row are nonpositive.
      have neg (j : ℕ) (h : 1 < j) (hj : j ≤ n) : T (n+1) j ≤ 0 := by
        rw [inside n j h (by omega)]
        exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by omega) (pos _ (by omega) (by omega)))
          (mul_nonpos_of_nonpos_of_nonneg (by omega) (pos _ (by omega) hj))
      rw [inside (n+1) k (by omega) (by omega)]
      exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (by push_cast; omega) (neg _ (by omega) (by omega)))
        (mul_nonneg_of_nonpos_of_nonpos (by omega) (neg _ (by omega) b))
