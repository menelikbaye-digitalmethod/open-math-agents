import OMAStatements.S_oeis_a191668

/-! L. Edson Jeffery's dispersion formula (OEIS A191668), first proved in PR #25801.
Count the omitted residue class to invert the row index. Along a row, the
coordinate 3v − 2 is multiplied by four at each step. -/

open OMA.S_oeis_a191668

private lemma inT_mod (x : ℕ) : InT x ↔ 0 < x ∧ x % 4 ≠ 2 := by
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun e => h (x / 4 + 1) (by omega) (by omega)⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun m hm he => h (by omega)⟩

private lemma row_start (n : ℕ) (hn : 1 ≤ n) : t n = (4*n+1)/3 := by
  classical
  have count (m : ℕ) : Nat.count InT m = m - 1 - (m+1)/4 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.count_succ, ih, inT_mod]
      split <;> omega
  let v := (4*n+1)/3
  have hv : InT v := (inT_mod _).2 (by dsimp [v]; constructor <;> omega)
  have rank : Nat.count InT v = n-1 := by rw [count]; dsimp [v]; omega
  unfold t
  rw [← rank]
  exact Nat.nth_count hv

private lemma along_row (j v : ℕ) (hv : 0 < v) :
    3 * ((s^[j] v : ℕ) : ℤ) = (3*v-2)*4^j + 2 := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih (s v) (by unfold s; omega), pow_succ]
    unfold s
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a191668.main := by
  intro n k hn hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [D, Nat.succ_sub_one, row_start n hn, pow_succ]
  rw [← mul_assoc]
  have h := along_row j ((4*n+1)/3) (by omega)
  omega
