import OMAStatements.S_mo_182628

open Polynomial OMA.S_mo_182628

theorem OMA.solution : type_of% @OMA.S_mo_182628.main := by
  intro p a b hp hb hpos hort hrec
  have diag (n : ℕ) : diagonal (p n) = a n := by
    unfold diagonal
    rw [hrec]
    simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, hort]
    cases n <;> simp [hb]
  have step (n : ℕ) : recurrenceRemainder (b n • p (n - 1), p n) = b (n+1) • p (n+1) := by
    simp only [recurrenceRemainder, diag, hrec]
    abel
  have off (n : ℕ) : offDiagonal (b n • p (n - 1), p n) = b (n+1) := by
    rw [offDiagonal, step, smul_mul_assoc, mul_smul_comm]
    simp only [map_smul, smul_eq_mul, hort, if_true, mul_one]
    exact Real.sqrt_mul_self (hpos n).le
  have state (n : ℕ) : polynomials n = (b n • p (n - 1), p n) := by
    induction n with
    | zero => simp [polynomials, hp, hb]
    | succ n ih =>
      simp [polynomials, ih, off, step, smul_smul, (hpos n).ne']
  intro n
  rw [state]
  exact ⟨(diag n).symm, (off n).symm⟩
