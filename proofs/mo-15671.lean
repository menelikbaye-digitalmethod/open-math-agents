import OMAStatements.S_mo_15671
open Matrix OMA.S_mo_15671
open scoped Kronecker

private theorem kpow {R ι κ : Type} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (a : Matrix ι ι R) (b : Matrix κ κ R) (n : ℕ) :
    (a ⊗ₖ b)^n = (a^n) ⊗ₖ (b^n) := by
  induction n with
  | zero => simp
  | succ k ih => simp only [pow_succ, ih, mul_kronecker_mul]

theorem OMA.solution : type_of% @OMA.S_mo_15671.main := by
  intro R ι κ _ _ _ _ _ u v s t a b n
  unfold coeff
  rw [kpow]
  simp only [Fintype.sum_prod_type, kronecker_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring
