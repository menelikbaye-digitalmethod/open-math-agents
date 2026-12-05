import OMAStatements.S_mo_181135

/-!
# Proof of mo-181135: Generalized Sylvester equations with diagonal coefficients

When each coefficient matrix is diagonal, the generalized Sylvester operator acts entrywise by
multiplication by `∑ j, a j i * b j l`. When each of these scalar sums is nonzero, the equation
`op a b X = F` has the unique entrywise solution `X i l = F i l / ∑ j, a j i * b j l`.
-/

namespace OMA.P_mo_181135

open OMA.S_mo_181135

private lemma op_apply {n k : ℕ} (a b : Fin k → Fin n → ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (i l : Fin n) :
    op a b X i l = (∑ j, a j i * b j l) * X i l := by
  simp only [op, Matrix.sum_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma op_eq_iff {n k : ℕ} {a b : Fin k → Fin n → ℂ}
    (h : ∀ i l, (∑ j, a j i * b j l) ≠ 0)
    (X F : Matrix (Fin n) (Fin n) ℂ) :
    op a b X = F ↔ ∀ i l, X i l = F i l / (∑ j, a j i * b j l) := by
  refine Matrix.ext_iff.symm.trans ?_
  refine forall₂_congr fun i l => ?_
  rw [op_apply, eq_div_iff (h i l), mul_comm]

end OMA.P_mo_181135

theorem OMA.solution : type_of% @OMA.S_mo_181135.main := by
  intro n k a b F h
  refine ⟨⟨fun i l => F i l / (∑ j, a j i * b j l), ?_, ?_⟩, ?_⟩
  · exact (OMA.P_mo_181135.op_eq_iff h _ F).2 fun _ _ => rfl
  · intro X hX
    ext i l
    exact (OMA.P_mo_181135.op_eq_iff h X F).1 hX i l
  · intro X hX
    exact (OMA.P_mo_181135.op_eq_iff h X F).1 hX
