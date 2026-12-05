import OMAStatements.S_mo_208467
import Mathlib
open OMA.S_mo_208467

theorem OMA.solution : type_of% @OMA.S_mo_208467.main := by
  intro n k
  let V : Matrix (Fin (n+2) ⊕ Fin (k+1)) (Fin (n+2)) ℂ :=
    Matrix.fromRows 0 (Matrix.single 0 0 1)
  refine ⟨V, ?_, ?_, ?_⟩
  · unfold IsTangent
    ext i j
    simp [standardFrame, V, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type]
  · intro h
    have hh := congrArg (fun A => A (Sum.inr 0) 0) h
    simpa [V, Matrix.single_apply] using hh
  · apply Matrix.det_eq_zero_of_column_eq_zero (1 : Fin (n+2))
    intro i
    have hz : ∀ a, V a (1 : Fin (n+2)) = 0 := by
      intro a
      cases a with
      | inl a => simp [V]
      | inr a => simp [V, Matrix.single_apply, Fin.ne_of_val_ne]
    simp [Matrix.mul_apply, hz]
