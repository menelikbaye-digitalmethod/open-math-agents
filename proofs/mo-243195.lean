import OMAStatements.S_mo_243195
import Mathlib
open MeasureTheory OMA.S_mo_243195

theorem OMA.solution : type_of% @OMA.S_mo_243195.main := by
  intro X Y _ _ _ _ _ _ _ _ μ ν _ _ e he K hK a
  let T : C(Y, ℝ) ≃ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun f => f.comp ⟨e, e.continuous⟩
      invFun := fun f => f.comp ⟨e.symm, e.symm.continuous⟩
      left_inv := by intro f; ext y; change f (e (e.symm y)) = f y; rw [e.apply_symm_apply]
      right_inv := by intro f; ext x; change f (e.symm (e x)) = f x; rw [e.symm_apply_apply]
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨T, fun _ _ => rfl, ?_⟩
  intro f
  have h (x : X) : (∫ y, K (dist x y) * T f y ∂μ) = ∫ y, K (dist (e x) y) * f y ∂ν := by
    have emb := e.toHomeomorph.measurableEmbedding
    convert he.integral_comp emb (fun y => K (dist (e x) y) * f y) using 1
    simp [T, e.dist_eq]
  constructor
  · intro hf x
    rw [h]; exact hf (e x)
  · intro hf y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← h]; exact hf x
