import OMAStatements.S_mo_67701
import Mathlib
open CategoryTheory ContinuousLinearMap OMA.S_mo_67701

theorem OMA.solution : type_of% @OMA.S_mo_67701.main := by
  let e : coyoneda.obj (Opposite.op scalar) ≅ dual := NatIso.ofComponents
    (fun H => (adjoint (𝕜 := ℂ) (E := ℂ) (F := H.carrier)).toEquiv.toIso) (by
      intro H K f
      apply ConcreteCategory.hom_ext
      intro p
      exact adjoint_comp (show H.carrier →L[ℂ] K.carrier from f) (show ℂ →L[ℂ] H.carrier from p))
  refine ⟨e, ?_, ?_⟩
  · exact adjoint_id (𝕜 := ℂ) (E := ℂ)
  · intro H
    refine ⟨⟨?_, ?_⟩, InnerProductSpace.toDual ℂ H.carrier, fun x y => InnerProductSpace.toDual_apply_apply, ?_⟩
    · intro p q h
      apply ContinuousLinearMap.ext
      intro z
      calc
        p z = p (z • (1 : ℂ)) := by simp
        _ = z • p 1 := p.map_smul z 1
        _ = z • q 1 := congrArg (z • ·) h
        _ = q z := by rw [← q.map_smul]; simp
    · intro x
      exact ⟨(ContinuousLinearMap.id ℂ ℂ).smulRight x, by simp⟩
    · intro p
      change adjoint (show ℂ →L[ℂ] H.carrier from p) = _
      apply ContinuousLinearMap.ext
      intro y
      simpa [InnerProductSpace.toDual_apply_apply] using (adjoint_inner_right (show ℂ →L[ℂ] H.carrier from p) 1 y)
