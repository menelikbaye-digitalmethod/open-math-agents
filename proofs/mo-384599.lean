import OMAStatements.S_mo_384599
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384599.main := by
  intro H _ _ _ F
  let x := (InnerProductSpace.toDual ℝ H).symm F
  have hx : ∀ v, inner ℝ x v = F v := by
    intro v
    rw [← InnerProductSpace.toDual_apply_apply]
    simp [x]
  refine ⟨fun V _ => V.starProjection x, ?_, ?_⟩
  · intro V _
    have hm : V.starProjection x ∈ V := (V.orthogonalProjectionOnto x).property
    have he : ∀ v ∈ V, inner ℝ (V.starProjection x) v = F v := by
      intro v hv
      have h := (V.mem_orthogonal' _).1 (V.sub_starProjection_mem_orthogonal x) v hv
      rw [inner_sub_left, hx, sub_eq_zero] at h
      exact h.symm
    refine ⟨hm, he, ?_⟩
    intro w hw hh
    have hd := V.sub_mem hw hm
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, hh _ hd, he _ hd, sub_self]
  · intro V W _ _
    have h := (V.starProjection - W.starProjection).le_opNorm x
    simpa [ContinuousLinearMap.sub_apply, x] using h
