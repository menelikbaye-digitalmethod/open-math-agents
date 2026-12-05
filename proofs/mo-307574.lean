import OMAStatements.S_mo_307574

open OMA.S_mo_307574
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_307574.main := by
  intro n k s p _ A U _ _
  let T := correction p A U
  let R := residual A U
  let S := LinearMap.range T
  obtain ⟨W, hW⟩ := S.starProjection_apply_mem R
  refine ⟨W, ?_⟩
  change (∀ B, ⟪R - T W, T B⟫_ℝ = 0) ∧ _ ∧ _
  have horth : ∀ z ∈ S, ⟪R - T W, z⟫_ℝ = 0 := by
    intro z hz
    rw [hW]
    exact Submodule.starProjection_inner_eq_zero R z hz
  have hpyth (B) : ‖R - T B‖ ^ 2 = ‖R - T W‖ ^ 2 + ‖T W - T B‖ ^ 2 := by
    have ho := horth _ (S.sub_mem (LinearMap.mem_range_self T W) (LinearMap.mem_range_self T B))
    have eqn := (norm_add_sq_eq_norm_sq_add_norm_sq_iff_real_inner_eq_zero _ _).2 ho
    rw [show R - T W + (T W - T B) = R - T B by abel] at eqn
    simpa only [pow_two] using eqn
  refine ⟨fun B => horth _ (LinearMap.mem_range_self T B), hpyth, ?_⟩
  change ‖R - T W‖ < ‖R‖ ↔ T W ≠ 0
  have h0 := hpyth 0
  simp only [map_zero, sub_zero] at h0
  constructor
  · rintro h hz
    simpa [hz] using h
  · intro hn
    nlinarith [norm_pos_iff.mpr hn, norm_nonneg R, norm_nonneg (R - T W),
      sq_pos_of_pos (norm_pos_iff.mpr hn)]
