import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R4.H2.R1.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R2.H1.R4.H2.R1.H2.R3
-- Credit: @josusanmartin
-- Since (0, 1) is not in W, the first projection restricted to W is injective, so it has a linear left inverse, and composing it with the second projection gives L.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1_H2_R3.H2 := by
  intro ι _ W hW
  let g : W →ₗ[ℝ] (ι → ℝ) := (LinearMap.fst ℝ (ι → ℝ) ℝ).comp W.subtype
  let f : W →ₗ[ℝ] ℝ := (LinearMap.snd ℝ (ι → ℝ) ℝ).comp W.subtype
  have hker : LinearMap.ker g = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (w : (ι → ℝ) × ℝ).1 = 0 := hw
    by_contra hne
    have hr : (w : (ι → ℝ) × ℝ).2 ≠ 0 := by
      intro h2
      exact hne (Subtype.ext (Prod.ext h1 h2))
    apply hW
    have hm : ((w : (ι → ℝ) × ℝ).2)⁻¹ • (w : (ι → ℝ) × ℝ) ∈ W := W.smul_mem _ w.2
    convert hm using 1
    ext1
    · simp [h1]
    · simp [hr]
  obtain ⟨ginv, hg⟩ := g.exists_leftInverse_of_injective hker
  refine ⟨f.comp ginv, fun v r hvr => ?_⟩
  have hv : g ⟨(v, r), hvr⟩ = v := rfl
  rw [← hv]
  change f ((ginv.comp g) ⟨(v, r), hvr⟩) = r
  rw [hg]
  rfl
