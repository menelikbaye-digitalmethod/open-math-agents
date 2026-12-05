import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R3.H1
-- Credit: @andrewleber

open Filter Set
open scoped Topology
namespace OMA.FiniteJetAbscissa
theorem nonzero_branch_abscissa {b : ℕ → ℂ} {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {s | 1/2 < s.re})
    (hr : ∀ s : ℂ, 3/2 < s.re → F s * G s = LSeries b s)
    (hG : ∀ s : ℂ, 3/2 < s.re → G s ≠ 0)
    (hn : ∃ z : ℂ, 1/2 < z.re ∧ F z ≠ 0) :
    LSeries.abscissaOfAbsConv b < (2 : ℂ).re := by
  by_contra hab
  have hz (s : ℂ) (hl : 3/2 < s.re) (hu : s.re < 2) : F s = 0 := by
    have hnons : ¬ LSeriesSummable b s := by
      intro h
      exact hab (h.abscissaOfAbsConv_le.trans_lt (by simpa using (EReal.coe_lt_coe_iff.mpr hu)))
    have hzero : LSeries b s = 0 := tsum_eq_zero_of_not_summable hnons
    exact (mul_eq_zero.mp ((hr s hl).trans hzero)).resolve_right (hG s hl)
  have hnbr : F =ᶠ[𝓝 (7/4:ℂ)] 0 := by
    have hl : ∀ᶠ s : ℂ in 𝓝 (7/4:ℂ), 3/2 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 3/2 < (7/4:ℂ).re)
    have hu : ∀ᶠ s : ℂ in 𝓝 (7/4:ℂ), s.re < 2 :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by norm_num : (7/4:ℂ).re < 2)
    filter_upwards [hl, hu] with s h₁ h₂ using hz s h₁ h₂
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq (g := (0 : ℂ → ℂ))
    (fun z _ => analyticAt_const) (convex_halfSpace_re_gt _).isPreconnected
    (show (7/4:ℂ) ∈ {s : ℂ | 1/2 < s.re} by change 1/2 < (7/4:ℂ).re; norm_num) hnbr
  obtain ⟨z, hz, hne⟩ := hn
  exact hne (heq hz)

end OMA.FiniteJetAbscissa

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3.H1 := by
  intro K _ _ _ E _ F hf hr hn
  apply OMA.FiniteJetAbscissa.nonzero_branch_abscissa hf hr _ hn
  intro s hs
  exact pow_ne_zero _ (inv_ne_zero
    (OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3.gamma_ne (by linarith)))
