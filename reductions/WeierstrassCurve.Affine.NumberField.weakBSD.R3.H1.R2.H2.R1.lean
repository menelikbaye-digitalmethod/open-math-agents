import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2

/-!
Separate the reality of the regularized central logarithmic derivative
from the symmetry of its derivative. The first input can use complex
conjugation of the registered series, independently of reflection. Neither
input specifies a conductor or a root number. The differential symmetry
extends by the identity theorem; integrating on a small disk recovers the
exponential reflection and fixes its sign from the central order.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1

open Filter Set
open scoped Topology

private lemma reflect_tendsto : Tendsto (fun z : ℂ ↦ 2-z) (𝓝 (1 : ℂ)) (𝓝 (1 : ℂ)) := by
  have h : ContinuousAt (fun z : ℂ ↦ 2-z) 1 := by fun_prop
  convert h.tendsto using 2
  norm_num

private lemma reflect_deriv (z : ℂ) : HasDerivAt (fun w : ℂ ↦ 2-w) (-1) z :=
  (hasDerivAt_id z).const_sub (2 : ℂ)

private lemma locally_constant {P : ℂ → ℂ}
    (h : ∀ᶠ z in 𝓝 (1 : ℂ), HasDerivAt P 0 z) : ∀ᶠ z in 𝓝 (1 : ℂ), P z = P 1 := by
  obtain ⟨r, hr, hs⟩ := Metric.eventually_nhds_iff_ball.mp h
  have he : EqOn P (fun _ ↦ P 1) (Metric.ball (1 : ℂ) r) := by
    apply Metric.isOpen_ball.eqOn_of_deriv_eq (x := (1 : ℂ)) (convex_ball _ _).isPreconnected
    · exact fun z hz ↦ (hs z hz).differentiableAt.differentiableWithinAt
    · exact differentiableOn_const _
    · intro z hz
      rw [(hs z hz).deriv, deriv_const]
    · exact Metric.mem_ball_self hr
    · rfl
  exact Filter.mem_of_superset (Metric.ball_mem_nhds (1 : ℂ) hr) fun z hz ↦ he hz

private lemma symmetry_to_constancy {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 1) (h0 : G 1 ≠ 0)
    (hs : ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2-z)) :
    ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = 2 * logDeriv G 1 := by
  let q := logDeriv G
  let P (z : ℂ) := q z + q (2-z)
  have hq : AnalyticAt ℂ q 1 := hG.deriv.div hG h0
  have hcenter : (2 : ℂ) - 1 = 1 := by norm_num
  have hq' : AnalyticAt ℂ q ((2 : ℂ)-1) := hcenter.symm ▸ hq
  have hp : AnalyticAt ℂ P 1 := hq.add (hq'.comp (by fun_prop))
  have hd : ∀ᶠ z in 𝓝 (1 : ℂ), HasDerivAt P (deriv q z - deriv q (2-z)) z := by
    have ev : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ q z :=
      hq.eventually_analyticAt.mono fun _ h ↦ h.differentiableAt
    filter_upwards [ev, reflect_tendsto.eventually ev] with z hz hr
    have hr' : HasDerivAt (fun w : ℂ ↦ q (2-w)) (-deriv q (2-z)) z := by
      simpa only [mul_neg, mul_one, Function.comp_def] using hr.hasDerivAt.comp z (reflect_deriv z)
    change HasDerivAt (q + fun w : ℂ ↦ q (2-w)) (deriv q z - deriv q (2-z)) z
    simpa only [sub_eq_add_neg] using hz.hasDerivAt.add hr'
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv P z = 0 := by
    apply (hs.and_eventually (hd.filter_mono nhdsWithin_le_nhds)).mono
    intro z ⟨hz, hd'⟩
    rw [hd'.deriv, show deriv q z = deriv q (2-z) from hz, sub_self]
  have hzero := hp.deriv.frequently_zero_iff_eventually_zero.mp hfreq
  have heq := locally_constant (by
    filter_upwards [hp.eventually_analyticAt, hzero] with z hz hz0
    exact hz.differentiableAt.hasDerivAt.congr_deriv hz0 : ∀ᶠ z in 𝓝 (1 : ℂ), HasDerivAt P 0 z)
  filter_upwards [heq] with z hz
  simpa only [P, q, hcenter, two_mul] using hz

private lemma unit_reflection {G : ℂ → ℂ} {c : ℂ} (hG : AnalyticAt ℂ G 1) (h0 : G 1 ≠ 0)
    (hlog : ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = c) :
    ∀ᶠ z in 𝓝 (1 : ℂ), G z = Complex.exp (c * (z - 1)) * G (2-z) := by
  let H (z : ℂ) := Complex.exp (c * (z-1)) * G (2-z)
  have evD : ∀ᶠ z in 𝓝 (1 : ℂ), DifferentiableAt ℂ G z := hG.eventually_analyticAt.mono fun _ h => h.differentiableAt
  have evN : ∀ᶠ z in 𝓝 (1 : ℂ), G z ≠ 0 := hG.continuousAt.eventually_ne h0
  have ev : ∀ᶠ z in 𝓝 (1 : ℂ), HasDerivAt (fun z ↦ G z / H z) 0 z ∧ H z ≠ 0 := by
    filter_upwards [evD, reflect_tendsto.eventually evD, evN, reflect_tendsto.eventually evN, hlog] with z hd he hn hne hl
    have he' : HasDerivAt (fun w : ℂ ↦ c * (w-1)) c z := by simpa using ((hasDerivAt_id z).sub_const 1).const_mul c
    have hdExp := he'.cexp
    have hdR : HasDerivAt (fun w ↦ G (2-w)) (-deriv G (2-z)) z := by
      simpa only [mul_neg, mul_one, Function.comp_def] using he.hasDerivAt.comp z (reflect_deriv z)
    have hHd : HasDerivAt H (Complex.exp (c*(z-1))*c*G (2-z) +
        Complex.exp (c*(z-1)) * (-deriv G (2-z))) z := hdExp.mul hdR
    have hHne : H z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hne
    refine ⟨?_, hHne⟩
    simp only [logDeriv_apply] at hl
    have hc' : deriv G z * G (2-z) + deriv G (2-z) * G z = c * G z * G (2-z) := by
      field_simp [hn, hne] at hl
      linear_combination hl
    have heq : (deriv G z * H z - G z * (Complex.exp (c * (z - 1)) * c * G (2-z) +
        Complex.exp (c * (z - 1)) * -deriv G (2-z))) / H z ^ 2 = 0 := by
      apply div_eq_zero_iff.mpr
      left
      unfold H
      linear_combination Complex.exp (c*(z-1)) * hc'
    exact heq ▸ hd.hasDerivAt.div hHd hHne
  have h1 : G 1 / H 1 = 1 := by simp [H, h0, show (2:ℂ)-1=1 by norm_num]
  filter_upwards [locally_constant (ev.mono fun _ h ↦ h.1), ev] with z hz hn
  rw [h1] at hz
  exact (div_eq_iff hn.2).mp hz |>.trans (one_mul _)

private lemma reflection_of_normal_unit {F G : ℂ → ℂ} {n : ℕ} {c : ℂ}
    (hG : AnalyticAt ℂ G 1) (h0 : G 1 ≠ 0)
    (hF : F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z-1)^n * G z)
    (hlog : ∀ᶠ z in 𝓝 (1 : ℂ), logDeriv G z + logDeriv G (2-z) = c) :
    ∀ᶠ z in 𝓝 (1 : ℂ), F z = (-1 : ℂ)^n * Complex.exp (c*(z-1)) * F (2-z) := by
  have hU := unit_reflection hG h0 hlog
  filter_upwards [hF, reflect_tendsto.eventually hF, hU] with z hz hzr hg
  rw [hz, hzr, hg, show (2-z) - 1 = (-1) * (z - 1) by ring, mul_pow]
  have h : (-1 : ℂ)^n * (-1)^n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (- (z-1)^n * Complex.exp (c*(z-1)) * G (2-z)) * h

private lemma unique_branch {F G Q L : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {s | 1 / 2 < s.re}) (hG : AnalyticOnNhd ℂ G {s | 1 / 2 < s.re})
    (hQ : ∀ s, 3 / 2 < s.re → Q s ≠ 0)
    (hFL : ∀ s, 3 / 2 < s.re → F s * Q s = L s)
    (hGL : ∀ s, 3 / 2 < s.re → G s * Q s = L s) : F =ᶠ[𝓝 (1 : ℂ)] G := by
  have he : F =ᶠ[𝓝 (2 : ℂ)] G := by
    filter_upwards [(Complex.isOpen_re_gt (3/2)).mem_nhds (by norm_num : 3/2 < (2 : ℂ).re)] with z hz
    exact mul_right_cancel₀ (hQ z hz) ((hFL z hz).trans (hGL z hz).symm)
  have he' := hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt _).isPreconnected
    (show 1/2 < (2 : ℂ).re by norm_num) he
  exact Filter.mem_of_superset ((Complex.isOpen_re_gt (1/2)).mem_nhds
    (by norm_num : 1/2 < (1 : ℂ).re)) he'

/-- Reality of the central logarithmic derivative after stripping the zero. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 →
    (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z-1)^n * G z) → (logDeriv G 1).im = 0

/-- Symmetry of the derivative of the regular part of the logarithmic derivative. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),
    AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →
    AnalyticAt ℂ G 1 → G 1 ≠ 0 → (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z-1)^n * G z) →
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), deriv (logDeriv G) z = deriv (logDeriv G) (2-z)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2.H2 := by
  intro realPart diffSym K _ _ _ E _
  classical
  let Q (s : ℂ) := ((Complex.Gammaℂ s)⁻¹)^Module.finrank ℚ K
  have hQ (s : ℂ) (hs : 3/2 < s.re) : Q s ≠ 0 := by
    have hre : 0 < s.re := lt_trans (by norm_num) hs
    have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    unfold Q
    apply pow_ne_zero _ (inv_ne_zero ?_)
    rw [Complex.Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (.inl hπ)))
      (Complex.Gamma_ne_zero_of_re_pos hre)
  by_cases hex : ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1/2 < s.re} ∧
      ∀ s, 3/2 < s.re → F s * Q s = E.LSeries s
  · obtain ⟨F, hF, hseries⟩ := hex
    have transfer (a : ℝ) (ε : ℂ)
        (h : ∀ᶠ z in 𝓝 (1 : ℂ), F z = ε * Complex.exp ((a : ℂ)*(1-z)) * F (2-z)) :
        ∀ (F' : ℂ → ℂ), AnalyticOnNhd ℂ F' {s | 1/2 < s.re} →
          (∀ s, 3/2 < s.re → F' s * Q s = E.LSeries s) →
          ∃ᶠ z in 𝓝[≠] (1 : ℂ), F' z = ε * Complex.exp ((a : ℂ)*(1-z)) * F' (2-z) := by
      intro F' hF' hseries'
      have he := unique_branch hF' hF hQ hseries' hseries
      apply Filter.Eventually.frequently
      apply eventually_nhdsWithin_of_eventually_nhds
      filter_upwards [h, he, reflect_tendsto.eventually he] with z hz h₁ h₂
      rw [h₁, h₂, hz]
    by_cases hzero : ∀ᶠ z in 𝓝 (1 : ℂ), F z = 0
    · refine ⟨0, 1, transfer 0 1 ?_⟩
      filter_upwards [hzero, reflect_tendsto.eventually hzero] with z hz hr
      rw [hz, hr, mul_zero]
    · have hAn := hF 1 (by norm_num : 1/2 < (1 : ℂ).re)
      obtain ⟨n, G, hG, hGn, hg⟩ := hAn.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hzero
      simp only [smul_eq_mul] at hg
      let c := 2 * logDeriv G 1
      have hi := realPart K E F G n hF hseries hG hGn hg
      have hc : (c.re : ℂ) = c := by
        have hci : c.im = 0 := by simp [c, Complex.mul_im, hi]
        simpa only [hci, Complex.ofReal_zero, zero_mul, add_zero] using Complex.re_add_im c
      have hf := reflection_of_normal_unit hG hGn hg
        (symmetry_to_constancy hG hGn (diffSym K E F G n hF hseries hG hGn hg))
      refine ⟨-c.re, (-1:ℂ)^n, transfer _ _ ?_⟩
      filter_upwards [hf] with z hz
      simpa only [Complex.ofReal_neg, hc, show -c*(1-z) = c*(z-1) by ring] using hz
  · exact ⟨0, 1, fun F hF hseries ↦ (hex ⟨F, hF, hseries⟩).elim⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1
