import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1
import Mathlib.Analysis.Fourier.Inversion

/-! The functional equation on the central line implies the pointwise inversion
of the explicit theta profile. Passing to logarithmic coordinates makes this a
Fourier uniqueness statement. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1

open MeasureTheory
open scoped FourierTransform BigOperators

/-- Regularity and absolute convergence of the coefficient profile on the central line. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.exp t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.exp t) : ℂ)
    ∀ c : ℝ, 0 < c → Continuous (g c) ∧ Integrable (g c)

/-- The completed transform satisfies its weight-two functional equation on the
central vertical line, at an appropriate positive scale. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.exp t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.exp t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ y : ℝ, 𝓕 (g c) (-y) = ε * 𝓕 (g c) y

lemma eq_of_fourier_eq {f g : ℝ → ℂ} (hfc : Continuous f) (hgc : Continuous g)
    (hf : Integrable f) (hg : Integrable g) (h : 𝓕 f = 𝓕 g) : f = g := by
  have hzero : 𝓕 (f - g) = 0 := by
    ext y
    have hi := (Real.fourierIntegral_convergent_iff (f := f) y).2 hf
    have hj := (Real.fourierIntegral_convergent_iff (f := g) y).2 hg
    calc
      𝓕 (f - g) y = 𝓕 f y - 𝓕 g y := by
        simp only [Real.fourier_eq, Pi.sub_apply, smul_sub, integral_sub hi hj]
      _ = 0 := by rw [h, sub_self]
  have hi : Integrable (𝓕 (f - g)) := by rw [hzero]; exact integrable_zero _ _ _
  have hz := (hfc.sub hgc).fourierInv_fourier_eq (hf.sub hg) hi
  rw [hzero] at hz
  have hz' : 𝓕⁻ (0 : ℝ → ℂ) = 0 := by ext y; simp [Real.fourierInv_eq]
  exact sub_eq_zero.mp (hz'.symm.trans hz).symm

lemma reflect_of_fourier {f : ℝ → ℂ} {ε : ℂ} (hc : Continuous f) (hi : Integrable f)
    (h : ∀ y : ℝ, 𝓕 f (-y) = ε * 𝓕 f y) : ∀ t : ℝ, f (-t) = ε * f t := by
  have hr : Integrable (fun t : ℝ ↦ f (-t)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hi
  have he : 𝓕 (ε • f) = ε • 𝓕 f :=
    VectorFourier.fourierIntegral_const_smul _ _ _ _ _
  have hs : 𝓕 (fun t : ℝ ↦ f (-t)) = 𝓕 (ε • f) := by
    rw [← Real.fourierInv_eq_fourier_comp_neg, he]
    ext y
    simpa only [Real.fourierInv_eq_fourier_neg, Pi.smul_apply, smul_eq_mul] using h y
  exact fun t ↦ congrFun (eq_of_fourier_eq (hc.comp continuous_neg)
    (continuous_const.smul hc) hr (hi.smul ε) hs) t

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1.H2 := by
  intro hr hf K _ _ _ E _
  let d := Module.finrank ℚ K
  let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
    Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
  let θ := fun c x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * x) : ℂ)
  obtain ⟨c, hc, ε, hε, hF⟩ := hf K E
  obtain ⟨hgc, hgi⟩ := hr K E c hc
  let g : ℝ → ℂ := fun t ↦ (Real.exp t : ℂ) * θ c (Real.exp t)
  have hg := reflect_of_fourier (f := g) hgc hgi hF
  refine ⟨c, hc, ε, hε, fun x hx ↦ ?_⟩
  change θ c (1 / x) = (ε * (x : ℂ)^2) * θ c x
  have h := hg (Real.log x)
  change (Real.exp (-(Real.log x)) : ℂ) * θ c (Real.exp (-(Real.log x))) =
    ε * ((Real.exp (Real.log x) : ℂ) * θ c (Real.exp (Real.log x))) at h
  rw [Real.exp_neg, Real.exp_log hx, ← one_div, Complex.ofReal_div, Complex.ofReal_one] at h
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  calc
    θ c (1 / x) = (x : ℂ) * ((1 / (x : ℂ)) * θ c (1 / x)) := by field_simp
    _ = (ε * (x : ℂ)^2) * θ c x := by rw [h]; ring

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1
