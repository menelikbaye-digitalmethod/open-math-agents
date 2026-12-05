import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic

/-! Split the entire Fourier extension into exponential moments of the logarithmic
profile on each half-line. The positive tail uses large-argument decay of the
kernel, while the negative tail concerns cancellation at small argument. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R1

open Filter MeasureTheory Set
open scoped FourierTransform Topology

private lemma re_mul_real_le (z : ℂ) (t : ℝ) : (z * (t : ℂ)).re ≤ ‖z‖ * |t| := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  calc z.re * t ≤ |z.re * t| := le_abs_self _
    _ ≤ ‖z‖ * |t| := by rw [abs_mul]; gcongr; exact Complex.abs_re_le_norm z

private lemma entire_fourier_of_moments {p : ℝ → ℂ} (hp : Integrable p)
    (hmom : ∀ R : ℝ, 0 ≤ R → Integrable (fun t : ℝ ↦ Real.exp (R * |t|) * ‖p t‖)) :
    ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧ ∀ y : ℝ, H y = 𝓕 p y := by
  let G (z : ℂ) := ∫ t : ℝ, Complex.exp (z * (t : ℂ)) * p t
  have hmeas (z : ℂ) : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (z * (t : ℂ)) * p t) :=
    (show Continuous (fun t : ℝ ↦ Complex.exp (z * (t : ℂ))) by fun_prop).aestronglyMeasurable.mul
      hp.aestronglyMeasurable
  have hG : Differentiable ℂ G := by
    intro z
    apply HasDerivAt.differentiableAt
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (bound := fun t : ℝ ↦ Real.exp ((‖z‖ + 2) * |t|) * ‖p t‖)
      (F := fun w t ↦ Complex.exp (w * (t : ℂ)) * p t)
      (F' := fun w t ↦ (Complex.exp (w * (t : ℂ)) * (t : ℂ)) * p t)
      (Metric.ball_mem_nhds z zero_lt_one)
      (.of_forall hmeas) ?_ ?_ ?_ (hmom _ (by positivity)) ?_).2
    · refine (hmom ‖z‖ (norm_nonneg _)).mono' (hmeas z) (.of_forall fun t ↦ ?_)
      rw [norm_mul, Complex.norm_exp]
      gcongr
      exact re_mul_real_le z t
    · exact (show Continuous (fun t : ℝ ↦ Complex.exp (z * (t : ℂ)) * (t : ℂ)) by
        fun_prop).aestronglyMeasurable.mul hp.aestronglyMeasurable
    · refine .of_forall fun t w hw ↦ ?_
      have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
        calc ‖w‖ = ‖z + (w-z)‖ := by rw [add_sub_cancel]
          _ ≤ ‖z‖ + ‖w-z‖ := norm_add_le _ _
          _ ≤ ‖z‖ + 1 := by linarith only [hdist]
      have he : (w * (t : ℂ)).re ≤ (‖z‖ + 1) * |t| :=
        (re_mul_real_le w t).trans (mul_le_mul_of_nonneg_right hw' (abs_nonneg _))
      have ha : |t| ≤ Real.exp |t| := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
      calc _ ≤ (Real.exp ((‖z‖+1)*|t|) * Real.exp |t|) * ‖p t‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (Real.exp_le_exp.mpr he) ha (abs_nonneg _) (Real.exp_nonneg _)) (norm_nonneg _)
        _ = _ := by rw [← Real.exp_add, show (‖z‖+1)*|t| + |t| = (‖z‖+2)*|t| by ring]
    · refine .of_forall fun t w _ ↦ ?_
      have hd : HasDerivAt (fun v : ℂ ↦ v * (t : ℂ)) (t : ℂ) w := by
        simpa using (hasDerivAt_id w).mul_const (t : ℂ)
      simpa only [Function.comp_def] using
        ((Complex.hasDerivAt_exp (w * (t : ℂ))).comp w hd).mul_const (p t)
  let c : ℂ := (-2 * (Real.pi : ℂ)) * Complex.I
  refine ⟨fun w ↦ G (c*w), fun w ↦ (hG.analyticAt (c*w)).comp (by fun_prop), ?_⟩
  intro y
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  refine .of_forall fun t ↦ ?_
  change Complex.exp (c * (y : ℂ) * (t : ℂ)) * p t =
    Complex.exp ((↑(-2 * Real.pi * t * y) : ℂ) * Complex.I) • p t
  have he : c * (y : ℂ) * (t : ℂ) = (↑(-2 * Real.pi * t * y) : ℂ) * Complex.I := by
    dsimp [c]
    push_cast
    ring
  rw [he, smul_eq_mul]

/-- Positive logarithmic tail, which involves only the large-argument profile. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let p := fun t : ℝ ↦ (Real.exp t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * Real.exp t) : ℂ)
    ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun t ↦ Real.exp (R * |t|) * ‖p t‖) (Ici 0)

/-- Negative logarithmic tail, conditional on integrability on the central line. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let p := fun t : ℝ ↦ (Real.exp t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * Real.exp t) : ℂ)
    Integrable p → ∀ R : ℝ, 0 ≤ R →
      IntegrableOn (fun t ↦ Real.exp (R * |t|) * ‖p t‖) (Iio 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro hpos hneg K _ _ _ E _
  dsimp only
  intro hp
  apply entire_fourier_of_moments hp
  intro R hR
  simpa using (hpos K E R hR).union (hneg K E hp R hR)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R1_H1_R1
