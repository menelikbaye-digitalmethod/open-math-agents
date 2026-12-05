import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos114.erdos_114.R1.H2.R1.H2.R1.H2`

Pairwise distance and `ℓ¹` sum lower bounds for the planar root-triangle energy of centered
complex tuples (Teng Zhang, Section 4):
for `m ≥ 3` and `ξ : Fin m → ℂ` with `∑ j, ξ j = 0` and finite energy
`E = π⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal ((∑ j, ‖1 / (z - ξ j)‖) - ‖∑ j, 1 / (z - ξ j)‖)`:
1. For all `i j : Fin m`, `(2 * t / (1 + t + √t)) * ‖ξ i - ξ j‖ ≤ E.toReal` where `t = (m - 2) / 2`.
2. `(913 / 1000) * ∑ j, ‖ξ j‖ ≤ 2 * E.toReal`.

Proof outline:
1. By convexity of `‖·‖`, both inequalities reduce to the 2-point planar energy `E2 t a b`,
   which satisfies exact affine similarity invariance `E2 t a b = ‖b - a‖ * E2 t 0 1`.
2. Pulling `E2 t 0 1` back along the elliptic map `Φ(u + iv) = (1 + cosh (u + iv)) / 2` on
   `(0, ∞) × (0, 2π)` cancels the singularity `|z (z - 1)|` identically via `|det DΦ| = |sinh w / 2|²`.
3. For Part 1 (`t > 0`), the elementary identity `(|z - 1| + t|z|)² - |(z - 1) + tz|² = t sin² v`
   reduces to the exact Poisson integral `∫_0^{2π} sin² v / (A + B cos v) dv = 2π / (A + √(A² - B²))`
   and the elementary exponential integral `∫_0^∞ 2t / ((1 + t) e^u + 2√t) du = √t log (1 + 2√t / (1 + t))`,
   followed by `log (1 + x) ≥ 2x / (2 + x)`.
4. For Part 2 (`t = 1`), the Catalan square identity yields the finite lower bound
   `1 - √(1 - x) ≥ ∑_{k=0}^{37} c_k x^{k+1}` on `[0, 1]`, whose termwise Wallis integral over
   `(0, ∞) × (0, 2π)` equals `π * ∑_{k=0}^{37} c_k w_k v_k ≥ 913 / 1000`.
-/

namespace Erdos114H2Proof

open MeasureTheory Filter Set Complex
open scoped Topology ENNReal

section AffineInvariance

private lemma det_complex_smul (c : ℂ) :
    ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det = ‖c‖ ^ 2 := by
  change LinearMap.det (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :
    ℂ →ₗ[ℝ] ℂ) = ‖c‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h0 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 0) = c := by
    simp [Complex.coe_basisOneI]
  have h1 : (((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
      (Complex.basisOneI 1) = c * Complex.I := by
    simp [Complex.coe_basisOneI]
  simp only [LinearMap.toMatrix_apply, h0, h1, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private noncomputable def f2 (t : ℝ) (a b z : ℂ) : ℝ :=
  ‖1 / (z - a)‖ + t * ‖1 / (z - b)‖ - ‖1 / (z - a) + (t : ℂ) * (1 / (z - b))‖

private lemma f2_nonneg {t : ℝ} (ht : 0 ≤ t) (a b z : ℂ) : 0 ≤ f2 t a b z := by
  unfold f2
  have htri := norm_add_le (1 / (z - a)) ((t : ℂ) * (1 / (z - b)))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht] at htri
  linarith

private lemma measurable_f2 (t : ℝ) (a b : ℂ) : Measurable (fun z : ℂ => f2 t a b z) := by
  unfold f2
  fun_prop

private noncomputable def E2 (t : ℝ) (a b : ℂ) : ℝ≥0∞ :=
  (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (f2 t a b z)

private lemma E2_self {t : ℝ} (ht : 0 ≤ t) (a : ℂ) : E2 t a a = 0 := by
  unfold E2
  have hf : ∀ z : ℂ, f2 t a a z = 0 := by
    intro z
    unfold f2
    have h1 : (1 : ℂ) / (z - a) + (t : ℂ) * (1 / (z - a)) = ((1 + t : ℝ) : ℂ) * (1 / (z - a)) := by
      push_cast; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    ring
  simp [hf]

private lemma hasFDerivAt_of_hasDerivAt_complex {f : ℂ → ℂ} {c z : ℂ}
    (hf : HasDerivAt f c z) :
    HasFDerivAt f ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) z := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) z := hf.hasFDerivAt
  have heq : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c) =
      c • ContinuousLinearMap.id ℂ ℂ := by
    ext
    simp [mul_comm]
  rw [heq] at h1
  exact h1.restrictScalars ℝ

private lemma E2_scale {t : ℝ} (ht : 0 ≤ t) (a b : ℂ) :
    E2 t a b = ENNReal.ofReal ‖b - a‖ * E2 t 0 1 := by
  by_cases hab : b = a
  · subst hab
    simp [E2_self ht]
  · set c : ℂ := b - a
    have hc : c ≠ 0 := sub_ne_zero.mpr hab
    have hc_norm : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let T : ℂ → ℂ := fun w => a + c * w
    have hT_img : T '' Set.univ = Set.univ := by
      ext z
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      refine ⟨c⁻¹ * (z - a), ?_⟩
      dsimp [T]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, add_sub_cancel]
    have hT_inj : Set.InjOn T Set.univ := by
      intro x _ y _ hxy
      dsimp [T] at hxy
      exact mul_left_cancel₀ hc (add_left_cancel hxy)
    have hT_deriv : ∀ w ∈ (Set.univ : Set ℂ),
        HasFDerivWithinAt T ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Set.univ w := by
      intro w _
      have hd : HasDerivAt T c w := by
        simpa [T, mul_one] using ((hasDerivAt_id w).const_mul c).const_add a
      exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
    have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
      (μ := (volume : Measure ℂ)) MeasurableSet.univ hT_deriv hT_inj
      (fun z => ENNReal.ofReal (f2 t a b z))
    rw [hT_img, Measure.restrict_univ] at hcov
    have hpt : ∀ w : ℂ,
        ENNReal.ofReal |((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det| *
          ENNReal.ofReal (f2 t a b (T w)) =
        ENNReal.ofReal ‖c‖ * ENNReal.ofReal (f2 t 0 1 w) := by
      intro w
      rw [det_complex_smul, abs_of_nonneg (sq_nonneg ‖c‖),
        ← ENNReal.ofReal_mul (sq_nonneg ‖c‖), ← ENNReal.ofReal_mul hc_norm.le]
      congr 1
      have h1 : T w - a = c * w := by dsimp [T]; ring
      have h2 : T w - b = c * (w - 1) := by dsimp [T, c]; ring
      have hdiv1 : (1 : ℂ) / (T w - a) = c⁻¹ * (1 / (w - 0)) := by
        rw [h1, sub_zero, one_div, mul_inv, one_div, mul_comm]
      have hdiv2 : (1 : ℂ) / (T w - b) = c⁻¹ * (1 / (w - 1)) := by
        rw [h2, one_div, mul_inv, one_div, mul_comm]
      unfold f2
      rw [hdiv1, hdiv2]
      have hcomb : c⁻¹ * (1 / (w - 0)) + (t : ℂ) * (c⁻¹ * (1 / (w - 1))) =
          c⁻¹ * (1 / (w - 0) + (t : ℂ) * (1 / (w - 1))) := by ring
      rw [hcomb, norm_mul, norm_mul, norm_mul, norm_inv]
      have hnorm0 : ‖c‖ ≠ 0 := hc_norm.ne'
      field_simp
    unfold E2
    rw [hcov]
    simp_rw [hpt]
    rw [MeasureTheory.lintegral_const_mul _ ((measurable_f2 t 0 1).ennreal_ofReal)]
    ring

end AffineInvariance

section EllipticPullback

private noncomputable def Phi (w : ℂ) : ℂ := (1 + Complex.cosh w) / 2

private def strip : Set ℂ := {w : ℂ | 0 < w.re ∧ 0 < w.im ∧ w.im < 2 * Real.pi}

private lemma measurableSet_strip : MeasurableSet strip := by
  have h1 : MeasurableSet {w : ℂ | (0 : ℝ) < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re |>.measurableSet
  have h2 : MeasurableSet {w : ℂ | (0 : ℝ) < w.im} :=
    isOpen_lt continuous_const Complex.continuous_im |>.measurableSet
  have h3 : MeasurableSet {w : ℂ | w.im < 2 * Real.pi} :=
    isOpen_lt Complex.continuous_im continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

private lemma injOn_Phi_strip : Set.InjOn Phi strip := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hcosh : Complex.cosh w₁ = Complex.cosh w₂ := by
    unfold Phi at heq
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z - 1) heq
    simpa [mul_div_cancel₀ _ h2] using this
  have hexp_eq : Complex.exp w₁ + Complex.exp (-w₁) = Complex.exp w₂ + Complex.exp (-w₂) := by
    unfold Complex.cosh at hcosh
    have h2 : (2 : ℂ) ≠ 0 := by norm_num
    have := congrArg (fun z : ℂ => 2 * z) hcosh
    simpa [mul_div_cancel₀ _ h2] using this
  have hfac : (Complex.exp w₁ - Complex.exp w₂) *
      (1 - Complex.exp (-(w₁ + w₂))) = 0 := by
    have ha : Complex.exp (-(w₁ + w₂)) = Complex.exp (-w₁) * Complex.exp (-w₂) := by
      rw [neg_add, Complex.exp_add]
    rw [ha]
    have h1 : Complex.exp w₁ * Complex.exp (-w₁) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp w₂ * Complex.exp (-w₂) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    linear_combination hexp_eq - Complex.exp (-w₂) * h1 + Complex.exp (-w₁) * h2
  have hne : 1 - Complex.exp (-(w₁ + w₂)) ≠ 0 := by
    intro h0
    have he1 : Complex.exp (-(w₁ + w₂)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm he1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hneg : (-(w₁ + w₂)).re < 0 := by
      simp only [Complex.neg_re, Complex.add_re]
      linarith [hw₁.1, hw₂.1]
    have hlt : Real.exp (-(w₁ + w₂)).re < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith
  have he : Complex.exp w₁ = Complex.exp w₂ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have him : w₁.im = w₂.im + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.add_im, Complex.mul_im, Complex.I_im, Complex.I_re] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn_lt : (n : ℝ) < 1 := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn_gt : (-1 : ℝ) < (n : ℝ) := by nlinarith [hw₁.2.1, hw₁.2.2, hw₂.2.1, hw₂.2.2]
  have hn0 : n = 0 := by
    have h1 : n < 1 := by exact_mod_cast hn_lt
    have h2 : -1 < n := by exact_mod_cast hn_gt
    omega
  simpa [hn0] using hn

private lemma cosh_re_im (u v : ℝ) :
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.cosh u * Real.cos v ∧
    (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.sinh u * Real.sin v := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma sinh_re_im (u v : ℝ) :
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).re = Real.sinh u * Real.cos v ∧
    (Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I)).im = Real.cosh u * Real.sin v := by
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;>
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
      Complex.sinh_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]

private lemma elliptic_identities {u v : ℝ} (hu : 0 < u) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 ∧
    ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 ∧
    ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ ∧
    Phi w ≠ 0 ∧ Phi w - 1 ≠ 0 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  obtain ⟨hsre, hsim⟩ := sinh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hcosh_gt : 1 < Real.cosh u := by
    have h1 := Real.one_le_cosh u
    have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    nlinarith [hcs, hsh]
  have hcos_bounds : -1 ≤ Real.cos v ∧ Real.cos v ≤ 1 := abs_le.mp (Real.abs_cos_le_one v)
  have hpos1 : 0 < (Real.cosh u + Real.cos v) / 2 := by linarith
  have hpos2 : 0 < (Real.cosh u - Real.cos v) / 2 := by linarith
  have hPre : (Phi w).re = (1 + Real.cosh u * Real.cos v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re, hcre]
  have hPim : (Phi w).im = (Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, zero_add, hcim]
  have hn1_sq : ‖Phi w‖ ^ 2 = ((Real.cosh u + Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn2_sq : ‖Phi w - 1‖ ^ 2 = ((Real.cosh u - Real.cos v) / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, hPre, hPim]
    linear_combination (-Real.sin v ^ 2 / 4) * hcs + ((Real.cosh u ^ 2 - 1) / 4) * hsc
  have hn1 : ‖Phi w‖ = (Real.cosh u + Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w), hpos1, hn1_sq]
  have hn2 : ‖Phi w - 1‖ = (Real.cosh u - Real.cos v) / 2 := by
    nlinarith [norm_nonneg (Phi w - 1), hpos2, hn2_sq]
  have hdet : ‖Complex.sinh w / 2‖ ^ 2 = ‖Phi w‖ * ‖Phi w - 1‖ := by
    rw [hn1, hn2, Complex.sq_norm, Complex.normSq_apply]
    dsimp only [w]
    simp only [Complex.div_ofNat_re, Complex.div_ofNat_im, hsre, hsim]
    linear_combination (-Real.cos v ^ 2 / 4) * hcs + (Real.cosh u ^ 2 / 4) * hsc
  have hne1 : Phi w ≠ 0 := norm_pos_iff.mp (by rw [hn1]; exact hpos1)
  have hne2 : Phi w - 1 ≠ 0 := norm_pos_iff.mp (by rw [hn2]; exact hpos2)
  exact ⟨hn1, hn2, hdet, hne1, hne2⟩

private lemma elliptic_sq_diff (t u v : ℝ) :
    let w : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    (((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2) ^ 2 -
      ‖(Phi w - 1) + (t : ℂ) * Phi w‖ ^ 2 = t * Real.sin v ^ 2 := by
  intro w
  obtain ⟨hcre, hcim⟩ := cosh_re_im u v
  have hcs : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
  have hsc : Real.sin v ^ 2 + Real.cos v ^ 2 = 1 := Real.sin_sq_add_cos_sq v
  have hre : ((Phi w - 1) + (t : ℂ) * Phi w).re =
      ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcre]
    ring
  have him : ((Phi w - 1) + (t : ℂ) * Phi w).im = ((1 + t) * Real.sinh u * Real.sin v) / 2 := by
    dsimp only [w, Phi]
    simp only [Complex.add_im, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.div_ofNat_im, hcim]
    ring
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have haux : ((1 + t) * Real.cosh u * Real.cos v + (t - 1)) ^ 2 +
      ((1 + t) * Real.sinh u * Real.sin v) ^ 2 =
      ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) ^ 2 - 4 * t * Real.sin v ^ 2 := by
    linear_combination -((1 + t) ^ 2 * Real.sin v ^ 2) * hcs +
      ((1 + t) ^ 2 * Real.cosh u ^ 2 - (t - 1) ^ 2) * hsc
  linarith

private noncomputable def gEll (t u v : ℝ) : ℝ :=
  ((1 + t) * Real.cosh u + (t - 1) * Real.cos v) / 2 -
    ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) + (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖

private lemma E2_ge_elliptic {t : ℝ} (_ht : 0 ≤ t) :
    (ENNReal.ofReal Real.pi)⁻¹ *
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) ≤ E2 t 0 1 := by
  have hderiv : ∀ w ∈ strip,
      HasFDerivWithinAt Phi
        (((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) strip w := by
    intro w _
    have hd : HasDerivAt Phi (Complex.sinh w / 2) w := by
      unfold Phi
      simpa using ((Complex.hasDerivAt_cosh w).const_add (1 : ℂ)).div_const (2 : ℂ)
    exact (hasFDerivAt_of_hasDerivAt_complex hd).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure ℂ)) measurableSet_strip hderiv injOn_Phi_strip
    (fun z => ENNReal.ofReal (f2 t 0 1 z))
  have hle : ∫⁻ w in strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) ≤
      ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := by
    rw [← hcov]
    exact MeasureTheory.setLIntegral_le_lintegral _ _
  have hval : ∀ w ∈ strip,
      ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
        ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) =
      ENNReal.ofReal (gEll t w.re w.im) := by
    intro w hw
    have hw_eq : (w.re : ℂ) + (w.im : ℂ) * Complex.I = w := Complex.re_add_im w
    obtain ⟨hn1, hn2, hdet, hne1, hne2⟩ := elliptic_identities (u := w.re) (v := w.im) hw.1
    rw [hw_eq] at hn1 hn2 hdet hne1 hne2
    rw [det_complex_smul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [hdet]
    unfold f2 gEll
    rw [hw_eq, sub_zero]
    have hcomb : (1 : ℂ) / Phi w + (t : ℂ) * (1 / (Phi w - 1)) =
        ((Phi w - 1) + (t : ℂ) * Phi w) / (Phi w * (Phi w - 1)) := by
      field_simp [hne1, hne2]
    rw [hcomb]
    simp only [norm_div, norm_mul, norm_one]
    have hn1_pos : ‖Phi w‖ ≠ 0 := norm_ne_zero_iff.mpr hne1
    have hn2_pos : ‖Phi w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr hne2
    have hring : ‖Phi w‖ * ‖Phi w - 1‖ *
        (1 / ‖Phi w‖ + t * (1 / ‖Phi w - 1‖) -
          ‖Phi w - 1 + (t : ℂ) * Phi w‖ / (‖Phi w‖ * ‖Phi w - 1‖)) =
        ‖Phi w - 1‖ + t * ‖Phi w‖ - ‖Phi w - 1 + (t : ℂ) * Phi w‖ := by
      field_simp [hn1_pos, hn2_pos]
    rw [hring, hn1, hn2]
    ring
  have hstrip_eq : ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) =
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) := by
    have mp := Complex.volume_preserving_equiv_real_prod
    have hmeq : ∀ w : ℂ, Complex.measurableEquivRealProd w = (w.re, w.im) := fun _ => rfl
    have hpre : Complex.measurableEquivRealProd ⁻¹'
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi)) = strip := by
      ext w
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_Ioo, hmeq]
      rfl
    have h1 : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t p.1 p.2) =
        ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := by
      rw [← hpre]
      exact (mp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))).symm
    rw [← h1]
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2)) := by
      unfold gEll Phi
      fun_prop
    exact MeasureTheory.setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (gEll t p.1 p.2))
      hmeas.aemeasurable
  unfold E2
  gcongr
  calc ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (gEll t u v)
      = ∫⁻ w in strip, ENNReal.ofReal (gEll t w.re w.im) := hstrip_eq.symm
    _ = ∫⁻ w in strip,
          ENNReal.ofReal |(((Complex.sinh w / 2) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ :
            ℂ →L[ℝ] ℂ).det| * ENNReal.ofReal (f2 t 0 1 (Phi w)) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_strip (fun w hw => (hval w hw).symm)
    _ ≤ ∫⁻ z : ℂ, ENNReal.ofReal (f2 t 0 1 z) := hle

end EllipticPullback

section PartOneLowerBound

private lemma poisson_integral {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi := by
  have hden1 : ∀ v : ℝ, 0 < 1 + r * Real.cos v := by
    intro v
    have h1 : |r * Real.cos v| ≤ |r| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
    have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
    linarith
  have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
    intro v
    have h1 : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [h1]
    have hp := hden1 v
    positivity
  let F : ℝ → ℝ := fun v => v - 2 * Real.arctan (r * Real.sin v / (1 + r * Real.cos v))
  have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2)) v := by
    intro v _
    have hd1 : 1 + r * Real.cos v ≠ 0 := (hden1 v).ne'
    have hd2 : 1 + 2 * r * Real.cos v + r ^ 2 ≠ 0 := (hden2 v).ne'
    have hnum : HasDerivAt (fun x => r * Real.sin x) (r * Real.cos v) v :=
      (Real.hasDerivAt_sin v).const_mul r
    have hden : HasDerivAt (fun x => 1 + r * Real.cos x) (-(r * Real.sin v)) v := by
      simpa [mul_neg] using ((Real.hasDerivAt_cos v).const_mul r).const_add 1
    have hq := hnum.div hden hd1
    have hq_val : (r * Real.cos v * (1 + r * Real.cos v) - r * Real.sin v * -(r * Real.sin v)) /
        (1 + r * Real.cos v) ^ 2 = (r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
      congr 1
      nlinarith [Real.sin_sq_add_cos_sq v]
    rw [hq_val] at hq
    have hatan := (Real.hasDerivAt_arctan (r * Real.sin v / (1 + r * Real.cos v))).comp v hq
    have hF := (hasDerivAt_id v).sub (hatan.const_mul 2)
    have hsimp : 1 - 2 * (1 / (1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2) *
        ((r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2)) =
        (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2) := by
      have hsq : 1 + (r * Real.sin v / (1 + r * Real.cos v)) ^ 2 =
          (1 + 2 * r * Real.cos v + r ^ 2) / (1 + r * Real.cos v) ^ 2 := by
        field_simp [hd1]
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]
      field_simp [hd1, hd2]
      ring
    exact hF.congr_deriv hsimp
  have hint : IntervalIntegrable (fun v => (1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))
      volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact continuous_const.div (by fun_prop) (fun v => (hden2 v).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

private lemma sin_sq_div_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) = Real.pi / 2 := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_one]
    have h := integral_sin_pow (a := (0 : ℝ)) (b := Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_pi, pow_one, zero_mul, sub_self, zero_div] at h
    linarith
  · have hden2 : ∀ v : ℝ, 0 < 1 + 2 * r * Real.cos v + r ^ 2 := by
      intro v
      have h1 : |r * Real.cos v| ≤ |r| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg r) (Real.abs_cos_le_one v)
      have h2 : -|r| ≤ r * Real.cos v := (abs_le.mp h1).1
      have hpos : 0 < 1 + r * Real.cos v := by linarith
      have hsq : 1 + 2 * r * Real.cos v + r ^ 2 = (1 + r * Real.cos v) ^ 2 + (r * Real.sin v) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq v]
      rw [hsq]; positivity
    have hrew : ∀ v : ℝ,
        Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2) =
        (1 / (4 * r ^ 2)) *
          ((1 + r ^ 2 - 2 * r * Real.cos v) -
            (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) := by
      intro v
      have hd := (hden2 v).ne'
      have h4r : 4 * r ^ 2 ≠ 0 := by positivity
      field_simp [hd, h4r]
      nlinarith [Real.sin_sq_add_cos_sq v]
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hi1 : IntervalIntegrable (fun v => 1 + r ^ 2 - 2 * r * Real.cos v) volume 0 Real.pi :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun v => (1 - r ^ 2) * ((1 - r ^ 2) / (1 + 2 * r * Real.cos v + r ^ 2))) volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_const.div (by fun_prop) (fun v => (hden2 v).ne'))
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, poisson_integral hr]
    have hcos : ∫ v in (0 : ℝ)..Real.pi, (1 + r ^ 2 - 2 * r * Real.cos v) =
        (1 + r ^ 2) * Real.pi := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_cos]
      simp [sub_zero, mul_comm]
    rw [hcos]
    field_simp [hr0]
    ring

private lemma integral_sin_sq_div_add_cos {A B : ℝ} (hAB : |B| < A) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), Real.sin v ^ 2 / (A + B * Real.cos v) =
      2 * Real.pi / (A + Real.sqrt (A ^ 2 - B ^ 2)) := by
  have hA0 : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hA2B2 : 0 < A ^ 2 - B ^ 2 := by
    have : B ^ 2 < A ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hA0])
    linarith
  have hden : ∀ v : ℝ, 0 < A + B * Real.cos v := by
    intro v
    have h1 : |B * Real.cos v| ≤ |B| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg B) (Real.abs_cos_le_one v)
    have h2 : -|B| ≤ B * Real.cos v := (abs_le.mp h1).1
    linarith
  have hcont : Continuous (fun v => Real.sin v ^ 2 / (A + B * Real.cos v)) :=
    (by fun_prop : Continuous _).div (by fun_prop) (fun v => (hden v).ne')
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hcont.intervalIntegrable (μ := volume) Real.pi (2 * Real.pi))
  have hsym : ∫ v in Real.pi..(2 * Real.pi), Real.sin v ^ 2 / (A + B * Real.cos v) =
      ∫ v in (0 : ℝ)..Real.pi, Real.sin v ^ 2 / (A + B * Real.cos v) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun v => Real.sin v ^ 2 / (A + B * Real.cos v)) (2 * Real.pi)
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro v _
    have h1 : Real.sin (2 * Real.pi - v) = -Real.sin v := by
      rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
    have h2 : Real.cos (2 * Real.pi - v) = Real.cos v := by
      rw [Real.cos_sub, Real.sin_two_pi, Real.cos_two_pi]; ring
    dsimp only
    rw [h1, h2, neg_sq]
  rw [← hsplit, hsym, ← two_mul]
  let D : ℝ := A + Real.sqrt (A ^ 2 - B ^ 2)
  have hD0 : 0 < D := by dsimp [D]; positivity
  let r : ℝ := B / D
  have hr_abs : |r| < 1 := by
    dsimp [r, D]
    rw [abs_div, abs_of_pos hD0, div_lt_one hD0]
    linarith [Real.sqrt_pos.mpr hA2B2]
  have hrel : ∀ v : ℝ,
      A + B * Real.cos v = (D / 2) * (1 + 2 * r * Real.cos v + r ^ 2) := by
    intro v
    have hsq : Real.sqrt (A ^ 2 - B ^ 2) ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hA2B2.le
    dsimp [r]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
    dsimp [D]
    nlinarith [hsq]
  have hrew : ∀ v : ℝ, Real.sin v ^ 2 / (A + B * Real.cos v) =
      (2 / D) * (Real.sin v ^ 2 / (1 + 2 * r * Real.cos v + r ^ 2)) := by
    intro v
    rw [hrel v]
    have hDne : D ≠ 0 := hD0.ne'
    field_simp [hDne]
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, sin_sq_div_poisson hr_abs]
  dsimp [D]
  field_simp [hD0.ne']

private lemma log_one_add_ge (x : ℝ) (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let h : ℝ → ℝ := fun s => Real.log (1 + s) - 2 * s / (2 + s)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt h (s ^ 2 / ((1 + s) * (2 + s) ^ 2)) s := by
    intro s hs
    have hs0 : 0 ≤ s := by
      rw [Set.uIcc_of_le hx] at hs
      exact hs.1
    have h1 : 1 + s ≠ 0 := by linarith
    have h2 : 2 + s ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + s)) s := by
      simpa using ((hasDerivAt_id s).const_add 1).log h1
    have hd2 : HasDerivAt (fun u => 2 * u / (2 + u)) (4 / (2 + s) ^ 2) s := by
      have ha : HasDerivAt (fun u => 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have hb : HasDerivAt (fun u => 2 + u) 1 s := by simpa using (hasDerivAt_id s).const_add 2
      have hq := ha.div hb h2
      have hsimp : (2 * (2 + s) - 2 * s * 1) / (2 + s) ^ 2 = 4 / (2 + s) ^ 2 := by ring
      exact hq.congr_deriv hsimp
    have hsub := hd1.sub hd2
    have hsimp : 1 / (1 + s) - 4 / (2 + s) ^ 2 = s ^ 2 / ((1 + s) * (2 + s) ^ 2) := by
      field_simp [h1, h2]
      ring
    exact hsub.congr_deriv hsimp
  have hint : IntervalIntegrable (fun s => s ^ 2 / ((1 + s) * (2 + s) ^ 2)) volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs => ?_)
    have hs0 : 0 ≤ s := hs.1
    positivity
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, s ^ 2 / ((1 + s) * (2 + s) ^ 2) := by
    apply intervalIntegral.integral_nonneg hx
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    positivity
  have h0 : h 0 = 0 := by simp [h]
  linarith [hftc, hnn, h0]

private lemma lintegral_Ioi_inv_exp_add_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal (Real.log (1 + b / a) / b) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (a * Real.exp u + b)) := by
  have hforM : ∀ M : ℝ, 0 < M →
      ENNReal.ofReal (Real.log ((a + b) / (a + b * Real.exp (-M))) / b) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (a * Real.exp u + b)) := by
    intro M hM
    let G : ℝ → ℝ := fun u => -Real.log (a + b * Real.exp (-u)) / b
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) M, HasDerivAt G (1 / (a * Real.exp u + b)) u := by
      intro u _
      have hpos : 0 < a + b * Real.exp (-u) := by positivity
      have hd1 : HasDerivAt (fun x => a + b * Real.exp (-x)) (-(b * Real.exp (-u))) u := by
        have := ((hasDerivAt_id u).neg.exp.const_mul b).const_add a
        simpa [mul_neg] using this
      have hd2 := (hd1.log hpos.ne').neg.div_const b
      have hsimp : -(-(b * Real.exp (-u)) / (a + b * Real.exp (-u))) / b =
          1 / (a * Real.exp u + b) := by
        have hpos2 : 0 < a * Real.exp u + b := by positivity
        have hexp : Real.exp (-u) * Real.exp u = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        simp only [neg_div, neg_neg]
        rw [div_div, mul_comm (a + b * Real.exp (-u)) b, ← div_div,
          mul_div_cancel_left₀ _ hb.ne']
        field_simp [hpos.ne', hpos2.ne']
        linear_combination a * hexp
      exact hd2.congr_deriv hsimp
    have hcont : Continuous (fun u : ℝ => 1 / (a * Real.exp u + b)) :=
      continuous_const.div (by fun_prop) (fun u => (by positivity : 0 < a * Real.exp u + b).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 M)
    have hval : G M - G 0 = Real.log ((a + b) / (a + b * Real.exp (-M))) / b := by
      dsimp [G]
      rw [neg_zero, Real.exp_zero, mul_one,
        Real.log_div (by positivity) (by positivity)]
      ring
    rw [hval] at hftc
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) M)] fun u => 1 / (a * Real.exp u + b) :=
      Filter.Eventually.of_forall (fun u => by dsimp only; positivity)
    have hint : IntegrableOn (fun u => 1 / (a * Real.exp u + b)) (Set.Ioc 0 M) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have heq_int : ∫ u in (0 : ℝ)..M, 1 / (a * Real.exp u + b) =
        ∫ u in Set.Ioc (0 : ℝ) M, 1 / (a * Real.exp u + b) :=
      intervalIntegral.integral_of_le hM.le
    calc ENNReal.ofReal (Real.log ((a + b) / (a + b * Real.exp (-M))) / b)
        = ENNReal.ofReal (∫ u in Set.Ioc (0 : ℝ) M, 1 / (a * Real.exp u + b)) := by
          rw [← heq_int, hftc]
      _ = ∫⁻ u in Set.Ioc (0 : ℝ) M, ENNReal.ofReal (1 / (a * Real.exp u + b)) :=
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 / (a * Real.exp u + b)) :=
          MeasureTheory.lintegral_mono_set Set.Ioc_subset_Ioi_self
  have htend : Filter.Tendsto
      (fun M : ℝ => ENNReal.ofReal (Real.log ((a + b) / (a + b * Real.exp (-M))) / b))
      Filter.atTop (𝓝 (ENNReal.ofReal (Real.log (1 + b / a) / b))) := by
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have hlim : (a + b) / a = 1 + b / a := by field_simp [ha.ne']
    rw [← hlim]
    have h1 : Filter.Tendsto (fun M : ℝ => Real.exp (-M)) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
    have h2 : Filter.Tendsto (fun M : ℝ => a + b * Real.exp (-M)) Filter.atTop (𝓝 a) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
    have h3 : Filter.Tendsto (fun M : ℝ => (a + b) / (a + b * Real.exp (-M)))
        Filter.atTop (𝓝 ((a + b) / a)) :=
      tendsto_const_nhds.div h2 ha.ne'
    exact ((h3.log (by positivity)).div_const b)
  exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun M hM => hforM M (by linarith)⟩)

private lemma E2_ge_formula {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (2 * t / (1 + t + Real.sqrt t)) ≤ E2 t 0 1 := by
  have hinner : ∀ u : ℝ, 0 < u →
      ENNReal.ofReal (2 * Real.pi * t / ((1 + t) * Real.exp u + 2 * Real.sqrt t)) ≤
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := by
    intro u hu
    let A : ℝ := (1 + t) * Real.cosh u
    let B : ℝ := t - 1
    have hcosh_gt : 1 < Real.cosh u := by
      have h1 := Real.one_le_cosh u
      have hsh : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
      nlinarith [Real.cosh_sq_sub_sinh_sq u, hsh]
    have hAB : |B| < A := by
      dsimp [A, B]
      rw [abs_lt]
      constructor <;> nlinarith
    have hden_pos : ∀ v : ℝ, 0 < A + B * Real.cos v := by
      intro v
      have h1 : |B * Real.cos v| ≤ |B| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg B) (Real.abs_cos_le_one v)
      have h2 : -|B| ≤ B * Real.cos v := (abs_le.mp h1).1
      linarith
    have hpt : ∀ v : ℝ, t * Real.sin v ^ 2 / (A + B * Real.cos v) ≤ gEll t u v := by
      intro v
      let S : ℝ := (A + B * Real.cos v) / 2
      let R : ℝ := ‖(Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1) +
        (t : ℂ) * Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖
      have hS0 : 0 < S := by dsimp [S]; linarith [hden_pos v]
      have hR0 : 0 ≤ R := norm_nonneg _
      have hdiff : S ^ 2 - R ^ 2 = t * Real.sin v ^ 2 := by
        dsimp [S, R, A, B]
        exact elliptic_sq_diff t u v
      have hRleS : R ≤ S := by nlinarith [sq_nonneg (Real.sin v)]
      have hSR_pos : 0 < S + R := by linarith
      have hSR_le : S + R ≤ A + B * Real.cos v := by dsimp [S] at hRleS ⊢; linarith
      change t * Real.sin v ^ 2 / (A + B * Real.cos v) ≤ S - R
      rw [div_le_iff₀ (hden_pos v)]
      nlinarith
    have hcont : Continuous (fun v : ℝ => t * Real.sin v ^ 2 / (A + B * Real.cos v)) :=
      (continuous_const.mul (by fun_prop)).div (by fun_prop) (fun v => (hden_pos v).ne')
    have hle_int : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (t * Real.sin v ^ 2 / (A + B * Real.cos v)) ≤
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) :=
      MeasureTheory.setLIntegral_mono' measurableSet_Ioo (fun v _ => ENNReal.ofReal_le_ofReal (hpt v))
    have hint_oo : IntegrableOn (fun v : ℝ => t * Real.sin v ^ 2 / (A + B * Real.cos v))
        (Set.Ioo 0 (2 * Real.pi)) volume :=
      (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
        fun v => t * Real.sin v ^ 2 / (A + B * Real.cos v) :=
      Filter.Eventually.of_forall (fun v => by
        dsimp only
        exact div_nonneg (mul_nonneg ht.le (sq_nonneg _)) (hden_pos v).le)
    have hcalc : ∫ v in Set.Ioo (0 : ℝ) (2 * Real.pi), t * Real.sin v ^ 2 / (A + B * Real.cos v) =
        2 * Real.pi * t / (A + Real.sqrt (A ^ 2 - B ^ 2)) := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [mul_div_assoc]
      rw [intervalIntegral.integral_const_mul, integral_sin_sq_div_add_cos hAB]
      ring
    have hA_exp : A + Real.sqrt (A ^ 2 - B ^ 2) ≤ (1 + t) * Real.exp u + 2 * Real.sqrt t := by
      have hsh : 0 ≤ Real.sinh u := (Real.sinh_pos_iff.mpr hu).le
      have hsq : A ^ 2 - B ^ 2 = (1 + t) ^ 2 * Real.sinh u ^ 2 + 4 * t := by
        dsimp [A, B]
        nlinarith [Real.cosh_sq_sub_sinh_sq u]
      have hrt : Real.sqrt (A ^ 2 - B ^ 2) ≤ (1 + t) * Real.sinh u + 2 * Real.sqrt t := by
        rw [Real.sqrt_le_left (by positivity)]
        rw [hsq]
        have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
        have hcross : 0 ≤ (1 + t) * Real.sinh u * Real.sqrt t := by positivity
        nlinarith [hst, hcross]
      have hcs_exp : Real.cosh u + Real.sinh u = Real.exp u := Real.cosh_add_sinh u
      dsimp [A]
      nlinarith
    have hfrac : 2 * Real.pi * t / ((1 + t) * Real.exp u + 2 * Real.sqrt t) ≤
        2 * Real.pi * t / (A + Real.sqrt (A ^ 2 - B ^ 2)) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · have : 0 ≤ Real.sqrt (A ^ 2 - B ^ 2) := Real.sqrt_nonneg _
        have : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
        linarith
      · exact hA_exp
    calc ENNReal.ofReal (2 * Real.pi * t / ((1 + t) * Real.exp u + 2 * Real.sqrt t))
        ≤ ENNReal.ofReal (2 * Real.pi * t / (A + Real.sqrt (A ^ 2 - B ^ 2))) :=
          ENNReal.ofReal_le_ofReal hfrac
      _ = ENNReal.ofReal (∫ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            t * Real.sin v ^ 2 / (A + B * Real.cos v)) := by rw [hcalc]
      _ = ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (t * Real.sin v ^ 2 / (A + B * Real.cos v)) :=
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_oo hnn_oo
      _ ≤ ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (gEll t u v) := hle_int
  have houter : ENNReal.ofReal (2 * Real.pi * t) *
      ENNReal.ofReal (Real.log (1 + 2 * Real.sqrt t / (1 + t)) / (2 * Real.sqrt t)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll t u v) := by
    calc ENNReal.ofReal (2 * Real.pi * t) *
          ENNReal.ofReal (Real.log (1 + 2 * Real.sqrt t / (1 + t)) / (2 * Real.sqrt t))
        ≤ ENNReal.ofReal (2 * Real.pi * t) *
          ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (1 / ((1 + t) * Real.exp u + 2 * Real.sqrt t)) := by
          gcongr
          exact lintegral_Ioi_inv_exp_add_ge (by positivity) (by positivity)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (2 * Real.pi * t) *
              ENNReal.ofReal (1 / ((1 + t) * Real.exp u + 2 * Real.sqrt t)) := by
          rw [MeasureTheory.lintegral_const_mul]
          fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (2 * Real.pi * t / ((1 + t) * Real.exp u + 2 * Real.sqrt t)) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll t u v) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioi hinner
  have hlog : 2 * t / (1 + t + Real.sqrt t) ≤
      Real.sqrt t * Real.log (1 + 2 * Real.sqrt t / (1 + t)) := by
    have hx0 : 0 ≤ 2 * Real.sqrt t / (1 + t) := by positivity
    have hl := log_one_add_ge (2 * Real.sqrt t / (1 + t)) hx0
    have hmul := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg t)
    have hsimp : Real.sqrt t * (2 * (2 * Real.sqrt t / (1 + t)) / (2 + 2 * Real.sqrt t / (1 + t))) =
        2 * t / (1 + t + Real.sqrt t) := by
      have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
      have hd1 : 1 + t ≠ 0 := by positivity
      have hd2 : 1 + t + Real.sqrt t ≠ 0 := by positivity
      have hd3 : 2 + 2 * Real.sqrt t / (1 + t) ≠ 0 := by positivity
      field_simp [hd1, hd2, hd3]
      nlinarith [hst]
    linarith
  have hprod : (ENNReal.ofReal Real.pi)⁻¹ *
      (ENNReal.ofReal (2 * Real.pi * t) *
        ENNReal.ofReal (Real.log (1 + 2 * Real.sqrt t / (1 + t)) / (2 * Real.sqrt t))) =
      ENNReal.ofReal (Real.sqrt t * Real.log (1 + 2 * Real.sqrt t / (1 + t))) := by
    set L : ℝ := Real.log (1 + 2 * Real.sqrt t / (1 + t))
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hst2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
    field_simp [hpi, hst]
    linear_combination L * hst2.symm
  calc ENNReal.ofReal (2 * t / (1 + t + Real.sqrt t))
      ≤ ENNReal.ofReal (Real.sqrt t * Real.log (1 + 2 * Real.sqrt t / (1 + t))) :=
        ENNReal.ofReal_le_ofReal hlog
    _ = (ENNReal.ofReal Real.pi)⁻¹ *
          (ENNReal.ofReal (2 * Real.pi * t) *
            ENNReal.ofReal (Real.log (1 + 2 * Real.sqrt t / (1 + t)) / (2 * Real.sqrt t))) :=
        hprod.symm
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll t u v) := by gcongr
    _ ≤ E2 t 0 1 := E2_ge_elliptic ht.le

end PartOneLowerBound

section PartTwoLowerBound

private def cQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => cQ k * (2 * k + 1) / (2 * k + 4)

private def wQ : ℕ → ℚ
  | 0 => 1 / 2
  | k + 1 => wQ k * (2 * k + 3) / (2 * k + 4)

private def vQ : ℕ → ℚ
  | 0 => 1
  | k + 1 => vQ k * (2 * k + 1) / (2 * k + 2)

private lemma cQ_nonneg (k : ℕ) : 0 ≤ cQ k := by
  induction k with
  | zero => norm_num [cQ]
  | succ k ih =>
    unfold cQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma wQ_nonneg (k : ℕ) : 0 ≤ wQ k := by
  induction k with
  | zero => norm_num [wQ]
  | succ k ih =>
    unfold wQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma vQ_nonneg (k : ℕ) : 0 ≤ vQ k := by
  induction k with
  | zero => norm_num [vQ]
  | succ k ih =>
    unfold vQ
    exact div_nonneg (mul_nonneg ih (by positivity)) (by positivity)

private lemma cQ_eq_catalan (k : ℕ) : cQ k = (catalan k : ℚ) / (2 * 4 ^ k) := by
  induction k with
  | zero => simp [cQ]
  | succ k ih =>
    rw [cQ, ih]
    have hcb : ((k + 1 : ℕ) : ℚ) * ((k + 1).centralBinom : ℚ) =
        2 * (2 * (k : ℚ) + 1) * (k.centralBinom : ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    have hc1 : ((k + 1 : ℕ) : ℚ) * (catalan k : ℚ) = (k.centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    have hc2 : ((k + 2 : ℕ) : ℚ) * (catalan (k + 1) : ℚ) = ((k + 1).centralBinom : ℚ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom (k + 1)
    have hrec : ((k : ℚ) + 2) * (catalan (k + 1) : ℚ) = (4 * (k : ℚ) + 2) * (catalan k : ℚ) := by
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      apply mul_left_cancel₀ hk1
      push_cast at hcb hc1 hc2
      linear_combination (k + 1 : ℚ) * hc2 + hcb - 2 * (2 * k + 1) * hc1
    have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
    have hd2 : (4 : ℚ) ^ k ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd1, hd2]
    linear_combination -2 * hrec

private lemma cQ_conv (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), cQ i * cQ (n - i) = 2 * cQ (n + 1) := by
  have h1 : ∀ i ∈ Finset.range (n + 1),
      cQ i * cQ (n - i) = ((catalan i * catalan (n - i) : ℕ) : ℚ) / (4 * 4 ^ n) := by
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [cQ_eq_catalan, cQ_eq_catalan, Nat.cast_mul, div_mul_div_comm]
    congr 1
    calc (2 * (4 : ℚ) ^ i) * (2 * 4 ^ (n - i))
        = 4 * (4 ^ i * 4 ^ (n - i)) := by ring
      _ = 4 * 4 ^ (i + (n - i)) := by rw [← pow_add]
      _ = 4 * 4 ^ n := by rw [Nat.add_sub_of_le hle]
  have hcat : (∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i)) = catalan (n + 1) := by
    rw [catalan_succ, Finset.sum_range]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Nat.cast_sum, hcat,
    cQ_eq_catalan, pow_succ]
  have hd : (4 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hd]

private lemma catalan_poly_le_one_sub_sqrt (N : ℕ) (hN : 1 ≤ N) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ k ∈ Finset.range N, (cQ k : ℝ) * x ^ (k + 1) ≤ 1 - Real.sqrt (1 - x) := by
  let P : ℝ → ℝ := fun y => ∑ k ∈ Finset.range N, (cQ k : ℝ) * y ^ (k + 1)
  have hsq_ge : ∀ y : ℝ, 0 ≤ y → 1 - y ≤ (1 - P y) ^ 2 := by
    intro y hy
    have hsq : (P y) ^ 2 =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      intro p _
      rw [pow_add, pow_add]
      ring
    let lo := (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 + 1 < N)
    let hi := (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ (p.1 + p.2 + 1 < N))
    have hsplit : (P y) ^ 2 =
        (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) +
        (∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) := by
      rw [hsq, Finset.sum_filter_add_sum_filter_not]
    have hhi_nn : 0 ≤ ∑ p ∈ hi, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
      apply Finset.sum_nonneg
      intro p _
      have h1 : (0 : ℝ) ≤ (cQ p.1 : ℝ) := by exact_mod_cast cQ_nonneg p.1
      have h2 : (0 : ℝ) ≤ (cQ p.2 : ℝ) := by exact_mod_cast cQ_nonneg p.2
      positivity
    have hlo_eq : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
        2 * P y - y := by
      have hfiber : (∑ p ∈ lo, ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          ∑ n ∈ Finset.range (N - 1),
            ∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
              ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)]
        intro p hp
        simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      rw [hfiber]
      have hterm : ∀ n ∈ Finset.range (N - 1),
          (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
          2 * (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        intro n hn
        have hnlt : n < N - 1 := Finset.mem_range.mp hn
        have hbij : (∑ p ∈ lo.filter (fun p => p.1 + p.2 = n),
            ((cQ p.1 : ℝ) * (cQ p.2 : ℝ)) * y ^ (p.1 + p.2 + 2)) =
            ∑ i ∈ Finset.range (n + 1), ((cQ i * cQ (n - i) : ℚ) : ℝ) * y ^ (n + 2) := by
          symm
          refine Finset.sum_bij (fun i _ => (i, n - i)) ?_ ?_ ?_ ?_
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
          · intro i₁ _ i₂ _ h
            exact congrArg Prod.fst h
          · intro p hp
            simp only [lo, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
            refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
            ext
            · rfl
            · dsimp only; omega
          · intro i hi
            have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [Nat.add_sub_of_le hi', Rat.cast_mul]
        rw [hbij, ← Finset.sum_mul, ← Rat.cast_sum, cQ_conv n]
        push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      have hP_split : P y = (cQ 0 : ℝ) * y ^ 1 +
          ∑ n ∈ Finset.range (N - 1), (cQ (n + 1) : ℝ) * y ^ (n + 2) := by
        dsimp [P]
        conv_lhs => rw [show N = (N - 1) + 1 by omega]
        rw [Finset.sum_range_succ']
        rw [add_comm]
      have hc0 : (cQ 0 : ℝ) = 1 / 2 := by norm_num [cQ]
      rw [hP_split, hc0, mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc]
      ring
    nlinarith [hsplit, hhi_nn, hlo_eq]
  have hP_le1 : ∀ y : ℝ, 0 ≤ y → y < 1 → P y ≤ 1 := by
    intro y hy0 hy1
    by_contra! hgt
    have hcont : ContinuousOn (fun s => 1 - P s) (Set.Icc 0 y) := by
      dsimp [P]
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (1 - P y) (1 - P 0) := by
      have hP0 : P 0 = 0 := by
        dsimp [P]
        apply Finset.sum_eq_zero
        intro k _
        simp [zero_pow (Nat.succ_ne_zero k)]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hy0 hcont hmem
    dsimp only at hz0
    have hbad := hsq_ge z hz.1
    rw [hz0] at hbad
    linarith [hz.2]
  have hPx_le1 : P x ≤ 1 := by
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · have hcont : Continuous P := by dsimp [P]; fun_prop
      have htend : Filter.Tendsto (fun n : ℕ => P (1 - 1 / ((n : ℝ) + 2)))
          Filter.atTop (𝓝 (P 1)) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2))
            Filter.atTop (𝓝 1) := by
          have ha : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub ha
        exact hcont.continuousAt.tendsto.comp h1
      exact le_of_tendsto htend (Filter.Eventually.of_forall fun n => by
        apply hP_le1
        · have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
            rw [div_le_one this]; linarith
          linarith
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith)
    · exact hP_le1 x hx0 hlt
  have hrt : Real.sqrt (1 - x) ≤ 1 - P x := by
    rw [Real.sqrt_le_left (by linarith)]
    exact hsq_ge x hx0
  linarith

private lemma integral_sin_even (k : ℕ) :
    ∫ v in (0 : ℝ)..(2 * Real.pi), Real.sin v ^ (2 * (k + 1)) = 2 * Real.pi * (wQ k : ℝ) := by
  induction k with
  | zero =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) 0
    simp only [Nat.cast_zero, zero_add, pow_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one, Real.sin_zero, Real.sin_two_pi, pow_one, zero_mul, sub_self, zero_div] at h
    norm_num [wQ]
    linarith
  | succ k ih =>
    have h := integral_sin_pow (a := (0 : ℝ)) (b := 2 * Real.pi) (2 * (k + 1))
    rw [show 2 * (k + 1) + 2 = 2 * (k + 1 + 1) by omega] at h
    rw [h, ih]
    simp only [Real.sin_zero, Real.sin_two_pi, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self,
      zero_div, zero_add, wQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
      Rat.cast_natCast]
    push_cast
    ring

private lemma integral_cos_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k) = (Real.pi / 2) * (vQ k : ℝ) := by
  induction k with
  | zero =>
    simp [vQ]
  | succ k ih =>
    have h := integral_cos_pow (a := (0 : ℝ)) (b := Real.pi / 2) (2 * k)
    rw [show 2 * k + 2 = 2 * (k + 1) by omega] at h
    rw [h, ih]
    simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero _), zero_mul,
      mul_zero, sub_self, zero_div, zero_add, vQ, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
      Rat.cast_ofNat, Rat.cast_natCast]
    push_cast
    ring

private lemma lintegral_inv_cosh_odd_ge (k : ℕ) :
    ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
  let f : ℝ → ℝ := fun θ => Real.arsinh (Real.tan θ)
  have hsub : f '' Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) := by
    rintro u ⟨θ, hθ, rfl⟩
    dsimp [f]
    have htan : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
    have hsh : Real.sinh 0 < Real.sinh (Real.arsinh (Real.tan θ)) := by
      rw [Real.sinh_zero, Real.sinh_arsinh]; exact htan
    exact Real.sinh_strictMono.lt_iff_lt.mp hsh
  have hinj : Set.InjOn f (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro a ha b hb hab
    have htan : Real.tan a = Real.tan b := by
      have := congrArg Real.sinh hab
      simpa [f, Real.sinh_arsinh] using this
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [Real.pi_pos, ha.1], ha.2⟩
      ⟨by linarith [Real.pi_pos, hb.1], hb.2⟩ htan
  have hcos_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hrt_cos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sqrt (1 + Real.tan θ ^ 2) = (Real.cos θ)⁻¹ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [Real.tan_eq_sin_div_cos]
    have h1 : 1 + (Real.sin θ / Real.cos θ) ^ 2 = ((Real.cos θ)⁻¹) ^ 2 := by
      field_simp [hc.ne']
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt f (Real.cos θ)⁻¹ (Set.Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    have h1 : HasDerivAt Real.tan (Real.cos θ ^ 2)⁻¹ θ := by
      simpa [one_div] using Real.hasDerivAt_tan hc.ne'
    have h2 : HasDerivAt Real.arsinh (Real.sqrt (1 + Real.tan θ ^ 2))⁻¹ (Real.tan θ) :=
      Real.hasDerivAt_arsinh (Real.tan θ)
    have h3 := h2.comp θ h1
    rw [hrt_cos θ hθ, inv_inv] at h3
    have hsimp : Real.cos θ * (Real.cos θ ^ 2)⁻¹ = (Real.cos θ)⁻¹ := by
      field_simp [hc.ne']
    rw [hsimp] at h3
    exact h3.hasDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo hderiv hinj
    (fun u => ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹))
  have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (Real.cos θ ^ (2 * k)) := by
    intro θ hθ
    have hc := hcos_pos θ hθ
    rw [abs_of_pos (inv_pos.mpr hc), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [f]
    rw [Real.cosh_arsinh, hrt_cos θ hθ, inv_pow, inv_inv, pow_succ]
    field_simp [hc.ne']
  have hint_oo : IntegrableOn (fun θ => Real.cos θ ^ (2 * k)) (Set.Ioo 0 (Real.pi / 2)) volume :=
    ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hnn_oo : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (Real.pi / 2))]
      fun θ => Real.cos θ ^ (2 * k) :=
    Filter.Eventually.of_forall (fun θ => by
      dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k)
  calc ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ))
      = ENNReal.ofReal (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [integral_cos_even k]
    _ = ENNReal.ofReal (∫ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), Real.cos θ ^ (2 * k)) := by
        rw [intervalIntegral.integral_of_le (by positivity), MeasureTheory.integral_Ioc_eq_integral_Ioo]
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.cos θ ^ (2 * k)) :=
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_oo hnn_oo
    _ = ∫⁻ θ in Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal |(Real.cos θ)⁻¹| * ENNReal.ofReal (((Real.cosh (f θ)) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun θ hθ => (hpt θ hθ).symm)
    _ = ∫⁻ u in f '' Set.Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := hcov.symm
    _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
        MeasureTheory.lintegral_mono_set hsub

def aNat : ℕ → ℕ
  | 0 => 250000000
  | k + 1 => (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))

def sumNat : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, a, acc =>
    let k := 38 - (n + 1)
    sumNat n ((a * (2 * k + 1) * (2 * k + 3) * (2 * k + 1)) /
      ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))) (acc + a)

private lemma aNat_le_term (k : ℕ) :
    (aNat k : ℚ) / 1000000000 ≤ cQ k * wQ k * vQ k := by
  induction k with
  | zero => norm_num [aNat, cQ, wQ, vQ]
  | succ k ih =>
    have hdiv : ((aNat (k + 1) : ℕ) : ℚ) *
        (((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) : ℚ) ≤
        ((aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1) : ℕ) : ℚ) := by
      exact_mod_cast Nat.div_mul_le_self (aNat k * (2 * k + 1) * (2 * k + 3) * (2 * k + 1))
        ((2 * k + 4) * (2 * k + 4) * (2 * k + 2))
    have hden_pos : (0 : ℚ) < ((2 * k + 4) * (2 * k + 4) * (2 * k + 2) : ℕ) := by positivity
    have hstep : (aNat (k + 1) : ℚ) / 1000000000 ≤
        ((aNat k : ℚ) / 1000000000) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      push_cast at hdiv hden_pos
      have h1 : (aNat (k + 1) : ℚ) ≤
          ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) :=
        (le_div_iff₀ hden_pos).mpr hdiv
      have h2 := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℚ) ≤ 1000000000)
      linarith [show ((aNat k : ℚ) * (2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) / 1000000000 =
          ((aNat k : ℚ) / 1000000000) *
            (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
              ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) by ring]
    have hfac_nn : (0 : ℚ) ≤
        ((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
          ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2)) := by positivity
    have hmul := mul_le_mul_of_nonneg_right ih hfac_nn
    have hrhs : cQ (k + 1) * wQ (k + 1) * vQ (k + 1) =
        (cQ k * wQ k * vQ k) *
          (((2 * (k : ℚ) + 1) * (2 * (k : ℚ) + 3) * (2 * (k : ℚ) + 1)) /
            ((2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 4) * (2 * (k : ℚ) + 2))) := by
      rw [cQ, wQ, vQ]
      have hd1 : (2 * (k : ℚ) + 4) ≠ 0 := by positivity
      have hd2 : (2 * (k : ℚ) + 2) ≠ 0 := by positivity
      field_simp [hd1, hd2]
    linarith

private lemma sumNat_eq (n : ℕ) (hn : n ≤ 38) (acc : ℕ) :
    sumNat n (aNat (38 - n)) acc = acc + ∑ j ∈ Finset.range n, aNat (38 - n + j) := by
  induction n generalizing acc with
  | zero => simp [sumNat]
  | succ n ih =>
    have hn' : n ≤ 38 := by omega
    have hk : 38 - (n + 1) + 1 = 38 - n := by omega
    unfold sumNat
    dsimp only
    have ha : (aNat (38 - (n + 1)) * (2 * (38 - (n + 1)) + 1) * (2 * (38 - (n + 1)) + 3) *
        (2 * (38 - (n + 1)) + 1)) /
        ((2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 4) * (2 * (38 - (n + 1)) + 2)) =
        aNat (38 - n) := by
      rw [← hk, aNat]
    rw [ha, ih hn', Finset.sum_range_succ']
    have hidx : ∀ j : ℕ, 38 - n + j = 38 - (n + 1) + (j + 1) := fun j => by omega
    simp_rw [hidx, Nat.add_zero]
    omega

private lemma nat_sum38_ge : 91300000000000 ≤ 314159 * sumNat 38 250000000 0 := by decide

private lemma rational_sum38_ge :
    (913 / 1000 : ℚ) ≤ (314159 / 100000 : ℚ) * ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
  have heq : ∑ k ∈ Finset.range 38, aNat k = sumNat 38 250000000 0 := by
    have h := sumNat_eq 38 le_rfl 0
    simpa [aNat] using h.symm
  have hle : ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) / 1000000000 ≤
      ∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum (fun k _ => aNat_le_term k)
  have hnat : (91300000000000 : ℚ) ≤ 314159 * ((∑ k ∈ Finset.range 38, aNat k : ℕ) : ℚ) := by
    rw [heq]
    exact_mod_cast nat_sum38_ge
  linarith

private lemma E2_one_ge_913 : ENNReal.ofReal (913 / 1000 : ℝ) ≤ E2 1 0 1 := by
  have hg1 : ∀ u v : ℝ, 0 < u →
      ∑ k ∈ Finset.range 38,
        (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹ ≤
        gEll 1 u v := by
    intro u v hu
    have hcosh_pos : 0 < Real.cosh u := Real.cosh_pos u
    have hcosh_ge1 : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hR_sq : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        Real.cosh u ^ 2 - Real.sin v ^ 2 := by
      have hd := elliptic_sq_diff 1 u v
      norm_num at hd
      linarith
    have hR : ‖Phi ((u : ℂ) + (v : ℂ) * Complex.I) - 1 +
        Phi ((u : ℂ) + (v : ℂ) * Complex.I)‖ =
        Real.sqrt (Real.cosh u ^ 2 - Real.sin v ^ 2) := by
      rw [← hR_sq, Real.sqrt_sq (norm_nonneg _)]
    have hg_eq : gEll 1 u v = Real.cosh u * (1 - Real.sqrt (1 - Real.sin v ^ 2 / Real.cosh u ^ 2)) := by
      unfold gEll
      norm_num
      rw [hR]
      have hfactor : Real.cosh u ^ 2 - Real.sin v ^ 2 =
          Real.cosh u ^ 2 * (1 - Real.sin v ^ 2 / Real.cosh u ^ 2) := by
        field_simp [hcosh_pos.ne']
      rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcosh_pos.le]
      ring
    rw [hg_eq]
    have hx0 : 0 ≤ Real.sin v ^ 2 / Real.cosh u ^ 2 := by positivity
    have hx1 : Real.sin v ^ 2 / Real.cosh u ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hs : Real.sin v ^ 2 ≤ 1 := Real.sin_sq_le_one v
      nlinarith [hcosh_ge1, hs]
    have hpoly := catalan_poly_le_one_sub_sqrt 38 (by omega)
      (Real.sin v ^ 2 / Real.cosh u ^ 2) hx0 hx1
    have hmul := mul_le_mul_of_nonneg_left hpoly hcosh_pos.le
    rw [Finset.mul_sum] at hmul
    refine le_trans ?_ hmul
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro k _
    rw [div_pow, ← pow_mul, ← pow_mul]
    have hpow : Real.cosh u * (Real.cosh u ^ (2 * (k + 1)))⁻¹ =
        (Real.cosh u ^ (2 * k + 1))⁻¹ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ, mul_inv]
      field_simp [hcosh_pos.ne']
    have hring : (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * (Real.cosh u ^ (2 * k + 1))⁻¹ =
        Real.cosh u * ((cQ k : ℝ) * (Real.sin v ^ (2 * (k + 1)) / Real.cosh u ^ (2 * (k + 1)))) := by
      rw [div_eq_mul_inv]
      linear_combination (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * hpow.symm
    exact hring
  have hterm_int : ∀ k : ℕ,
      ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) ≤
        ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
    intro k
    have hc_nn : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
    have hpt : ∀ u v : ℝ,
        ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) =
        ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
          ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) := by
      intro u v
      have hs_nn : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have hc_pos : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
      rw [← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul (mul_nonneg hc_nn hc_pos)]
      congr 1; ring
    simp_rw [hpt]
    have hsin_eq : ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ)) := by
      have hint : IntegrableOn (fun v => Real.sin v ^ (2 * (k + 1)))
          (Set.Ioo 0 (2 * Real.pi)) volume :=
        ((by fun_prop : Continuous _).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (2 * Real.pi))]
          fun v => Real.sin v ^ (2 * (k + 1)) :=
        Filter.Eventually.of_forall fun v => by dsimp only; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity), integral_sin_even k]
    have hpull : ∀ u : ℝ,
        ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) *
            ENNReal.ofReal (Real.sin v ^ (2 * (k + 1))) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal (((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
      intro u
      rw [MeasureTheory.lintegral_const_mul _ (by fun_prop), hsin_eq]
      ring
    simp_rw [hpull]
    rw [MeasureTheory.lintegral_const_mul _ (by fun_prop)]
    have hw_nn : (0 : ℝ) ≤ (wQ k : ℝ) := by exact_mod_cast wQ_nonneg k
    have hv_nn : (0 : ℝ) ≤ (vQ k : ℝ) := by exact_mod_cast vQ_nonneg k
    have hprod_eq : ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) =
        (ENNReal.ofReal (cQ k : ℝ) * ENNReal.ofReal (2 * Real.pi * (wQ k : ℝ))) *
          ENNReal.ofReal ((Real.pi / 2) * (vQ k : ℝ)) := by
      rw [← ENNReal.ofReal_mul hc_nn,
        ← ENNReal.ofReal_mul (mul_nonneg hc_nn (by positivity))]
      congr 1
      push_cast
      ring
    rw [hprod_eq]
    gcongr
    exact lintegral_inv_cosh_odd_ge k
  have hsum_le : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) ≤
      ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (gEll 1 u v) := by
    have hcast : ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
        ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ)) := by
      rw [Rat.cast_sum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      intro k _
      have hqnn : 0 ≤ cQ k * wQ k * vQ k :=
        mul_nonneg (mul_nonneg (cQ_nonneg k) (wQ_nonneg k)) (vQ_nonneg k)
      have hR : (0 : ℝ) ≤ (cQ k * wQ k * vQ k : ℚ) := by exact_mod_cast hqnn
      positivity
    rw [hcast]
    calc ∑ k ∈ Finset.range 38, ENNReal.ofReal (Real.pi ^ 2 * (cQ k * wQ k * vQ k : ℚ))
        ≤ ∑ k ∈ Finset.range 38,
            ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) :=
          Finset.sum_le_sum (fun k _ => hterm_int k)
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∑ k ∈ Finset.range 38,
            ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _
          have hm : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin p.2 ^ (2 * (k + 1)) *
                ((Real.cosh p.1) ^ (2 * k + 1))⁻¹)) := by fun_prop
          exact hm.lintegral_prod_right'
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ∑ k ∈ Finset.range 38,
              ENNReal.ofReal ((cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) *
                ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          rw [MeasureTheory.lintegral_finsetSum]
          intro k _; fun_prop
      _ = ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (∑ k ∈ Finset.range 38,
              (cQ k : ℝ) * Real.sin v ^ (2 * (k + 1)) * ((Real.cosh u) ^ (2 * k + 1))⁻¹) := by
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
          refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo (fun v _ => ?_)
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro k _
          have h1 : (0 : ℝ) ≤ (cQ k : ℝ) := by exact_mod_cast cQ_nonneg k
          have h2 : 0 ≤ Real.sin v ^ (2 * (k + 1)) := by
            rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _
          have h3 : 0 ≤ ((Real.cosh u) ^ (2 * k + 1))⁻¹ := by positivity
          positivity
      _ ≤ ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by
          refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi (fun u hu => ?_)
          exact MeasureTheory.setLIntegral_mono' measurableSet_Ioo
            (fun v _ => ENNReal.ofReal_le_ofReal (hg1 u v hu))
  have hpi_bound : (913 / 1000 : ℝ) ≤ Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) := by
    have hq : (913 / 1000 : ℝ) ≤ (314159 / 100000 : ℝ) *
        ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr rational_sum38_ge
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using h
    have hpi : (314159 / 100000 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d6]
    have hsum_nn : (0 : ℝ) ≤ ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
      have : 0 ≤ (314159 / 100000 : ℝ) * ((∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ) : ℝ) := by
        linarith
      nlinarith
    exact hq.trans (mul_le_mul_of_nonneg_right hpi hsum_nn)
  have hdiv_pi : ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) =
      (ENNReal.ofReal Real.pi)⁻¹ *
        ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) := by
    rw [← ENNReal.ofReal_inv_of_pos Real.pi_pos, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [Real.pi_pos.ne']
  calc ENNReal.ofReal (913 / 1000 : ℝ)
      ≤ ENNReal.ofReal (Real.pi * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        ENNReal.ofReal_le_ofReal hpi_bound
    _ = (ENNReal.ofReal Real.pi)⁻¹ *
          ENNReal.ofReal (Real.pi ^ 2 * (∑ k ∈ Finset.range 38, cQ k * wQ k * vQ k : ℚ)) :=
        hdiv_pi
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ u in Set.Ioi (0 : ℝ), ∫⁻ v in Set.Ioo (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (gEll 1 u v) := by gcongr
    _ ≤ E2 1 0 1 := E2_ge_elliptic (by norm_num)

end PartTwoLowerBound

section MainAssembly

private lemma pairwise_energy_le {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ) (i j : Fin m) :
    let t : ℝ := ((m : ℝ) - 2) / 2
    ENNReal.ofReal ((2 * t / (1 + t + Real.sqrt t)) * ‖ξ i - ξ j‖) ≤
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ k : Fin m, ‖1 / (z - ξ k)‖) - ‖∑ k : Fin m, 1 / (z - ξ k)‖) := by
  intro t
  by_cases hij : i = j
  · subst hij
    simp
  · have hmR : (0 : ℝ) < (m : ℝ) - 2 := by
      have : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
      linarith
    have ht : 0 < t := by dsimp [t]; linarith
    let S : Finset (Fin m) := (Finset.univ.erase i).erase j
    have hi_not : i ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hj_not : j ∉ S := fun h => (Finset.mem_erase.mp h).1 rfl
    have hS_card : S.card = m - 2 := by
      dsimp [S]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hS_cardR : (S.card : ℝ) = (m : ℝ) - 2 := by
      rw [hS_card, Nat.cast_sub (by omega)]
      norm_num
    have huniv_eq : (Finset.univ : Finset (Fin m)) = insert i (insert j S) := by
      ext k
      simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, true_iff]
      tauto
    have hpt : ∀ z : ℂ,
        (((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (f2 t (ξ i) (ξ k) z + f2 t (ξ j) (ξ k) z)) ≤
          (∑ k : Fin m, ‖1 / (z - ξ k)‖) - ‖∑ k : Fin m, 1 / (z - ξ k)‖ := by
      intro z
      let w : Fin m → ℂ := fun k => 1 / (z - ξ k)
      have hsum_w : (∑ k : Fin m, w k) =
          (((m : ℝ) - 2 : ℝ)⁻¹ : ℂ) * ∑ k ∈ S, ((w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k)) := by
        have h1 : (∑ k : Fin m, w k) = w i + w j + ∑ k ∈ S, w k := by
          rw [huniv_eq, Finset.sum_insert (by simp [hij, hi_not]), Finset.sum_insert hj_not]
          ring
        have h2 : (∑ k ∈ S, ((w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k))) =
            ((S.card : ℂ)) * (w i + w j) + (2 * (t : ℂ)) * ∑ k ∈ S, w k := by
          have : ∀ k ∈ S, (w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k) =
              (w i + w j) + (2 * (t : ℂ)) * w k := fun k _ => by ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
        have hSC : (S.card : ℂ) = ((m : ℝ) - 2 : ℝ) := by exact_mod_cast hS_cardR
        have h2t : (2 * (t : ℂ)) = ((m : ℝ) - 2 : ℝ) := by
          dsimp [t]; push_cast; ring
        have hmC : (((m : ℝ) - 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR.ne'
        rw [h1, h2, hSC, h2t]
        field_simp [hmC]
      have hnorm_le : ‖∑ k : Fin m, w k‖ ≤
          ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (‖w i + (t : ℂ) * w k‖ + ‖w j + (t : ℂ) * w k‖) := by
        rw [hsum_w, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hmR.le]
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hmR.le)
        calc ‖∑ k ∈ S, ((w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k))‖
            ≤ ∑ k ∈ S, ‖(w i + (t : ℂ) * w k) + (w j + (t : ℂ) * w k)‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ S, (‖w i + (t : ℂ) * w k‖ + ‖w j + (t : ℂ) * w k‖) :=
              Finset.sum_le_sum (fun k _ => norm_add_le _ _)
      have hsum_norm : (∑ k : Fin m, ‖w k‖) =
          ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, ((‖w i‖ + t * ‖w k‖) + (‖w j‖ + t * ‖w k‖)) := by
        have h1 : (∑ k : Fin m, ‖w k‖) = ‖w i‖ + ‖w j‖ + ∑ k ∈ S, ‖w k‖ := by
          rw [huniv_eq, Finset.sum_insert (by simp [hij, hi_not]), Finset.sum_insert hj_not]
          ring
        have h2 : (∑ k ∈ S, ((‖w i‖ + t * ‖w k‖) + (‖w j‖ + t * ‖w k‖))) =
            (S.card : ℝ) * (‖w i‖ + ‖w j‖) + (2 * t) * ∑ k ∈ S, ‖w k‖ := by
          have : ∀ k ∈ S, (‖w i‖ + t * ‖w k‖) + (‖w j‖ + t * ‖w k‖) =
              (‖w i‖ + ‖w j‖) + (2 * t) * ‖w k‖ := fun k _ => by ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
        rw [h1, h2, hS_cardR]
        have h2t : 2 * t = (m : ℝ) - 2 := by dsimp [t]; ring
        rw [h2t]
        field_simp [hmR.ne']
      have hsub : ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (f2 t (ξ i) (ξ k) z + f2 t (ξ j) (ξ k) z) =
          (∑ k : Fin m, ‖w k‖) -
            ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (‖w i + (t : ℂ) * w k‖ + ‖w j + (t : ℂ) * w k‖) := by
        rw [hsum_norm, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        unfold f2; dsimp [w]; ring
      linarith
    have hint_le : ENNReal.ofReal ((m : ℝ) - 2)⁻¹ *
        ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) ≤
        (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ k : Fin m, ‖1 / (z - ξ k)‖) - ‖∑ k : Fin m, 1 / (z - ξ k)‖) := by
      have hpull : ENNReal.ofReal ((m : ℝ) - 2)⁻¹ *
          ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) =
          (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
            (((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (f2 t (ξ i) (ξ k) z + f2 t (ξ j) (ξ k) z)) := by
        have hsum_in : ∀ z : ℂ,
            ENNReal.ofReal (((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (f2 t (ξ i) (ξ k) z + f2 t (ξ j) (ξ k) z)) =
            ENNReal.ofReal ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S,
              (ENNReal.ofReal (f2 t (ξ i) (ξ k) z) + ENNReal.ofReal (f2 t (ξ j) (ξ k) z)) := by
          intro z
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hmR.le),
            ENNReal.ofReal_sum_of_nonneg (fun k _ =>
              add_nonneg (f2_nonneg ht.le _ _ _) (f2_nonneg ht.le _ _ _))]
          congr 1
          apply Finset.sum_congr rfl
          intro k _
          exact ENNReal.ofReal_add (f2_nonneg ht.le _ _ _) (f2_nonneg ht.le _ _ _)
        simp_rw [hsum_in]
        have hmeas_sum : Measurable (fun z : ℂ =>
            ∑ k ∈ S, (ENNReal.ofReal (f2 t (ξ i) (ξ k) z) + ENNReal.ofReal (f2 t (ξ j) (ξ k) z))) := by
          refine Finset.measurable_sum S (fun k _ => ?_)
          exact ((measurable_f2 t (ξ i) (ξ k)).ennreal_ofReal).add
            ((measurable_f2 t (ξ j) (ξ k)).ennreal_ofReal)
        have hsum_int : ∫⁻ z : ℂ, ∑ k ∈ S,
            (ENNReal.ofReal (f2 t (ξ i) (ξ k) z) + ENNReal.ofReal (f2 t (ξ j) (ξ k) z)) =
            ∑ k ∈ S, ∫⁻ z : ℂ,
              (ENNReal.ofReal (f2 t (ξ i) (ξ k) z) + ENNReal.ofReal (f2 t (ξ j) (ξ k) z)) :=
          MeasureTheory.lintegral_finsetSum S (fun k _ => by unfold f2; fun_prop)
        rw [MeasureTheory.lintegral_const_mul _ hmeas_sum, hsum_int]
        simp_rw [MeasureTheory.lintegral_add_left ((measurable_f2 t _ _).ennreal_ofReal)]
        unfold E2
        have hfactor : ∑ k ∈ S,
            (((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (f2 t (ξ i) (ξ k) z)) +
             ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal (f2 t (ξ j) (ξ k) z))) =
            (ENNReal.ofReal Real.pi)⁻¹ * ∑ k ∈ S,
              ((∫⁻ z : ℂ, ENNReal.ofReal (f2 t (ξ i) (ξ k) z)) +
               (∫⁻ z : ℂ, ENNReal.ofReal (f2 t (ξ j) (ξ k) z))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; ring
        rw [hfactor]
        ring
      rw [hpull]
      exact mul_le_mul' le_rfl (MeasureTheory.lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt z))
    have htri_sum : ‖ξ i - ξ j‖ ≤ ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (‖ξ k - ξ i‖ + ‖ξ k - ξ j‖) := by
      have h1 : ∀ k ∈ S, ‖ξ i - ξ j‖ ≤ ‖ξ k - ξ i‖ + ‖ξ k - ξ j‖ := by
        intro k _
        calc ‖ξ i - ξ j‖ = ‖(ξ i - ξ k) + (ξ k - ξ j)‖ := by ring_nf
          _ ≤ ‖ξ i - ξ k‖ + ‖ξ k - ξ j‖ := norm_add_le _ _
          _ = ‖ξ k - ξ i‖ + ‖ξ k - ξ j‖ := by rw [norm_sub_rev]
      have h2 := Finset.sum_le_sum h1
      rw [Finset.sum_const, nsmul_eq_mul, hS_cardR] at h2
      rw [le_inv_mul_iff₀ hmR]
      linarith
    have hchain : ENNReal.ofReal ((2 * t / (1 + t + Real.sqrt t)) * ‖ξ i - ξ j‖) ≤
        ENNReal.ofReal ((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) := by
      have hscale : ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) =
          ENNReal.ofReal (∑ k ∈ S, (‖ξ k - ξ i‖ + ‖ξ k - ξ j‖)) * E2 t 0 1 := by
        have hstep1 : ∑ k ∈ S, (E2 t (ξ i) (ξ k) + E2 t (ξ j) (ξ k)) =
            ∑ k ∈ S, (ENNReal.ofReal (‖ξ k - ξ i‖ + ‖ξ k - ξ j‖) * E2 t 0 1) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [E2_scale ht.le (ξ i) (ξ k), E2_scale ht.le (ξ j) (ξ k), ← add_mul,
            ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        rw [hstep1, ← Finset.sum_mul,
          ENNReal.ofReal_sum_of_nonneg (fun k _ => add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hmR.le)]
      calc ENNReal.ofReal ((2 * t / (1 + t + Real.sqrt t)) * ‖ξ i - ξ j‖)
          = ENNReal.ofReal ‖ξ i - ξ j‖ * ENNReal.ofReal (2 * t / (1 + t + Real.sqrt t)) := by
            rw [mul_comm, ENNReal.ofReal_mul (norm_nonneg _)]
        _ ≤ ENNReal.ofReal (((m : ℝ) - 2)⁻¹ * ∑ k ∈ S, (‖ξ k - ξ i‖ + ‖ξ k - ξ j‖)) *
              E2 t 0 1 :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal htri_sum) (E2_ge_formula ht)
    exact hchain.trans hint_le

private lemma l1_energy_le {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ) (hzero : (∑ j : Fin m, ξ j) = 0) :
    ENNReal.ofReal ((913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖) ≤
      2 * ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ z : ℂ,
      ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) ≤
        2 * ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖) := by
    intro z
    let w : Fin m → ℂ := fun k => 1 / (z - ξ k)
    have hsum_w : (∑ i : Fin m, ∑ j : Fin m, (w i + w j)) = (2 * (m : ℂ)) * ∑ k : Fin m, w k := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    have hsum_norm : (∑ i : Fin m, ∑ j : Fin m, (‖w i‖ + ‖w j‖)) =
        (2 * (m : ℝ)) * ∑ k : Fin m, ‖w k‖ := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    have hnorm_le : (2 * (m : ℝ)) * ‖∑ k : Fin m, w k‖ ≤
        ∑ i : Fin m, ∑ j : Fin m, ‖w i + w j‖ := by
      calc (2 * (m : ℝ)) * ‖∑ k : Fin m, w k‖
          = ‖(2 * (m : ℂ)) * ∑ k : Fin m, w k‖ := by
            rw [norm_mul, show (2 * (m : ℂ)) = ((2 * (m : ℝ) : ℝ) : ℂ) by push_cast; ring,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ = ‖∑ i : Fin m, ∑ j : Fin m, (w i + w j)‖ := by rw [hsum_w]
        _ ≤ ∑ i : Fin m, ‖∑ j : Fin m, (w i + w j)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖w i + w j‖ :=
            Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    have hsub : (∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) =
        (2 * (m : ℝ)) * (∑ k : Fin m, ‖w k‖) - ∑ i : Fin m, ∑ j : Fin m, ‖w i + w j‖ := by
      rw [← hsum_norm, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold f2; dsimp [w]; simp
    rw [hsub]
    have hmul : (m : ℝ)⁻¹ * ((2 * (m : ℝ)) * (∑ k : Fin m, ‖w k‖) -
        ∑ i : Fin m, ∑ j : Fin m, ‖w i + w j‖) ≤
        (m : ℝ)⁻¹ * ((2 * (m : ℝ)) * (∑ k : Fin m, ‖w k‖) -
          (2 * (m : ℝ)) * ‖∑ k : Fin m, w k‖) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hm_pos.le)
    have hsimp : (m : ℝ)⁻¹ * ((2 * (m : ℝ)) * (∑ k : Fin m, ‖w k‖) -
        (2 * (m : ℝ)) * ‖∑ k : Fin m, w k‖) =
        2 * ((∑ k : Fin m, ‖w k‖) - ‖∑ k : Fin m, w k‖) := by
      field_simp [hm_pos.ne']
    linarith
  have hsum_dist : (m : ℝ) * ∑ i : Fin m, ‖ξ i‖ ≤ ∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    calc (m : ℝ) * ‖ξ i‖ = ‖((m : ℂ)) * (-ξ i)‖ := by
          rw [norm_mul, norm_neg, Complex.norm_natCast]
      _ = ‖∑ j : Fin m, (ξ j - ξ i)‖ := by
          rw [Finset.sum_sub_distrib, hzero, zero_sub, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring_nf
      _ ≤ ∑ j : Fin m, ‖ξ j - ξ i‖ := norm_sum_le _ _
  have hdist_div : (∑ i : Fin m, ‖ξ i‖) ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖ := by
    rw [le_inv_mul_iff₀ hm_pos]
    linarith
  have hpull : ENNReal.ofReal (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, E2 1 (ξ i) (ξ j) =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) := by
    have hsum_in : ∀ z : ℂ,
        ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) =
        ENNReal.ofReal (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ENNReal.ofReal (f2 1 (ξ i) (ξ j) z) := by
      intro z
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le),
        ENNReal.ofReal_sum_of_nonneg (fun i _ =>
          Finset.sum_nonneg (fun j _ => f2_nonneg (by norm_num) _ _ _))]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact ENNReal.ofReal_sum_of_nonneg (fun j _ => f2_nonneg (by norm_num) _ _ _)
    simp_rw [hsum_in]
    rw [MeasureTheory.lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun i _ =>
        Finset.measurable_sum Finset.univ fun j _ => (measurable_f2 1 (ξ i) (ξ j)).ennreal_ofReal),
      MeasureTheory.lintegral_finsetSum Finset.univ (fun i _ =>
        Finset.measurable_sum Finset.univ fun j _ => (measurable_f2 1 (ξ i) (ξ j)).ennreal_ofReal)]
    simp_rw [MeasureTheory.lintegral_finsetSum Finset.univ (fun j _ =>
      (measurable_f2 1 _ _).ennreal_ofReal)]
    unfold E2
    simp_rw [← Finset.mul_sum]
    ring
  have hscale : ENNReal.ofReal (m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, E2 1 (ξ i) (ξ j) =
      ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖) * E2 1 0 1 := by
    have hstep1 : ∑ i : Fin m, ∑ j : Fin m, E2 1 (ξ i) (ξ j) =
        ∑ i : Fin m, ∑ j : Fin m, (ENNReal.ofReal ‖ξ j - ξ i‖ * E2 1 0 1) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact E2_scale (by norm_num) (ξ i) (ξ j)
    rw [hstep1]
    simp_rw [← Finset.sum_mul]
    rw [← mul_assoc]
    congr 1
    have hsum_ofReal : (∑ i : Fin m, ∑ j : Fin m, ENNReal.ofReal ‖ξ j - ξ i‖) =
        ENNReal.ofReal (∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => norm_nonneg _))]
      apply Finset.sum_congr rfl
      intro i _
      exact (ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg _)).symm
    rw [hsum_ofReal, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)]
  have htwo : 2 * ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
        (2 * ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by norm_num
    rw [h2eq, ← mul_assoc, mul_comm (ENNReal.ofReal (2 : ℝ)), mul_assoc]
    congr 1
    rw [← MeasureTheory.lintegral_const_mul _ (by
      apply Measurable.ennreal_ofReal
      fun_prop)]
    congr 1; funext z
    exact (ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)).symm
  calc ENNReal.ofReal ((913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖)
      = ENNReal.ofReal (∑ j : Fin m, ‖ξ j‖) * ENNReal.ofReal (913 / 1000 : ℝ) := by
        rw [mul_comm, ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    _ ≤ ENNReal.ofReal ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, ‖ξ j - ξ i‖) * E2 1 0 1 :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hdist_div) E2_one_ge_913
    _ = (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
          ((m : ℝ)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, f2 1 (ξ i) (ξ j) z) := by
        rw [← hscale, hpull]
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
          (2 * ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) :=
        mul_le_mul' le_rfl (MeasureTheory.lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt z))
    _ = 2 * ((ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)) := htwo.symm

end MainAssembly

end Erdos114H2Proof

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.H2 := by
  intro m hm ξ hzero hfin
  set E : ENNReal := (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ, ENNReal.ofReal
    ((∑ j : Fin m, ‖1 / (z - ξ j)‖) - ‖∑ j : Fin m, 1 / (z - ξ j)‖)
  constructor
  · intro i j
    have h1 := Erdos114H2Proof.pairwise_energy_le hm ξ i j
    have hnn : 0 ≤ (2 * (((m : ℝ) - 2) / 2) /
        (1 + ((m : ℝ) - 2) / 2 + Real.sqrt (((m : ℝ) - 2) / 2))) * ‖ξ i - ξ j‖ := by
      have hm3 : (3 : ℝ) ≤ m := Nat.cast_le.mpr hm
      have ht : 0 ≤ ((m : ℝ) - 2) / 2 := by linarith
      have hsr : 0 ≤ Real.sqrt (((m : ℝ) - 2) / 2) := Real.sqrt_nonneg _
      have hden : 0 < 1 + ((m : ℝ) - 2) / 2 + Real.sqrt (((m : ℝ) - 2) / 2) := by linarith
      exact mul_nonneg (div_nonneg (by linarith) hden.le) (norm_nonneg _)
    have hto := ENNReal.toReal_mono hfin.ne h1
    rwa [ENNReal.toReal_ofReal hnn] at hto
  · have h2 := Erdos114H2Proof.l1_energy_le hm ξ hzero
    have h2fin : (2 : ENNReal) * E ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hfin.ne
    have hto := ENNReal.toReal_mono h2fin h2
    have hnn : 0 ≤ (913 / 1000 : ℝ) * ∑ j : Fin m, ‖ξ j‖ :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [ENNReal.toReal_ofReal hnn, ENNReal.toReal_mul, show (2 : ENNReal).toReal = 2 by norm_num] at hto
    exact hto
