import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1
import Mathlib

/-!
# Effective Perron formula, Cauchy contour shift, and convexity bounds for the divisor problem

This file proves `OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H1`, the
first analytic step in the truncated Voronoï reduction for the Dirichlet divisor problem:
for `0 < ε ≤ 1 / 8`, setting `T(x) = 2 * π * √((⌊√x⌋₊ + 1 / 2) * x)`,

`divisorError x - (1 / π) * ∫ t in 1..T(x), Re(ζ(-ε + i t) ^ 2 * x ^ (-ε + i t) / (-ε + i t))`
`= O_ε(x ^ (1 / 4 + ε))`.

The proof proceeds in five stages:
1. Elementary rectangle boundary integrals for `1 / (s - p)` and `1 / (s - p) ^ 2`.
2. Prime-power divisor bound `d(n) ≪_δ n ^ δ` and Dirichlet series `ζ(s) ^ 2 = ∑' n, d(n) / n ^ s`.
3. Effective truncated Perron formula on `Re s = 1 + ε` via contour shifts and termwise bounds.
4. Vertical-strip bounds for `completedRiemannZeta₀`, `Gamma`, `chi`, and the Phragmén-Lindelöf
   convexity bound `‖ζ(σ + i T)‖ ≪_ε |T| ^ ((1 + ε - σ) / 2)` on `Re s ∈ [-ε, 1 + ε]`.
5. Cauchy rectangle shift from `Re s = 1 + ε` to `Re s = -ε` using Mathlib's `riemannZeta₁`
   and `dslope`, extracting the residues at `s = 1` and `s = 0` and bounding the horizontal
   segments and the `[0, 1]` vertical piece.
-/

-- Credit: @carterleffen

namespace DDP_H1

open Complex Real Set Filter Topology MeasureTheory LSeries ArithmeticFunction
open scoped Real ComplexConjugate Interval

noncomputable section

/- ========================================================================== -/
/- Section 1: Elementary rectangle boundary integrals                         -/
/- ========================================================================== -/

/-- Counterclockwise boundary integral of `f` around `[a, b] × [-T, T]`, matching
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` with `z = a - T * I` and
`w = b + T * I`. -/
def rectIntegral (f : ℂ → ℂ) (a b T : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (-T : ℝ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (T : ℝ) * I)) +
  I * (∫ y : ℝ in (-T)..T, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in (-T)..T, f ((a : ℂ) + (y : ℂ) * I))

lemma rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {a b T : ℝ}
    (H : DifferentiableOn ℂ f ([[a, b]] ×ℂ [[-T, T]])) :
    rectIntegral f a b T = 0 := by
  have hz : ((a : ℂ) + (-T : ℝ) * I).re = a := by simp
  have hzi : ((a : ℂ) + (-T : ℝ) * I).im = -T := by simp
  have hw : ((b : ℂ) + (T : ℝ) * I).re = b := by simp
  have hwi : ((b : ℂ) + (T : ℝ) * I).im = T := by simp
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (-T : ℝ) * I) ((b : ℂ) + (T : ℝ) * I) (by simpa [hz, hzi, hw, hwi] using H)
  simpa [rectIntegral, hz, hzi, hw, hwi, smul_eq_mul] using h0

lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b T : ℝ) :
    rectIntegral (fun s => c * f s) a b T = c * rectIntegral f a b T := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_sub {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s - g s) a b T =
      rectIntegral f a b T - rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_sub hf1 hg1,
      intervalIntegral.integral_sub hf2 hg2,
      intervalIntegral.integral_sub hf3 hg3,
      intervalIntegral.integral_sub hf4 hg4]
  ring

lemma rectIntegral_add {f g : ℂ → ℂ} {a b T : ℝ}
    (hf1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hg1 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (-T : ℝ) * I)) volume a b)
    (hf2 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hg2 : IntervalIntegrable (fun x : ℝ => g ((x : ℂ) + (T : ℝ) * I)) volume a b)
    (hf3 : IntervalIntegrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg3 : IntervalIntegrable (fun y : ℝ => g ((b : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hf4 : IntervalIntegrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)) volume (-T) T)
    (hg4 : IntervalIntegrable (fun y : ℝ => g ((a : ℂ) + (y : ℂ) * I)) volume (-T) T) :
    rectIntegral (fun s => f s + g s) a b T =
      rectIntegral f a b T + rectIntegral g a b T := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_add hf1 hg1,
      intervalIntegral.integral_add hf2 hg2,
      intervalIntegral.integral_add hf3 hg3,
      intervalIntegral.integral_add hf4 hg4]
  ring

lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ x in u..v, c / (x ^ 2 + c ^ 2) = Real.arctan (v / c) - Real.arctan (u / c) := by
  have hderiv : ∀ x ∈ uIcc u v,
      HasDerivAt (fun t => Real.arctan (t / c)) (c / (x ^ 2 + c ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
    have h2 := (Real.hasDerivAt_arctan (x / c)).comp x h1
    refine h2.congr_deriv ?_
    have hpos1 : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    have hpos2 : 1 + (x / c) ^ 2 ≠ 0 := by positivity
    field_simp [hc.ne', hpos1, hpos2]
    ring
  have hcont : Continuous (fun x : ℝ => c / (x ^ 2 + c ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)

lemma integral_vertical_inv_sub {d T : ℝ} (hd : d ≠ 0) :
    ∫ y : ℝ in (-T)..T, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      ((Real.arctan (T / d) - Real.arctan ((-T) / d) : ℝ) : ℂ) := by
  have hrew : ∀ y : ℝ, ((d : ℂ) + (y : ℂ) * I)⁻¹ =
      (((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ) + ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) := by
    intro y
    have hpos : (y ^ 2 + d ^ 2 : ℝ) ≠ 0 := by positivity
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_re]
      field_simp [hpos]
      ring
    · simp only [mul_re, add_re, ofReal_re, mul_im, add_im, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_zero, add_zero, zero_add, one_im]
      field_simp [hpos]
      ring
  simp_rw [hrew]
  have hcont1 : Continuous (fun y : ℝ => ((d / (y ^ 2 + d ^ 2) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) (fun y => by positivity))
  have hcont2 : Continuous (fun y : ℝ => ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp
      (continuous_neg.div (by fun_prop) (fun y => by positivity))).mul continuous_const
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  have hodd : ∫ y : ℝ in (-T)..T, ((-y / (y ^ 2 + d ^ 2) : ℝ) : ℂ) * I = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    suffices ∫ y : ℝ in (-T)..T, -y / (y ^ 2 + d ^ 2) = 0 by simp [this]
    have hneg := intervalIntegral.integral_comp_neg (f := fun y : ℝ => -y / (y ^ 2 + d ^ 2))
      (a := -T) (b := T)
    simp only [neg_neg] at hneg
    have heq : (fun y : ℝ => y / ((-y) ^ 2 + d ^ 2)) = fun y => -(-y / (y ^ 2 + d ^ 2)) := by
      ext y; ring
    rw [heq, intervalIntegral.integral_neg] at hneg
    linarith
  rw [hodd, add_zero, intervalIntegral.integral_ofReal]
  congr 1
  rcases lt_or_gt_of_ne hd with hdlt | hdgt
  · have hpos : 0 < -d := by linarith
    have h := integral_div_sq_add_sq hpos (-T) T
    have h1 : ∀ y : ℝ, d / (y ^ 2 + d ^ 2) = -((-d) / (y ^ 2 + (-d) ^ 2)) := by
      intro y; ring
    simp_rw [h1, intervalIntegral.integral_neg, h]
    simp only [div_neg, Real.arctan_neg]
    ring
  · exact integral_div_sq_add_sq hdgt (-T) T

/-- Boundary integral of `(s - p)⁻¹` around `[a, b] × [-T, T]` for `a < p < b` and `0 < T`. -/
lemma rectIntegral_inv_sub {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => (s - (p : ℂ))⁻¹) a b T = 2 * (π : ℂ) * I := by
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) =
      2 * I * ((Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T) : ℝ) : ℂ) := by
    have hc1 : Continuous (fun x : ℝ => ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    have hc2 : Continuous (fun x : ℝ => ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun x h => ?_)
      have := congrArg Complex.im h; simp at this; linarith
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    have hdiff : ∀ x : ℝ,
        ((x : ℂ) + (-T : ℝ) * I - (p : ℂ))⁻¹ - ((x : ℂ) + (T : ℝ) * I - (p : ℂ))⁻¹ =
        2 * I * ((T / ((x - p) ^ 2 + T ^ 2) : ℝ) : ℂ) := by
      intro x
      have h1 : (x : ℂ) + (-T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (T : ℝ) * I - (p : ℂ) ≠ 0 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hprod : ((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) * ((x : ℂ) + (T : ℝ) * I - (p : ℂ)) =
          (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]
      rw [inv_sub_inv h1 h2, hprod]
      push_cast
      have hden : (((x - p) ^ 2 + T ^ 2 : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (show (x - p) ^ 2 + T ^ 2 ≠ 0 by positivity)
      have hden' : ((x : ℂ) - (p : ℂ)) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by
        simpa using hden
      rw [div_eq_iff hden']
      field_simp [hden']
      ring
    simp_rw [hdiff, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u : ℝ => T / (u ^ 2 + T ^ 2)) p (a := a) (b := b)
    rw [hcomp, integral_div_sq_add_sq hT]
  have hright : ∫ y : ℝ in (-T)..T, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((2 * Real.arctan (T / (b - p)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((b - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hpb.ne')]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, two_mul]
  have hleft : ∫ y : ℝ in (-T)..T, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
      ((-2 * Real.arctan (T / (p - a)) : ℝ) : ℂ) := by
    have hrew : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I - (p : ℂ))⁻¹ =
        (((a - p : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := fun y => by push_cast; ring_nf
    simp_rw [hrew]
    rw [integral_vertical_inv_sub (sub_ne_zero.mpr hap.ne)]
    have hneg : T / (a - p) = -(T / (p - a)) := by
      rw [← div_neg]; congr 1; ring
    have hneg2 : (-T) / (a - p) = T / (p - a) := by
      rw [show a - p = -(p - a) by ring, neg_div_neg_eq]
    rw [hneg, hneg2, Real.arctan_neg]
    congr 1; ring
  have h1 : Real.arctan ((b - p) / T) + Real.arctan (T / (b - p)) = π / 2 := by
    have hbp : 0 < (b - p) / T := div_pos (sub_pos.mpr hpb) hT
    have hinv := Real.arctan_inv_of_pos hbp
    rw [inv_div] at hinv
    linarith
  have h2 : Real.arctan ((p - a) / T) + Real.arctan (T / (p - a)) = π / 2 := by
    have hpa : 0 < (p - a) / T := div_pos (sub_pos.mpr hap) hT
    have hinv := Real.arctan_inv_of_pos hpa
    rw [inv_div] at hinv
    linarith
  have ha_neg : Real.arctan ((a - p) / T) = -Real.arctan ((p - a) / T) := by
    rw [show (a - p) / T = -((p - a) / T) by ring, Real.arctan_neg]
  have hreal :
      2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
      2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a))) = 2 * π := by
    linarith [h1, h2, ha_neg]
  unfold rectIntegral
  rw [hhoriz, hright, hleft]
  calc 2 * I * ↑(Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
        I * ↑(2 * Real.arctan (T / (b - p))) - I * ↑(-2 * Real.arctan (T / (p - a)))
      = I * ↑(2 * (Real.arctan ((b - p) / T) - Real.arctan ((a - p) / T)) +
          2 * Real.arctan (T / (b - p)) - (-2 * Real.arctan (T / (p - a)))) := by
        simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        ring
    _ = I * ↑(2 * π) := by rw [hreal]
    _ = 2 * (π : ℂ) * I := by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

/-- Boundary integral of `((s - p) ^ 2)⁻¹` around `[a, b] × [-T, T]` is zero when `a < p < b`
and `0 < T`. -/
lemma rectIntegral_inv_sub_sq {a b p T : ℝ} (hap : a < p) (hpb : p < b) (hT : 0 < T) :
    rectIntegral (fun s => ((s - (p : ℂ)) ^ 2)⁻¹) a b T = 0 := by
  let F : ℂ → ℂ := fun s => -((s - (p : ℂ))⁻¹)
  have hderivF : ∀ s : ℂ, s ≠ (p : ℂ) → HasDerivAt F (((s - (p : ℂ)) ^ 2)⁻¹) s := by
    intro s hs
    have hne : s - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hs
    have h1 := (((hasDerivAt_id s).sub_const (p : ℂ)).inv hne).neg
    refine h1.congr_deriv ?_
    simp [div_eq_mul_inv]
  have hbot : ∫ x : ℝ in a..b, (((x : ℂ) + (-T : ℝ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (-T : ℝ) * I) - F ((a : ℂ) + (-T : ℝ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((t : ℂ) + (-T : ℝ) * I)) (fun x _ => ?_) ?_
    · have hne : (x : ℂ) + (-T : ℝ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hc := ((hderivF _ hne).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const ((-T : ℝ) * I))).congr_deriv (mul_one _)
      exact hc.comp_ofReal
    · refine (Continuous.inv₀ (by fun_prop) (fun x h => ?_)).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg Complex.im this; simp at h'; linarith
  have htop : ∫ x : ℝ in a..b, (((x : ℂ) + (T : ℝ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (T : ℝ) * I) - F ((a : ℂ) + (T : ℝ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((t : ℂ) + (T : ℝ) * I)) (fun x _ => ?_) ?_
    · have hne : (x : ℂ) + (T : ℝ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hc := ((hderivF _ hne).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const ((T : ℝ) * I))).congr_deriv (mul_one _)
      exact hc.comp_ofReal
    · refine (Continuous.inv₀ (by fun_prop) (fun x h => ?_)).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg Complex.im this; simp at h'; linarith
  have hright : I * ∫ y : ℝ in (-T)..T, (((b : ℂ) + (y : ℂ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((b : ℂ) + (T : ℝ) * I) - F ((b : ℂ) + (-T : ℝ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((b : ℂ) + (t : ℂ) * I)) (fun y _ => ?_) ?_
    · have hne : (b : ℂ) + (y : ℂ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hpath : HasDerivAt (fun z : ℂ => (b : ℂ) + z * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (b : ℂ)
      have hc := ((hderivF _ hne).comp (y : ℂ) hpath).congr_deriv (mul_comm _ _)
      exact hc.comp_ofReal
    · refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h => ?_))).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg Complex.re this; simp at h'; linarith
  have hleft : I * ∫ y : ℝ in (-T)..T, (((a : ℂ) + (y : ℂ) * I - (p : ℂ)) ^ 2)⁻¹ =
      F ((a : ℂ) + (T : ℝ) * I) - F ((a : ℂ) + (-T : ℝ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => F ((a : ℂ) + (t : ℂ) * I)) (fun y _ => ?_) ?_
    · have hne : (a : ℂ) + (y : ℂ) * I ≠ (p : ℂ) := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hpath : HasDerivAt (fun z : ℂ => (a : ℂ) + z * I) I (y : ℂ) := by
        simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (a : ℂ)
      have hc := ((hderivF _ hne).comp (y : ℂ) hpath).congr_deriv (mul_comm _ _)
      exact hc.comp_ofReal
    · refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun y h => ?_))).intervalIntegrable _ _
      have := sq_eq_zero_iff.mp h
      have h' := congrArg Complex.re this; simp at h'; linarith
  unfold rectIntegral
  rw [hbot, htop, hright, hleft]
  ring

/- ========================================================================== -/
/- Section 2: Divisor bound and Dirichlet series for `ζ(s)^2`                 -/
/- ========================================================================== -/

/-- Prime-power divisor bound: for every `δ > 0`, `d(n) ≤ C * n ^ δ` for all `n ≥ 1`. -/
lemma card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let A : ℝ := 1 + 2 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have : 0 < 2 / (δ * Real.log 2) := by positivity
    linarith
  let M : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1
  refine ⟨A ^ M, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn0
  have hnprod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn0).symm
    conv_lhs => rw [hfac]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < M then A else 1 := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set k := n.factorization p
    split_ifs with hlt
    · have hpow1 : (2 : ℝ) ^ (δ * k) ≤ ((p : ℝ) ^ δ) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have hexp : 1 + (k : ℝ) * (δ * Real.log 2) ≤ (2 : ℝ) ^ (δ * k) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := Real.add_one_le_exp (Real.log 2 * (δ * k))
        linarith
      have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
      rw [div_le_iff₀ hden_pos]
      have hlin : ((k + 1 : ℕ) : ℝ) ≤ A * (1 + (k : ℝ) * (δ * Real.log 2)) := by
        push_cast
        dsimp only [A]
        have hmul : (2 / (δ * Real.log 2)) * ((k : ℝ) * (δ * Real.log 2)) = 2 * (k : ℝ) := by
          field_simp [hδ.ne', hlog2.ne']
        have h1 : 0 ≤ 2 / (δ * Real.log 2) := by positivity
        have h2 : 0 ≤ (k : ℝ) * (δ * Real.log 2) := by positivity
        nlinarith
      calc ((k + 1 : ℕ) : ℝ)
          ≤ A * (1 + (k : ℝ) * (δ * Real.log 2)) := hlin
        _ ≤ A * (2 : ℝ) ^ (δ * k) := by gcongr
        _ ≤ A * ((p : ℝ) ^ δ) ^ k := by gcongr
    · push Not at hlt
      have h2le : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have hceil : (2 : ℝ) ^ (1 / δ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        have hMp : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ p by omega)
        linarith
      have hbase : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have := Real.rpow_le_rpow (by positivity) h2le hδ.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
      have hpow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
      rw [div_le_one hden_pos]
      exact hpow.trans (pow_le_pow_left₀ (by norm_num) hbase k)
  have hprod_le :
      (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤
        ∏ p ∈ n.primeFactors, (if p < M then A else 1) := by
    rw [hcard, hnprod, ← Finset.prod_div_distrib]
    exact Finset.prod_le_prod (fun p _ => by positivity) hfactor
  have hprod_bound : ∏ p ∈ n.primeFactors, (if p < M then A else 1) ≤ A ^ M := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hsub : (n.primeFactors.filter (· < M)) ⊆ Finset.range M := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact hp.2
    have hcard_le : (n.primeFactors.filter (· < M)).card ≤ M := by
      simpa using Finset.card_le_card hsub
    exact pow_le_pow_right₀ hA1 hcard_le
  have hnpos : 0 < (n : ℝ) ^ δ := by positivity
  rw [← div_le_iff₀ hnpos]
  exact hprod_le.trans hprod_bound

/-- For `1 < s.re`, `ζ(s)^2 = ∑' n : ℕ, d(n) / n^s` and the series converges absolutely. -/
lemma sq_zeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s ^ 2 = ∑' n : ℕ, (n.divisors.card : ℂ) / (n : ℂ) ^ s ∧
      Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ s.re) := by
  set Z : ArithmeticFunction ℂ :=
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ) := by funext n; simp [Z]
  have h1 : (fun n => ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)) = ⇑(Z * Z) := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
    funext n; simp only [Z, ← ArithmeticFunction.natCoe_mul, ArithmeticFunction.natCoe_apply]
  have hsZ : LSeriesSummable ⇑Z s := by
    rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs
  have hmul := LSeries_mul' hsZ hsZ
  have hsmul := LSeriesSummable_mul hsZ hsZ
  rw [← h1] at hmul hsmul
  rw [hZ, LSeries_zeta_eq_riemannZeta hs, ← sq] at hmul
  have hterm : ∀ n : ℕ, LSeries.term (fun m => ((ArithmeticFunction.sigma 0 m : ℕ) : ℂ)) s n =
      (n.divisors.card : ℂ) / (n : ℂ) ^ s := by
    intro n
    cases n with
    | zero => simp [LSeries.term]
    | succ k =>
      simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte, ArithmeticFunction.sigma_zero_apply]
  constructor
  · rw [← hmul, LSeries]
    exact tsum_congr hterm
  · have hnorm := hsmul.norm
    refine hnorm.congr fun n => ?_
    rw [hterm n]
    cases n with
    | zero => simp
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      rw [norm_div, Complex.norm_natCast, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hkpos]

/-- On `Re s = σ > 1`, `‖ζ(σ + i t)‖ ≤ ∑' n : ℕ, 1 / n ^ σ`. -/
lemma norm_zeta_le_tsum {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ σ := by
  have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
  rw [zeta_eq_tsum_one_div_nat_cpow hre]
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ σ) :=
    Real.summable_one_div_nat_rpow.mpr hσ
  have hle : ∀ n : ℕ, ‖(1 : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ (1 : ℝ) / (n : ℝ) ^ σ := by
    intro n
    cases n with
    | zero =>
      have hne : (σ : ℂ) + (t : ℂ) * I ≠ 0 := Complex.ne_zero_of_one_lt_re hre
      have hσ0 : σ ≠ 0 := by linarith
      simp [Complex.zero_cpow hne, Real.zero_rpow hσ0]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      rw [norm_div, norm_one, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hkpos]
      simp
  have hsn : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖) :=
    hs.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)

/- ========================================================================== -/
/- Section 3: Effective Perron formula                                        -/
/- ========================================================================== -/

/-- Truncated Perron integral `(1 / (2 π)) ∫_{-T}^{T} y^{c + i t} / (c + i t) dt`. -/
def perronInt (y c T : ℝ) : ℂ :=
  (1 / (2 * (π : ℂ))) *
    ∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)

lemma norm_cexp_I_mul_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * I) - 1‖ ≤ |θ| := by
  have hderiv : ∀ u ∈ [[(0 : ℝ), θ]],
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * I)) (I * Complex.exp ((u : ℂ) * I)) u := by
    intro u _
    have h1 : HasDerivAt (fun z : ℂ => Complex.exp (z * I))
        (Complex.exp ((u : ℂ) * I) * I) (u : ℂ) := by
      have := (Complex.hasDerivAt_exp ((u : ℂ) * I)).comp (u : ℂ)
        ((hasDerivAt_id (u : ℂ)).mul_const I)
      exact this.congr_deriv (by ring)
    exact (h1.congr_deriv (mul_comm _ _)).comp_ofReal
  have hcont : Continuous (fun u : ℝ => I * Complex.exp ((u : ℂ) * I)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hbound : ∀ u ∈ Set.uIoc (0 : ℝ) θ, ‖I * Complex.exp ((u : ℂ) * I)‖ ≤ 1 := by
    intro u _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

lemma perronInt_one {c T : ℝ} (hc : 0 < c) :
    perronInt 1 c T = ((Real.arctan (T / c) / π : ℝ) : ℂ) := by
  unfold perronInt
  simp only [Complex.ofReal_one, Complex.one_cpow, one_div]
  rw [integral_vertical_inv_sub hc.ne']
  have hneg : Real.arctan ((-T) / c) = -Real.arctan (T / c) := by
    rw [neg_div, Real.arctan_neg]
  rw [hneg, sub_neg_eq_add, ← two_mul]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  push_cast
  field_simp [hπ]

lemma norm_perronInt_sub_rpow_mul_one {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤
      y ^ c * T * |Real.log y| / π := by
  have hcont1 : Continuous (fun t : ℝ =>
      ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div ?_ (by fun_prop) (fun t h => ?_)
    · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by simpa using hy))
    · have := congrArg Complex.re h; simp at this; linarith
  have hcont2 : Continuous (fun t : ℝ =>
      ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) (fun t h => ?_)
    have := congrArg Complex.re h; simp at this; linarith
  have hdiff : perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T =
      (1 / (2 * (π : ℂ))) * ((y ^ c : ℝ) : ℂ) *
        ∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I) := by
    unfold perronInt
    have hstep1 :
        (1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
        ((y ^ c : ℝ) : ℂ) * ((1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) =
        (1 / (2 * (π : ℂ))) *
          ((∫ t : ℝ in (-T)..T, ((y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)) -
           ((y ^ c : ℝ) : ℂ) * (∫ t : ℝ in (-T)..T, ((1 : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))) := by
      ring
    simp only [Complex.ofReal_one]
    rw [hstep1, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ),
        ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
          ((hcont2.intervalIntegrable _ _).const_mul _),
        mul_assoc, ← intervalIntegral.integral_const_mul ((y ^ c : ℝ) : ℂ)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Complex.one_cpow]
    have hpow : (y : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
        ((y ^ c : ℝ) : ℂ) * Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_cpow hy.le,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
          ← Complex.ofReal_log hy.le]
      congr 2
      push_cast
      ring
    rw [hpow]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg (Real.rpow_nonneg hy.le c)]
  have hbound : ∀ t ∈ Set.uIoc (-T) T,
      ‖(Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
        |Real.log y| := by
    intro t _
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [norm_div]
      have hnum : ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ ≤ |t| * |Real.log y| := by
        simpa [abs_mul] using norm_cexp_I_mul_sub_one_le (t * Real.log y)
      have hden : |t| ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        simpa using Complex.abs_im_le_norm ((c : ℂ) + (t : ℂ) * I)
      have htpos : 0 < |t| := abs_pos.mpr ht
      calc ‖Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1‖ / ‖(c : ℂ) + (t : ℂ) * I‖
          ≤ (|t| * |Real.log y|) / |t| := by gcongr
        _ = |Real.log y| := mul_div_cancel_left₀ _ htpos.ne'
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
  rw [hlen] at hint
  calc 1 / (2 * π) * y ^ c *
        ‖∫ t : ℝ in (-T)..T,
          (Complex.exp (((t * Real.log y : ℝ) : ℂ) * I) - 1) / ((c : ℂ) + (t : ℂ) * I)‖
      ≤ 1 / (2 * π) * y ^ c * (|Real.log y| * (2 * T)) := by gcongr
    _ = y ^ c * T * |Real.log y| / π := by field_simp [Real.pi_pos.ne']

lemma integral_rpow_const {y : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (u v : ℝ) :
    ∫ σ : ℝ in u..v, y ^ σ = (y ^ v - y ^ u) / Real.log y := by
  have hlog : Real.log y ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hy hy1
  have hderiv : ∀ σ ∈ [[u, v]],
      HasDerivAt (fun t : ℝ => y ^ t / Real.log y) (y ^ σ) σ := by
    intro σ _
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * Real.log y) / Real.log y) (y ^ σ) σ := by
      have ha : HasDerivAt (fun t : ℝ => t * Real.log y) (Real.log y) σ := by
        simpa using (hasDerivAt_id σ).mul_const (Real.log y)
      have hb := (Real.hasDerivAt_exp (σ * Real.log y)).comp σ ha
      have hc := hb.div_const (Real.log y)
      refine hc.congr_deriv ?_
      rw [Real.rpow_def_of_pos hy, mul_comm (Real.log y) σ]
      field_simp [hlog]
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Real.rpow_def_of_pos hy, mul_comm]
  have hcont : Continuous (fun σ : ℝ => y ^ σ) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hy.ne')
  simpa [sub_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable u v)

/-- Perron bound for `y > 1`: `‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * log y)`. -/
lemma norm_perronInt_gt_one_sub_one {y c T : ℝ} (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T - 1‖ ≤ y ^ c / (π * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hlog : 0 < Real.log y := Real.log_pos hy
  have hstep : ∀ R : ℝ, 0 < R →
      ‖perronInt y c T - 1‖ ≤ T / (π * R) + y ^ c / (π * T * Real.log y) := by
    intro R hR
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hfd : Differentiable ℂ (dslope g 0) := by
      rw [← differentiableOn_univ]
      exact (Complex.differentiableOn_dslope univ_mem).mpr hgd.differentiableOn
    have hrect0 : rectIntegral (dslope g 0) (-R) c T = 0 :=
      rectIntegral_eq_zero_of_differentiableOn hfd.differentiableOn
    have hinv : rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T = 2 * (π : ℂ) * I :=
      rectIntegral_inv_sub (by linarith) hc hT
    have hrel : ∀ s : ℂ, s ≠ 0 → dslope g 0 s = g s / s - (s - (0 : ℂ))⁻¹ := by
      intro s hs
      rw [dslope_of_ne _ hs, slope_def_field]
      simp only [g, sub_zero, Complex.cpow_zero, sub_div, one_div]
    have hrect_eq : rectIntegral (dslope g 0) (-R) c T =
        rectIntegral (fun s => g s / s) (-R) c T - rectIntegral (fun s => (s - (0 : ℂ))⁻¹) (-R) c T := by
      have hne_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 0 := fun σ h => by
        have := congrArg Complex.im h; simp at this; linarith
      have hne_r : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hne_l : ∀ t : ℝ, (((-R : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hcongr : rectIntegral (dslope g 0) (-R) c T =
          rectIntegral (fun s => g s / s - (s - (0 : ℂ))⁻¹) (-R) c T := by
        unfold rectIntegral
        congr 1; congr 1; congr 1
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_bot σ)
        · exact intervalIntegral.integral_congr fun σ _ => hrel _ (hne_top σ)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_r t)
        · congr 1; exact intervalIntegral.integral_congr fun t _ => hrel _ (hne_l t)
      rw [hcongr]
      refine rectIntegral_sub ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_bot).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_bot σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_top).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun σ => by simpa using hne_top σ)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_r).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_r t)).intervalIntegrable _ _
      · exact ((hgd.continuous.comp (by fun_prop)).div (by fun_prop) hne_l).intervalIntegrable _ _
      · exact (Continuous.inv₀ (by fun_prop) (fun t => by simpa using hne_l t)).intervalIntegrable _ _
    have hrectG : rectIntegral (fun s => g s / s) (-R) c T = 2 * (π : ℂ) * I := by
      linear_combination hrect_eq.symm + hrect0 + hinv
    set Ibot := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 2 * (π : ℂ) * I := hrectG
    have hsplit : perronInt y c T - 1 =
        (1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot + (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Ir - 1 = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination hrectG'
    rw [hsplit]
    have hnorm_l : ‖(1 / (2 * (π : ℂ))) * Il‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g (((-R : ℝ) : ℂ) + (t : ℂ) * I) / (((-R : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ (-R) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)
        have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm (((-R : ℝ) : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Il‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in (-R)..c, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * Real.log y) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc (-R) c,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume (-R) c :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -R ≤ c)
        (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy.ne'] at hi
      have hsub : (y ^ c - y ^ (-R)) / Real.log y / T ≤ y ^ c / (T * Real.log y) := by
        have hpos : 0 ≤ y ^ (-R) := Real.rpow_nonneg hy0.le (-R)
        rw [div_div, mul_comm (Real.log y) T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in (-R)..c,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * Real.log y)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * Real.log y) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * Real.log y) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_add_le ((1 / (2 * (π : ℂ))) * Il - (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_sub_le ((1 / (2 * (π : ℂ))) * Il) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * Real.log y) + y ^ c / (2 * π * T * Real.log y) =
        y ^ c / (π * T * Real.log y) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * Real.log y)) atTop
      (𝓝 (0 + y ^ c / (π * T * Real.log y))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, fun R hR => hstep R (by linarith)⟩)

/-- Perron bound for `0 < y < 1`: `‖perronInt y c T‖ ≤ y ^ c / (π * T * |log y|)`. -/
lemma norm_perronInt_lt_one {y c T : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  have hlog_neg : Real.log y < 0 := Real.log_neg hy0 hy1
  have habs_log : |Real.log y| = -Real.log y := abs_of_neg hlog_neg
  have hstep : ∀ R : ℝ, c < R →
      ‖perronInt y c T‖ ≤ T / (π * R) + y ^ c / (π * T * |Real.log y|) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    let g : ℂ → ℂ := fun s => (y : ℂ) ^ s
    have hgd : Differentiable ℂ g := fun s =>
      (hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy0.ne')) |>.differentiableAt
    have hrectG : rectIntegral (fun s => g s / s) c R T = 0 := by
      refine rectIntegral_eq_zero_of_differentiableOn ?_
      refine hgd.differentiableOn.div differentiableOn_id (fun s hs h0 => ?_)
      have hre : s.re ∈ [[c, R]] := hs.1
      rw [uIcc_of_le hR.le] at hre
      rw [h0, zero_re] at hre
      linarith [hre.1]
    set Ibot := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (-T : ℝ) * I) / ((σ : ℂ) + (-T : ℝ) * I)
    set Itop := ∫ σ : ℝ in c..R, g ((σ : ℂ) + (T : ℝ) * I) / ((σ : ℂ) + (T : ℝ) * I)
    set Ir := ∫ t : ℝ in (-T)..T, g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)
    set Il := ∫ t : ℝ in (-T)..T, g ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)
    have hrectG' : Ibot - Itop + I * Ir - I * Il = 0 := hrectG
    have hsplit : perronInt y c T =
        (1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot - (1 / (2 * (π : ℂ) * I)) * Itop := by
      change (1 / (2 * (π : ℂ))) * Il = _
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
      apply mul_left_cancel₀ h2πI
      field_simp [hπ, Complex.I_ne_zero]
      linear_combination -hrectG'
    rw [hsplit]
    have hnorm_r : ‖(1 / (2 * (π : ℂ))) * Ir‖ ≤ T / (π * R) := by
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖g ((R : ℂ) + (t : ℂ) * I) / ((R : ℂ) + (t : ℂ) * I)‖ ≤ 1 / R := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hyR : y ^ R ≤ 1 := Real.rpow_le_one hy0.le hy1.le hR0.le
        have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hR0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen] at hi
      calc 1 / (2 * π) * ‖Ir‖
          ≤ 1 / (2 * π) * (1 / R * (2 * T)) := by gcongr
        _ = T / (π * R) := by field_simp [Real.pi_pos.ne', hR0.ne']
    have hnorm_h : ∀ sgn : ℝ, |sgn| = T →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ : ℝ in c..R, g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        y ^ c / (2 * π * T * |Real.log y|) := by
      intro sgn hsgn
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hle : ∀ σ ∈ Ioc c R,
          ‖g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ y ^ σ / T := by
        intro σ _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
          simpa [hsgn] using this
        gcongr
      have hint_r : IntervalIntegrable (fun σ : ℝ => y ^ σ / T) volume c R :=
        ((continuous_const.rpow continuous_id (fun _ => Or.inl hy0.ne')).div_const T).intervalIntegrable _ _
      have hi := intervalIntegral.norm_integral_le_of_norm_le hR.le (Eventually.of_forall hle) hint_r
      rw [intervalIntegral.integral_div, integral_rpow_const hy0 hy1.ne] at hi
      have hsub : (y ^ R - y ^ c) / Real.log y / T ≤ y ^ c / (T * |Real.log y|) := by
        have hpos : 0 ≤ y ^ R := Real.rpow_nonneg hy0.le R
        have heq : (y ^ R - y ^ c) / Real.log y = (y ^ c - y ^ R) / |Real.log y| := by
          rw [habs_log, div_neg, ← neg_div, neg_sub]
        rw [heq, div_div, mul_comm |Real.log y| T]
        gcongr
        linarith
      calc 1 / (2 * π) * ‖∫ σ : ℝ in c..R,
              g ((σ : ℂ) + (sgn : ℝ) * I) / ((σ : ℂ) + (sgn : ℝ) * I)‖
          ≤ 1 / (2 * π) * (y ^ c / (T * |Real.log y|)) := by gcongr; exact hi.trans hsub
        _ = y ^ c / (2 * π * T * |Real.log y|) := by ring
    have hb1 : ‖(1 / (2 * (π : ℂ) * I)) * Ibot‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h (-T) (by rw [abs_neg, abs_of_pos hT])
    have hb2 : ‖(1 / (2 * (π : ℂ) * I)) * Itop‖ ≤ y ^ c / (2 * π * T * |Real.log y|) :=
      hnorm_h T (abs_of_pos hT)
    have htri1 := norm_sub_le ((1 / (2 * (π : ℂ))) * Ir + (1 / (2 * (π : ℂ) * I)) * Ibot)
      ((1 / (2 * (π : ℂ) * I)) * Itop)
    have htri2 := norm_add_le ((1 / (2 * (π : ℂ))) * Ir) ((1 / (2 * (π : ℂ) * I)) * Ibot)
    have hsum : y ^ c / (2 * π * T * |Real.log y|) + y ^ c / (2 * π * T * |Real.log y|) =
        y ^ c / (π * T * |Real.log y|) := by ring
    linarith
  have htend : Tendsto (fun R : ℝ => T / (π * R) + y ^ c / (π * T * |Real.log y|)) atTop
      (𝓝 (0 + y ^ c / (π * T * |Real.log y|))) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have : Tendsto (fun R : ℝ => (T / π) / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine this.congr fun R => by ring
  rw [zero_add] at htend
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨c + 1, fun R hR => hstep R (by linarith)⟩)

/-- Uniform bound on `perronInt y c T` when `1 / 2 ≤ y ≤ 2`, `0 < c ≤ 2`, `1 ≤ T`. -/
lemma norm_perronInt_near_one {y c T : ℝ}
    (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 2) (hc0 : 0 < c) (hc2 : c ≤ 2) (hT : 1 ≤ T) :
    ‖perronInt y c T‖ ≤ 4 := by
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hyc : y ^ c ≤ 4 := by
    calc y ^ c ≤ 2 ^ c := Real.rpow_le_rpow hy0.le hy2 hc0.le
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
      _ = 4 := by norm_num
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  by_cases hsmall : T * |Real.log y| ≤ 1
  · have h1 := norm_perronInt_sub_rpow_mul_one hy0 hc0 hT0
    have h2 : ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ ≤ y ^ c / 2 := by
      rw [perronInt_one hc0, norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hy0.le c),
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      have harc : |Real.arctan (T / c)| ≤ π / 2 := by
        rw [abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
      have hdiv : |Real.arctan (T / c)| / π ≤ 1 / 2 := by
        rw [div_le_iff₀ Real.pi_pos]; linarith
      calc y ^ c * (|Real.arctan (T / c)| / π) ≤ y ^ c * (1 / 2) := by gcongr
        _ = y ^ c / 2 := by ring
    have h3 : y ^ c * T * |Real.log y| / π ≤ y ^ c / 3 := by
      have : y ^ c * T * |Real.log y| ≤ y ^ c := by
        calc y ^ c * T * |Real.log y| = y ^ c * (T * |Real.log y|) := by ring
          _ ≤ y ^ c * 1 := by gcongr
          _ = y ^ c := mul_one _
      calc y ^ c * T * |Real.log y| / π ≤ y ^ c / π := by gcongr
        _ ≤ y ^ c / 3 := by gcongr
    have htri : ‖perronInt y c T‖ ≤
        ‖perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ +
          ‖((y ^ c : ℝ) : ℂ) * perronInt 1 c T‖ := by
      simpa using norm_add_le (perronInt y c T - ((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
        (((y ^ c : ℝ) : ℂ) * perronInt 1 c T)
    linarith
  · push Not at hsmall
    have hne1 : y ≠ 1 := by
      intro h; rw [h, Real.log_one, abs_zero, mul_zero] at hsmall; linarith
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have h1 := norm_perronInt_lt_one hy0 hlt hc0 hT0
      have hden : 3 ≤ π * T * |Real.log y| := by
        nlinarith [Real.pi_gt_three]
      calc ‖perronInt y c T‖ ≤ y ^ c / (π * T * |Real.log y|) := h1
        _ ≤ 4 / 3 := by gcongr
        _ ≤ 4 := by norm_num
    · have h1 := norm_perronInt_gt_one_sub_one hgt hc0 hT0
      have hlog : Real.log y = |Real.log y| := (abs_of_pos (Real.log_pos hgt)).symm
      have hden : 3 ≤ π * T * Real.log y := by
        rw [hlog]; nlinarith [Real.pi_gt_three]
      have htri : ‖perronInt y c T‖ ≤ ‖perronInt y c T - 1‖ + 1 := by
        simpa using norm_add_le (perronInt y c T - 1) 1
      have hq : y ^ c / (π * T * Real.log y) ≤ 4 / 3 := by gcongr
      linarith

/-- Swapping the truncated vertical integral on `Re s = c > 1` with the Dirichlet series of `ζ^2`. -/
lemma perron_swap {x c T : ℝ} (hx : 0 < x) (hc : 1 < c) (hT : 0 < T) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T,
        riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 *
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I)) =
    ∑' n : ℕ, (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T := by
  have hc0 : 0 < c := by linarith
  have hsum_d : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ c) := by
    have hre : 1 < ((c : ℂ)).re := by simpa using hc
    simpa using (sq_zeta_eq_tsum hre).2
  let f : ℕ → ℝ → ℂ := fun n t =>
    (n.divisors.card : ℂ) *
      ((((x / (n : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I))
  have hpoint : ∀ t : ℝ,
      riemannZeta ((c : ℂ) + (t : ℂ) * I) ^ 2 *
        (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((c : ℂ) + (t : ℂ) * I) =
      ∑' n : ℕ, f n t := by
    intro t
    have hre : 1 < ((c : ℂ) + (t : ℂ) * I).re := by simpa using hc
    rw [(sq_zeta_eq_tsum hre).1, ← tsum_mul_right, ← tsum_div_const]
    refine tsum_congr fun n => ?_
    cases n with
    | zero => simp [f]
    | succ k =>
      simp only [f]
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdiv : ((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) =
          (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) / ((k + 1 : ℕ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx hkpos).ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
            Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)),
            ← Complex.ofReal_natCast,
            ← Complex.ofReal_log (div_pos hx hkpos).le,
            ← Complex.ofReal_log hx.le,
            ← Complex.ofReal_log hkpos.le,
            Real.log_div hx.ne' hkpos.ne',
            Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      rw [hdiv]
      ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (f n) (volume.restrict (Ioc (-T) T)) := by
    intro n
    cases n with
    | zero =>
      have : f 0 = 0 := by ext t; simp [f]
      rw [this]; exact aestronglyMeasurable_const
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      have hcont : Continuous (f (k + 1)) := by
        refine continuous_const.mul (Continuous.div ?_ (by fun_prop) (fun t h => ?_))
        · exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by rw [Complex.ofReal_re]; exact hdivpos))
        · have := congrArg Complex.re h; simp at this; linarith
      exact hcont.aestronglyMeasurable
  have hnorm_le : ∀ n : ℕ, ∀ t : ℝ,
      ‖f n t‖ ≤ (x ^ c / c) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c) := by
    intro n t
    cases n with
    | zero => simp [f]
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx hkpos
      simp only [f]
      rw [norm_mul, Complex.norm_natCast, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hdivpos]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
      rw [Real.div_rpow hx.le hkpos.le]
      have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
        simpa [abs_of_pos hc0] using this
      calc ((k + 1).divisors.card : ℝ) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / ‖(c : ℂ) + (t : ℂ) * I‖)
          ≤ ((k + 1).divisors.card : ℝ) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c) := by gcongr
        _ = (x ^ c / c) * (((k + 1).divisors.card : ℝ) / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  have hfin : ∑' n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≠ ⊤ := by
    have hle_enn : ∀ n : ℕ, ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
        ENNReal.ofReal ((2 * T * (x ^ c / c)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)) := by
      intro n
      have h1 : ∫⁻ t in Ioc (-T) T, ‖f n t‖ₑ ≤
          ∫⁻ _ in Ioc (-T) T, ENNReal.ofReal ((x ^ c / c) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)) := by
        refine setLIntegral_mono' measurableSet_Ioc fun t _ => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hnorm_le n t)
      refine h1.trans ?_
      rw [setLIntegral_const, Real.volume_Ioc, sub_neg_eq_add, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
    have hsum_real : Summable (fun n : ℕ =>
        (2 * T * (x ^ c / c)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)) :=
      hsum_d.mul_left _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle_enn)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum hmeas hfin, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold perronInt
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  simp only [f, integral_const_mul]
  ring

/-- Helper: harmonic sum bound `∑ k ∈ Icc 1 N, 1 / k ≤ 1 + log N` for `1 ≤ N`. -/
lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have hharm : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) = (harmonic N : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  rw [hharm]
  have hanti := Real.strictAnti_eulerMascheroniSeq'.antitone hN
  unfold Real.eulerMascheroniSeq' at hanti
  rw [if_neg (by omega), if_neg (by omega)] at hanti
  have hh1 : (harmonic 1 : ℝ) = 1 := by simp [harmonic_succ, harmonic_zero]
  simp only [hh1, Nat.cast_one, Real.log_one, sub_zero] at hanti
  linarith

/-- Helper bound for the middle Perron error terms `x / 2 < n < 2 * x`, `n ∉ {⌊x⌋₊, ⌊x⌋₊ + 1}`. -/
lemma perron_mid_sum_bound {ε Cd x T : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hCd_pos : 0 < Cd)
    (hCd : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ (ε / 2))
    (hx : 4 ≤ x) (hT : 4 * x ^ ((3 : ℝ) / 4) ≤ T) :
    let N : ℕ := ⌊x⌋₊
    let c : ℝ := 1 + ε
    let Bmid : ℕ → ℝ := fun n =>
      if (n ≠ N ∧ n ≠ N + 1) ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x then
        (n.divisors.card : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
      else 0
    ∑ n ∈ Finset.Icc 1 (2 * N + 2), Bmid n ≤ 64 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
  intro N c Bmid
  have hx0 : 0 < x := by linarith
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc2 : c ≤ 2 := by dsimp [c]; linarith
  have hT0 : 0 < T := by
    have : 0 < x ^ ((3 : ℝ) / 4) := by positivity
    linarith
  have hN4 : 4 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hdn_bound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) < 2 * x →
      (n.divisors.card : ℝ) ≤ 2 * Cd * x ^ (ε / 2) := by
    intro n hn1 hlt2
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 := hCd n hn1
    have h2 : (n : ℝ) ^ (ε / 2) ≤ (2 * x) ^ (ε / 2) :=
      Real.rpow_le_rpow hn0.le hlt2.le (by positivity)
    have h3 : (2 * x) ^ (ε / 2) ≤ 2 * x ^ (ε / 2) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      have : (2 : ℝ) ^ (ε / 2) ≤ 2 := by
        calc (2 : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      gcongr
    calc (n.divisors.card : ℝ) ≤ Cd * (n : ℝ) ^ (ε / 2) := h1
      _ ≤ Cd * (2 * x) ^ (ε / 2) := by gcongr
      _ ≤ Cd * (2 * x ^ (ε / 2)) := by gcongr
      _ = 2 * Cd * x ^ (ε / 2) := by ring
  have hmid_term : ∀ n ∈ Finset.Icc 1 (2 * N + 2),
      Bmid n ≤
        (16 * Cd * x ^ (1 + ε / 2) / (π * T)) *
          (if n < N then 1 / ((N - n : ℕ) : ℝ)
           else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [Bmid]
    split_ifs with h hltN hgtN1
    · rcases h with ⟨⟨_, _⟩, hlt1, hlt2⟩
      have hy_gt : 1 < x / (n : ℝ) :=
        (one_lt_div hn0).mpr (lt_of_lt_of_le (by exact_mod_cast hltN) hNx)
      have hlog_ge : ((N - n : ℕ) : ℝ) / (2 * x) ≤ |Real.log (x / (n : ℝ))| := by
        rw [abs_of_pos (Real.log_pos hy_gt)]
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hn0)
        rw [inv_div] at h1
        have h2 : 1 - (n : ℝ) / x = (x - (n : ℝ)) / x := by field_simp [hx0.ne']
        rw [h2] at h1
        have h3 : ((N - n : ℕ) : ℝ) ≤ x - (n : ℝ) := by rw [Nat.cast_sub hltN.le]; linarith
        calc ((N - n : ℕ) : ℝ) / (2 * x) ≤ (x - (n : ℝ)) / (2 * x) := by gcongr
          _ ≤ (x - (n : ℝ)) / x := by
              have hxn : 0 ≤ x - (n : ℝ) := by linarith
              gcongr
              linarith
          _ ≤ Real.log (x / (n : ℝ)) := h1
      have hpow_le : (x / (n : ℝ)) ^ c ≤ 4 := by
        have hy2 : x / (n : ℝ) ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
        calc (x / (n : ℝ)) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by positivity) hy2 hc0.le
          _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
          _ = 4 := by norm_num
      have hdn := hdn_bound n hn1 hlt2
      have hNsub_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hltN
      have hxp : x ^ (ε / 2) * x = x ^ (1 + ε / 2) := by
        rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
      calc (n.divisors.card : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ (2 * Cd * x ^ (ε / 2)) * (4 / (π * T * (((N - n : ℕ) : ℝ) / (2 * x)))) := by gcongr
        _ = (16 * Cd * (x ^ (ε / 2) * x) / (π * T)) * (1 / ((N - n : ℕ) : ℝ)) := by
            field_simp [Real.pi_pos.ne', hT0.ne', hx0.ne', hNsub_pos.ne']; ring
        _ = (16 * Cd * x ^ (1 + ε / 2) / (π * T)) * (1 / ((N - n : ℕ) : ℝ)) := by rw [hxp]
    · rcases h with ⟨⟨_, _⟩, hlt1, hlt2⟩
      have hx_lt_n : x < (n : ℝ) := lt_of_lt_of_le hxN1 (by exact_mod_cast hgtN1.le)
      have hy_lt : x / (n : ℝ) < 1 := (div_lt_one hn0).mpr hx_lt_n
      have hlog_ge : ((n - (N + 1) : ℕ) : ℝ) / (2 * x) ≤ |Real.log (x / (n : ℝ))| := by
        have hinv : Real.log (x / (n : ℝ)) = -Real.log ((n : ℝ) / x) := by
          rw [Real.log_div hx0.ne' hn0.ne', Real.log_div hn0.ne' hx0.ne']; ring
        rw [hinv, abs_neg, abs_of_pos (Real.log_pos ((one_lt_div hx0).mpr hx_lt_n))]
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hx0)
        rw [inv_div] at h1
        have h2 : 1 - x / (n : ℝ) = ((n : ℝ) - x) / (n : ℝ) := by field_simp [hn0.ne']
        rw [h2] at h1
        have h3 : ((n - (N + 1) : ℕ) : ℝ) ≤ (n : ℝ) - x := by
          rw [Nat.cast_sub hgtN1.le]; push_cast; linarith
        calc ((n - (N + 1) : ℕ) : ℝ) / (2 * x) ≤ ((n : ℝ) - x) / (2 * x) := by gcongr
          _ ≤ ((n : ℝ) - x) / (n : ℝ) := by gcongr
          _ ≤ Real.log ((n : ℝ) / x) := h1
      have hpow_le : (x / (n : ℝ)) ^ c ≤ 4 := by
        have hy2 : x / (n : ℝ) ≤ 2 := by linarith
        calc (x / (n : ℝ)) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by positivity) hy2 hc0.le
          _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2
          _ = 4 := by norm_num
      have hdn := hdn_bound n hn1 hlt2
      have hnsub_pos : (0 : ℝ) < ((n - (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt hgtN1
      have hxp : x ^ (ε / 2) * x = x ^ (1 + ε / 2) := by
        rw [Real.rpow_add hx0, Real.rpow_one, mul_comm]
      calc (n.divisors.card : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
          ≤ (2 * Cd * x ^ (ε / 2)) * (4 / (π * T * (((n - (N + 1) : ℕ) : ℝ) / (2 * x)))) := by gcongr
        _ = (16 * Cd * (x ^ (ε / 2) * x) / (π * T)) * (1 / ((n - (N + 1) : ℕ) : ℝ)) := by
            field_simp [Real.pi_pos.ne', hT0.ne', hx0.ne', hnsub_pos.ne']; ring
        _ = (16 * Cd * x ^ (1 + ε / 2) / (π * T)) * (1 / ((n - (N + 1) : ℕ) : ℝ)) := by rw [hxp]
    · exfalso; omega
    · positivity
    · positivity
    · positivity
  have hsum1 := Finset.sum_le_sum hmid_term
  rw [← Finset.mul_sum] at hsum1
  have hharm_sum :
      ∑ n ∈ Finset.Icc 1 (2 * N + 2),
        (if n < N then 1 / ((N - n : ℕ) : ℝ)
         else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) ≤
      2 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ)) := by
    have hsplit_sum :
        ∑ n ∈ Finset.Icc 1 (2 * N + 2),
          (if n < N then 1 / ((N - n : ℕ) : ℝ)
           else if N + 1 < n then 1 / ((n - (N + 1) : ℕ) : ℝ) else 0) ≤
        (∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (· < N), (1 : ℝ) / ((N - n : ℕ) : ℝ)) +
        (∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·), (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ)) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases h1 : n < N
      · have h2 : ¬ N + 1 < n := by omega
        simp [h1, h2]
      · by_cases h2 : N + 1 < n
        · simp [h1, h2]
        · simp [h1, h2]
    have hleft_le :
        ∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (· < N), (1 : ℝ) / ((N - n : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) := by
      let S := (Finset.Icc 1 (2 * N + 2)).filter (· < N)
      have hinj : Set.InjOn (fun n : ℕ => N - n) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      have himg : S.image (fun n => N - n) ⊆ Finset.Icc 1 (2 * N + 2) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      calc ∑ n ∈ S, (1 : ℝ) / ((N - n : ℕ) : ℝ)
          = ∑ k ∈ S.image (fun n => N - n), (1 : ℝ) / (k : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have hright_le :
        ∑ n ∈ (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·), (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) := by
      let S := (Finset.Icc 1 (2 * N + 2)).filter (N + 1 < ·)
      have hinj : Set.InjOn (fun n : ℕ => n - (N + 1)) (S : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        omega
      have himg : S.image (fun n => n - (N + 1)) ⊆ Finset.Icc 1 (2 * N + 2) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        omega
      calc ∑ n ∈ S, (1 : ℝ) / ((n - (N + 1) : ℕ) : ℝ)
          = ∑ k ∈ S.image (fun n => n - (N + 1)), (1 : ℝ) / (k : ℝ) :=
            (Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) hinj).symm
        _ ≤ ∑ k ∈ Finset.Icc 1 (2 * N + 2), (1 : ℝ) / (k : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by positivity)
    have hharm := sum_inv_Icc_le (2 * N + 2) (by omega)
    linarith
  have hlog_bound : 1 + Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ 4 * (1 + 2 / ε) * x ^ (ε / 2) := by
    have h2N : ((2 * N + 2 : ℕ) : ℝ) ≤ 4 * x := by push_cast; linarith
    have hl : Real.log ((2 * N + 2 : ℕ) : ℝ) ≤ Real.log (4 * x) :=
      Real.log_le_log (by positivity) h2N
    have hlog_rpow : Real.log (4 * x) ≤ (2 / ε) * (4 * x) ^ (ε / 2) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (4 * x) ^ (ε / 2) by positivity)
      rw [Real.log_rpow (by positivity)] at h1
      calc Real.log (4 * x) = (2 / ε) * (ε / 2 * Real.log (4 * x)) := by field_simp [hε.ne']
        _ ≤ (2 / ε) * ((4 * x) ^ (ε / 2) - 1) := by gcongr
        _ ≤ (2 / ε) * (4 * x) ^ (ε / 2) := by gcongr; linarith
    have h4pow : (4 * x) ^ (ε / 2) ≤ 4 * x ^ (ε / 2) := by
      rw [Real.mul_rpow (by norm_num) hx0.le]
      have : (4 : ℝ) ^ (ε / 2) ≤ 4 := by
        calc (4 : ℝ) ^ (ε / 2) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := Real.rpow_one 4
      gcongr
    have hx1 : (1 : ℝ) ≤ x ^ (ε / 2) := Real.one_le_rpow (by linarith) (by positivity)
    have hmul : (2 / ε) * (4 * x) ^ (ε / 2) ≤ (2 / ε) * (4 * x ^ (ε / 2)) :=
      mul_le_mul_of_nonneg_left h4pow (by positivity)
    calc 1 + Real.log ((2 * N + 2 : ℕ) : ℝ)
        ≤ 1 + (2 / ε) * (4 * x ^ (ε / 2)) := by linarith [hl, hlog_rpow, hmul]
      _ ≤ 4 * x ^ (ε / 2) + 4 * (2 / ε) * x ^ (ε / 2) := by nlinarith
      _ = 4 * (1 + 2 / ε) * x ^ (ε / 2) := by ring
  have hpow_comb : x ^ (1 + ε / 2) * x ^ (ε / 2) / x ^ ((3 : ℝ) / 4) = x ^ ((1 : ℝ) / 4 + ε) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_sub hx0]; congr 1; ring
  have hπT : 4 * x ^ ((3 : ℝ) / 4) ≤ π * T := by
    have : 1 ≤ π := by linarith [Real.pi_gt_three]
    nlinarith
  calc ∑ n ∈ Finset.Icc 1 (2 * N + 2), Bmid n
      ≤ (16 * Cd * x ^ (1 + ε / 2) / (π * T)) * (2 * (1 + Real.log ((2 * N + 2 : ℕ) : ℝ))) :=
        hsum1.trans (by gcongr)
    _ ≤ (16 * Cd * x ^ (1 + ε / 2) / (4 * x ^ ((3 : ℝ) / 4))) *
          (2 * (4 * (1 + 2 / ε) * x ^ (ε / 2))) := by gcongr
    _ = 32 * Cd * (1 + 2 / ε) * (x ^ (1 + ε / 2) * x ^ (ε / 2) / x ^ ((3 : ℝ) / 4)) := by ring
    _ = 32 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by rw [hpow_comb]
    _ ≤ 64 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
        have : 0 ≤ Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by positivity
        linarith

/-- Effective Perron formula for `divisorSummatory x` on `Re s = 1 + ε`. -/
lemma perron_divisorSummatory_error {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 4 ≤ x → ∀ T : ℝ, 4 * x ^ ((3 : ℝ) / 4) ≤ T →
      ‖(DirichletDivisorProblem.divisorSummatory x : ℂ) -
        (1 / (2 * (π : ℂ))) *
          (∫ t : ℝ in (-T)..T,
            riemannZeta (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 *
              (x : ℂ) ^ (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) /
              (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
      C * x ^ ((1 : ℝ) / 4 + ε) := by
  set c : ℝ := 1 + ε
  have hc1 : 1 < c := by dsimp [c]; linarith
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc2 : c ≤ 2 := by dsimp [c]; linarith
  obtain ⟨Cd, hCd_pos, hCd⟩ := card_divisors_le_rpow (δ := ε / 2) (by linarith)
  have hsum_d : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ c) := by
    have hre : 1 < ((c : ℂ)).re := by simpa using hc1
    simpa using (sq_zeta_eq_tsum hre).2
  set Z2 : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ c
  have hZ2_nonneg : 0 ≤ Z2 := tsum_nonneg (fun n => by positivity)
  let C : ℝ := 20 * Cd + Z2 + 64 * Cd * (1 + 2 / ε)
  refine ⟨C, by positivity, fun x hx T hT => ?_⟩
  have hx0 : 0 < x := by linarith
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hT0 : 0 < T := by linarith
  rw [perron_swap hx0 hc1 hT0]
  let N : ℕ := ⌊x⌋₊
  have hN4 : 4 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  let ind : ℕ → ℂ := fun n => if 1 ≤ n ∧ n ≤ N then (n.divisors.card : ℂ) else 0
  have hsum_ind : Summable ind := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    simp [ind, hn]
  have hD_tsum : (DirichletDivisorProblem.divisorSummatory x : ℂ) = ∑' n : ℕ, ind n := by
    unfold DirichletDivisorProblem.divisorSummatory
    rw [tsum_eq_sum (s := Finset.Icc 1 N)]
    · push_cast
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      simp [ind, hn]
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp [ind, hn]
  have hsum_per : Summable (fun n : ℕ => (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ =>
        (2 * T * x ^ c / c) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)) (hsum_d.mul_left _) fun n => ?_
    cases n with
    | zero => simp
    | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hdivpos : 0 < x / ((k + 1 : ℕ) : ℝ) := div_pos hx0 hkpos
      rw [norm_mul, Complex.norm_natCast]
      unfold perronInt
      rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
          Complex.norm_of_nonneg Real.pi_pos.le]
      have hb : ∀ t ∈ Set.uIoc (-T) T,
          ‖(((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖ ≤
          (x / ((k + 1 : ℕ) : ℝ)) ^ c / c := by
        intro t _
        rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hdivpos]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
        have hden : c ≤ ‖(c : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I)
          simpa [abs_of_pos hc0] using this
        gcongr
      have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |T - -T| = 2 * T := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
      rw [hlen, Real.div_rpow hx0.le hkpos.le] at hi
      have h1 : 1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T)) ≤
          2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c := by
        have hπ1 : (1 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
        have h1' : 1 / (2 * π) * (2 * T) ≤ 2 * T := by
          have : 1 / (2 * π) * (2 * T) = T / π := by field_simp [Real.pi_pos.ne']
          rw [this]
          have : T / π ≤ T := div_le_self hT0.le hπ1
          linarith
        calc 1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T))
            = (1 / (2 * π) * (2 * T)) * (x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
          _ ≤ (2 * T) * (x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by gcongr
          _ = 2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c := by ring
      calc ((k + 1).divisors.card : ℝ) * (1 / (2 * π) *
              ‖∫ t : ℝ in (-T)..T,
                (((x / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((c : ℂ) + (t : ℂ) * I)) / ((c : ℂ) + (t : ℂ) * I)‖)
          ≤ ((k + 1).divisors.card : ℝ) * (1 / (2 * π) * (x ^ c / ((k + 1 : ℕ) : ℝ) ^ c / c * (2 * T))) := by
            gcongr
        _ ≤ ((k + 1).divisors.card : ℝ) * (2 * T * x ^ c / c / ((k + 1 : ℕ) : ℝ) ^ c) := by gcongr
        _ = 2 * T * x ^ c / c * (((k + 1).divisors.card : ℝ) / ((k + 1 : ℕ) : ℝ) ^ c) := by ring
  rw [hD_tsum, ← hsum_ind.tsum_sub hsum_per]
  let Bnear : ℕ → ℝ := fun n =>
    if n = N ∨ n = N + 1 then 5 * (n.divisors.card : ℝ) else 0
  let Bmid : ℕ → ℝ := fun n =>
    if (n ≠ N ∧ n ≠ N + 1) ∧ x / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * x then
      (n.divisors.card : ℝ) * ((x / (n : ℝ)) ^ c / (π * T * |Real.log (x / (n : ℝ))|))
    else 0
  let Bfar : ℕ → ℝ := fun n =>
    (2 * x ^ c / (π * T)) * ((n.divisors.card : ℝ) / (n : ℝ) ^ c)
  have hterm_le : ∀ n : ℕ,
      ‖ind n - (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T‖ ≤
        Bnear n + Bmid n + Bfar n := by
    intro n
    have hBnear_nn : 0 ≤ Bnear n := by dsimp [Bnear]; split_ifs <;> positivity
    have hBmid_nn : 0 ≤ Bmid n := by dsimp [Bmid]; split_ifs <;> positivity
    have hBfar_nn : 0 ≤ Bfar n := by dsimp [Bfar]; positivity
    cases n with
    | zero =>
      have hz : ‖ind 0 - ((0 : ℕ).divisors.card : ℂ) * perronInt (x / ((0 : ℕ) : ℝ)) c T‖ = 0 := by
        simp [ind]
      linarith
    | succ k =>
      set m : ℕ := k + 1
      have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have hypos : 0 < x / (m : ℝ) := div_pos hx0 hmpos
      by_cases hnear : m = N ∨ m = N + 1
      · have hy1 : 1 / 2 ≤ x / (m : ℝ) := by
          rw [le_div_iff₀ hmpos]
          rcases hnear with hmN | hmN1
          · rw [hmN]; linarith
          · rw [hmN1]; push_cast; linarith
        have hy2 : x / (m : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hmpos]
          rcases hnear with hmN | hmN1
          · rw [hmN]; have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
            linarith
          · rw [hmN1]; push_cast; linarith
        have hp := norm_perronInt_near_one hy1 hy2 hc0 hc2 hT1
        have hle5 : ‖ind m - (m.divisors.card : ℂ) * perronInt (x / (m : ℝ)) c T‖ ≤
            5 * (m.divisors.card : ℝ) := by
          by_cases hleN : m ≤ N
          · have hind : ind m = (m.divisors.card : ℂ) := by
              dsimp [ind]; rw [if_pos ⟨hm1, hleN⟩]
            rw [hind]
            have htri := norm_sub_le (m.divisors.card : ℂ)
              ((m.divisors.card : ℂ) * perronInt (x / (m : ℝ)) c T)
            rw [norm_mul, Complex.norm_natCast] at htri
            have hmul := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m.divisors.card)
            linarith
          · have hind : ind m = 0 := by
              dsimp [ind]; rw [if_neg (fun h => hleN h.2)]
            rw [hind, zero_sub, norm_neg, norm_mul, Complex.norm_natCast]
            have hmul := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg m.divisors.card)
            linarith
        have hBn : Bnear m = 5 * (m.divisors.card : ℝ) := by simp [Bnear, hnear]
        linarith
      · push Not at hnear
        have hbase : ‖ind m - (m.divisors.card : ℂ) * perronInt (x / (m : ℝ)) c T‖ ≤
            (m.divisors.card : ℝ) * ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) := by
          by_cases hleN : m ≤ N
          · have hlt : m < N := lt_of_le_of_ne hleN hnear.1
            have hm_lt_x : (m : ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hlt) hNx
            have hy_gt : 1 < x / (m : ℝ) := (one_lt_div hmpos).mpr hm_lt_x
            have hind : ind m = (m.divisors.card : ℂ) := by
              dsimp [ind]; rw [if_pos ⟨hm1, hleN⟩]
            rw [hind]
            have hfac : (m.divisors.card : ℂ) - (m.divisors.card : ℂ) * perronInt (x / (m : ℝ)) c T =
                -((m.divisors.card : ℂ) * (perronInt (x / (m : ℝ)) c T - 1)) := by ring
            rw [hfac, norm_neg, norm_mul, Complex.norm_natCast, abs_of_pos (Real.log_pos hy_gt)]
            exact mul_le_mul_of_nonneg_left (norm_perronInt_gt_one_sub_one hy_gt hc0 hT0) (Nat.cast_nonneg _)
          · have hgt : N + 1 < m := by omega
            have hx_lt_m : x < (m : ℝ) := lt_of_lt_of_le hxN1 (by exact_mod_cast hgt.le)
            have hy_lt : x / (m : ℝ) < 1 := (div_lt_one hmpos).mpr hx_lt_m
            have hind : ind m = 0 := by
              dsimp [ind]; rw [if_neg (fun h => hleN h.2)]
            rw [hind, zero_sub, norm_neg, norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (norm_perronInt_lt_one hypos hy_lt hc0 hT0) (Nat.cast_nonneg _)
        by_cases hmid : x / 2 < (m : ℝ) ∧ (m : ℝ) < 2 * x
        · have hBm : Bmid m = (m.divisors.card : ℝ) *
              ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) := by
            simp [Bmid, hnear, hmid]
          linarith
        · have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hlog_ge : (1 : ℝ) / 2 ≤ |Real.log (x / (m : ℝ))| := by
            rcases not_and_or.mp hmid with hle | hge
            · push Not at hle
              have hy2 : 2 ≤ x / (m : ℝ) := (le_div_iff₀ hmpos).mpr (by linarith)
              have hl : Real.log 2 ≤ Real.log (x / (m : ℝ)) := Real.log_le_log (by norm_num) hy2
              rw [abs_of_pos (by linarith)]
              linarith
            · push Not at hge
              have hy2 : 2 ≤ (m : ℝ) / x := (le_div_iff₀ hx0).mpr (by linarith)
              have hl : Real.log 2 ≤ Real.log ((m : ℝ) / x) := Real.log_le_log (by norm_num) hy2
              have hinv : Real.log (x / (m : ℝ)) = -Real.log ((m : ℝ) / x) := by
                rw [Real.log_div hx0.ne' hmpos.ne', Real.log_div hmpos.ne' hx0.ne']; ring
              rw [hinv, abs_neg, abs_of_pos (by linarith)]
              linarith
          have hfar_le :
              (m.divisors.card : ℝ) * ((x / (m : ℝ)) ^ c / (π * T * |Real.log (x / (m : ℝ))|)) ≤
              Bfar m := by
            dsimp only [Bfar]
            rw [Real.div_rpow hx0.le hmpos.le]
            calc (m.divisors.card : ℝ) * (x ^ c / (m : ℝ) ^ c / (π * T * |Real.log (x / (m : ℝ))|))
                ≤ (m.divisors.card : ℝ) * (x ^ c / (m : ℝ) ^ c / (π * T * (1 / 2))) := by gcongr
              _ = 2 * x ^ c / (π * T) * ((m.divisors.card : ℝ) / (m : ℝ) ^ c) := by ring
          linarith
  have hsum_Bnear : Summable Bnear := by
    refine summable_of_ne_finset_zero (s := {N, N + 1}) fun n hn => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    simp [Bnear, hn]
  have hsum_Bmid : Summable Bmid := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 (2 * N + 2)) fun n hn => ?_
    simp only [Finset.mem_Icc] at hn
    dsimp only [Bmid]
    split_ifs with h
    · exfalso
      rcases h with ⟨_, hlt1, hlt2⟩
      have h1 : 1 ≤ n := Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.cast_zero] at hlt1; linarith)
      have h2 : n ≤ 2 * N + 2 := by
        have : (n : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by push_cast; linarith
        exact (Nat.cast_lt.mp this).le
      exact hn ⟨h1, h2⟩
    · rfl
  have hsum_Bfar : Summable Bfar := hsum_d.mul_left _
  have hsum_B : Summable (fun n => Bnear n + Bmid n + Bfar n) :=
    (hsum_Bnear.add hsum_Bmid).add hsum_Bfar
  have hsum_norm : Summable (fun n => ‖ind n - (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T‖) :=
    hsum_B.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  have hmain : ‖∑' n : ℕ, (ind n - (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T)‖ ≤
      (∑' n, Bnear n) + (∑' n, Bmid n) + (∑' n, Bfar n) := by
    have h1 := (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm_le hsum_B)
    rwa [(hsum_Bnear.add hsum_Bmid).tsum_add hsum_Bfar, hsum_Bnear.tsum_add hsum_Bmid] at h1
  have hbound_near : ∑' n, Bnear n ≤ 20 * Cd * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [tsum_eq_sum (s := {N, N + 1})]
    · rw [Finset.sum_pair (by omega : N ≠ N + 1)]
      simp only [Bnear, true_or, or_true, ↓reduceIte]
      have hN1 : (N : ℝ) ≤ 2 * x := by linarith
      have hN2 : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by push_cast; linarith
      have hdN := hCd N (by omega)
      have hdN1 := hCd (N + 1) (by omega)
      have hpow_le : (2 * x) ^ (ε / 2) ≤ 2 * x ^ ((1 : ℝ) / 4 + ε) := by
        rw [Real.mul_rpow (by norm_num) hx0.le]
        have h2e : (2 : ℝ) ^ (ε / 2) ≤ 2 := by
          calc (2 : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        have hxe : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        gcongr
      have h1 : (N.divisors.card : ℝ) ≤ Cd * (2 * x) ^ (ε / 2) := hdN.trans (by gcongr)
      have h2 : ((N + 1).divisors.card : ℝ) ≤ Cd * (2 * x) ^ (ε / 2) := hdN1.trans (by gcongr)
      nlinarith
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      simp [Bnear, hn]
  have hbound_far : ∑' n, Bfar n ≤ Z2 * x ^ ((1 : ℝ) / 4 + ε) := by
    dsimp only [Bfar]
    rw [tsum_mul_left]
    have hpow : x ^ c / x ^ ((3 : ℝ) / 4) = x ^ ((1 : ℝ) / 4 + ε) := by
      rw [← Real.rpow_sub hx0]; congr 1; dsimp [c]; ring
    have hfrac : 2 * x ^ c / (π * T) ≤ x ^ ((1 : ℝ) / 4 + ε) := by
      have hπT : 2 * x ^ ((3 : ℝ) / 4) ≤ π * T := by
        have := Real.pi_gt_three
        have hxp : 0 ≤ x ^ ((3 : ℝ) / 4) := by positivity
        nlinarith
      calc 2 * x ^ c / (π * T)
          ≤ 2 * x ^ c / (2 * x ^ ((3 : ℝ) / 4)) := by gcongr
        _ = x ^ c / x ^ ((3 : ℝ) / 4) := by ring
        _ = x ^ ((1 : ℝ) / 4 + ε) := hpow
    calc 2 * x ^ c / (π * T) * Z2 ≤ x ^ ((1 : ℝ) / 4 + ε) * Z2 := by gcongr
      _ = Z2 * x ^ ((1 : ℝ) / 4 + ε) := mul_comm _ _
  have hbound_mid : ∑' n, Bmid n ≤ 64 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 (2 * N + 2))]
    · exact perron_mid_sum_bound hε hε8 hCd_pos hCd hx hT
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      dsimp only [Bmid]
      split_ifs with h
      · exfalso
        rcases h with ⟨_, hlt1, hlt2⟩
        have h1 : 1 ≤ n := Nat.pos_of_ne_zero (by intro h0; rw [h0, Nat.cast_zero] at hlt1; linarith)
        have h2 : n ≤ 2 * N + 2 := by
          have : (n : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by push_cast; linarith
          exact (Nat.cast_lt.mp this).le
        exact hn ⟨h1, h2⟩
      · rfl
  calc ‖∑' n : ℕ, (ind n - (n.divisors.card : ℂ) * perronInt (x / (n : ℝ)) c T)‖
      ≤ (∑' n, Bnear n) + (∑' n, Bmid n) + (∑' n, Bfar n) := hmain
    _ ≤ 20 * Cd * x ^ ((1 : ℝ) / 4 + ε) + 64 * Cd * (1 + 2 / ε) * x ^ ((1 : ℝ) / 4 + ε) +
        Z2 * x ^ ((1 : ℝ) / 4 + ε) := by linarith [hbound_near, hbound_mid, hbound_far]
    _ = C * x ^ ((1 : ℝ) / 4 + ε) := by dsimp [C]; ring

/- ========================================================================== -/
/- Section 4: Strip bounds and Phragmén-Lindelöf convexity bound for `ζ`      -/
/- ========================================================================== -/

/-- `completedRiemannZeta₀` is uniformly bounded on the vertical strip `-1 ≤ Re s ≤ 2`. -/
lemma norm_completedRiemannZeta₀_strip :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖completedRiemannZeta₀ s‖ ≤ M₀ := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin ((-1 / 2 : ℝ) : ℂ)).1
  have hB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (((1 : ℝ) : ℂ) - 1) • P.f_modif t) (Ioi 0) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin ((1 : ℝ) : ℂ)).1
  let dom : ℝ → ℝ := fun t =>
    ‖(t : ℂ) ^ (((-1 / 2 : ℝ) : ℂ) - 1) • P.f_modif t‖ +
      ‖(t : ℂ) ^ (((1 : ℝ) : ℂ) - 1) • P.f_modif t‖
  have hdom_int : IntegrableOn dom (Ioi 0) := hA.norm.add hB.norm
  let M₀ : ℝ := (∫ t in Ioi (0 : ℝ), dom t) / 2 + 1
  have hdom_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), dom t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ => by dsimp [dom]; positivity
  refine ⟨M₀, by dsimp [M₀]; linarith, fun s hs1 hs2 => ?_⟩
  have heq : completedRiemannZeta₀ s = P.Λ₀ (s / 2) / 2 := rfl
  rw [heq, norm_div, Complex.norm_ofNat]
  have hre1 : -1 / 2 ≤ (s / 2).re := by
    have : (s / 2).re = s.re / 2 := by simp
    linarith
  have hre2 : (s / 2).re ≤ 1 := by
    have : (s / 2).re = s.re / 2 := by simp
    linarith
  have hle_pt : ∀ t ∈ Ioi (0 : ℝ),
      ‖(t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤ dom t := by
    intro t ht
    have ht0 : 0 < t := ht
    dsimp only [dom]
    rw [norm_smul, norm_smul, norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [sub_re, one_re, ofReal_re]
    have hpow : t ^ ((s / 2).re - 1) ≤ t ^ ((-1 / 2 : ℝ) - 1) + t ^ ((1 : ℝ) - 1) := by
      rcases le_total t 1 with ht1 | ht1
      · exact le_add_of_le_of_nonneg
          (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
    calc t ^ ((s / 2).re - 1) * ‖P.f_modif t‖
        ≤ (t ^ ((-1 / 2 : ℝ) - 1) + t ^ ((1 : ℝ) - 1)) * ‖P.f_modif t‖ := by gcongr
      _ = t ^ ((-1 / 2 : ℝ) - 1) * ‖P.f_modif t‖ + t ^ ((1 : ℝ) - 1) * ‖P.f_modif t‖ := by ring
  have hΛ : ‖P.Λ₀ (s / 2)‖ ≤ ∫ t in Ioi (0 : ℝ), dom t := by
    change ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s / 2 - 1) • P.f_modif t‖ ≤ _
    refine norm_integral_le_of_norm_le hdom_int ?_
    exact (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle_pt)
  dsimp only [M₀]
  linarith

/-- Uniform bound on `‖Gamma z‖` in the strip `1 / 4 ≤ Re z ≤ 2`. -/
lemma norm_Gamma_strip {z : ℂ} (hz1 : 1 / 4 ≤ z.re) (hz2 : z.re ≤ 2) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma (1 / 4) + Real.Gamma 2 := by
  have hz0 : 0 < z.re := by linarith
  rw [Complex.Gamma_eq_integral hz0, Complex.GammaIntegral]
  have hA := Real.GammaIntegral_convergent (s := 1 / 4) (by norm_num)
  have hB := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ ((1 : ℝ) / 4 - 1) +
      Real.exp (-t) * t ^ ((2 : ℝ) - 1)) (Ioi 0) := hA.add hB
  have hle : ∀ t ∈ Ioi (0 : ℝ),
      ‖(Real.exp (-t) : ℂ) * (t : ℂ) ^ (z - 1)‖ ≤
        Real.exp (-t) * t ^ ((1 : ℝ) / 4 - 1) + Real.exp (-t) * t ^ ((2 : ℝ) - 1) := by
    intro t ht
    have ht0 : 0 < t := ht
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [sub_re, one_re]
    have hpow : t ^ (z.re - 1) ≤ t ^ ((1 : ℝ) / 4 - 1) + t ^ ((2 : ℝ) - 1) := by
      rcases le_total t 1 with ht1 | ht1
      · exact le_add_of_le_of_nonneg
          (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith)) (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
    calc Real.exp (-t) * t ^ (z.re - 1)
        ≤ Real.exp (-t) * (t ^ ((1 : ℝ) / 4 - 1) + t ^ ((2 : ℝ) - 1)) := by gcongr
      _ = Real.exp (-t) * t ^ ((1 : ℝ) / 4 - 1) + Real.exp (-t) * t ^ ((2 : ℝ) - 1) := by ring
  have hint := norm_integral_le_of_norm_le hdom
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hle))
  rw [integral_add hA hB, ← Real.Gamma_eq_integral (by norm_num),
      ← Real.Gamma_eq_integral (by norm_num)] at hint
  exact hint

lemma norm_cos_le_exp_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp [neg_le_abs]
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; simp [le_abs_self]
  have htri := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  linarith

lemma norm_sin_le_exp_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h : Complex.sin w = Complex.cos (w - (π / 2 : ℝ)) := by
    simpa [Complex.ofReal_div, Complex.ofReal_ofNat] using (Complex.cos_sub_pi_div_two w).symm
  rw [h]
  have him : (w - ((π / 2 : ℝ) : ℂ)).im = w.im := by simp
  simpa [him] using norm_cos_le_exp_im (w - ((π / 2 : ℝ) : ℂ))

/-- Crude exponential bound on `riemannZeta₁` on the strip `-1 / 4 ≤ Re s ≤ 3 / 2`. -/
lemma norm_riemannZeta₁_strip_exp :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 4 ≤ s.re → s.re ≤ 3 / 2 →
      ‖riemannZeta₁ s‖ ≤ C * (1 + |s.im|) ^ 2 * Real.exp (π * |s.im| / 2) := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := norm_completedRiemannZeta₀_strip
  let MΓ : ℝ := Real.Gamma (1 / 4) + Real.Gamma 2
  have hMΓ_pos : 0 < MΓ := by
    dsimp [MΓ]
    have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  -- Compact box `[-1/4, 3/2] × [-1, 1]`
  have hbox_cpt : IsCompact (Icc ((-1 : ℝ) / 4) (3 / 2) ×ℂ Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨Mbox, hMbox⟩ := hbox_cpt.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  let Mbox' : ℝ := max Mbox 0
  let Cfar : ℝ := (9 * M₀ + 1) * MΓ * π ^ ((3 : ℝ) / 4)
  let C : ℝ := max Mbox' Cfar + 1
  refine ⟨C, by dsimp [C, Mbox', Cfar]; positivity, fun s hs1 hs2 => ?_⟩
  by_cases him : |s.im| ≤ 1
  · have hmem : s ∈ Icc ((-1 : ℝ) / 4) (3 / 2) ×ℂ Icc (-1 : ℝ) 1 :=
      ⟨⟨hs1, hs2⟩, abs_le.mp him⟩
    have hb := hMbox s hmem
    have h1 : (1 : ℝ) ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
    have h2 : (1 : ℝ) ≤ Real.exp (π * |s.im| / 2) := Real.one_le_exp (by positivity)
    have hCM : Mbox ≤ C := by dsimp [C, Mbox']; linarith [le_max_left Mbox' Cfar, le_max_left Mbox 0]
    have hC0 : 0 ≤ C := by dsimp [C, Mbox', Cfar]; positivity
    calc ‖riemannZeta₁ s‖ ≤ Mbox := hb
      _ ≤ C := hCM
      _ = C * 1 * 1 := by ring
      _ ≤ C * (1 + |s.im|) ^ 2 * Real.exp (π * |s.im| / 2) := by gcongr
  · push Not at him
    have him0 : s.im ≠ 0 := fun h => by rw [h, abs_zero] at him; linarith
    have hs_ne1 : s ≠ 1 := fun h => him0 (by simp [h])
    have hs_ne0 : s ≠ 0 := fun h => him0 (by simp [h])
    have h1_sub : 1 - s ≠ 0 := sub_ne_zero.mpr hs_ne1.symm
    have hζ1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      have h := riemannZeta_eq_inv_sub_mul hs_ne1
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs_ne1
      rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [hζ1, riemannZeta_eq_mul_completedRiemannZeta₀]
    have hnum_eq :
        (s - 1) * (s * completedRiemannZeta₀ s - 1 - s / (1 - s)) =
        (s - 1) * s * completedRiemannZeta₀ s + 1 := by
      field_simp [h1_sub]
      ring
    rw [mul_div_assoc', hnum_eq]
    -- Use reflection formula for `(Gamma (s / 2 + 1))⁻¹`
    have hrefl : Complex.Gamma (s / 2 + 1) * Complex.Gamma (1 - s / 2) =
        (s / 2) * ((π : ℂ) / Complex.sin ((π : ℂ) * (s / 2))) := by
      have hs2 : s / 2 ≠ 0 := div_ne_zero hs_ne0 two_ne_zero
      rw [Complex.Gamma_add_one _ hs2, mul_assoc, Complex.Gamma_mul_Gamma_one_sub]
    have hΓne : Complex.Gamma (s / 2 + 1) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hsin_ne : Complex.sin ((π : ℂ) * (s / 2)) ≠ 0 := by
      intro hsin
      rw [Complex.sin_eq_zero_iff] at hsin
      rcases hsin with ⟨k, hk⟩
      have himk := congrArg Complex.im hk
      simp only [mul_im, ofReal_re, ofReal_im, div_ofNat_im, div_ofNat_re, zero_mul, add_zero,
        intCast_im, mul_zero] at himk
      have : s.im = 0 := by nlinarith [Real.pi_pos]
      exact him0 this
    have hinvΓ : (Complex.Gamma (s / 2 + 1))⁻¹ =
        Complex.Gamma (1 - s / 2) * Complex.sin ((π : ℂ) * (s / 2)) / ((π : ℂ) * (s / 2)) := by
      have hπne : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hs2ne : s / 2 ≠ 0 := div_ne_zero hs_ne0 two_ne_zero
      apply mul_left_cancel₀ hΓne
      rw [mul_inv_cancel₀ hΓne, ← mul_div_assoc, ← mul_assoc, hrefl]
      have hsin_ne' : Complex.sin (s * (π : ℂ) / 2) ≠ 0 := by
        have heq : s * (π : ℂ) / 2 = (π : ℂ) * (s / 2) := by ring
        rw [heq]; exact hsin_ne
      field_simp [hπne, hs2ne, hsin_ne, hsin_ne']
    rw [div_eq_mul_inv, mul_inv, mul_inv, hinvΓ]
    -- Bound each factor
    have hnum_le : ‖(s - 1) * s * completedRiemannZeta₀ s + 1‖ ≤ (9 * M₀ + 1) * (1 + |s.im|) ^ 2 := by
      have hs_norm : ‖s‖ ≤ 2 + |s.im| := by
        have h1 := Complex.norm_le_abs_re_add_abs_im s
        have h2 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hs1_norm : ‖s - 1‖ ≤ 2 + |s.im| := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (s - 1)
        have h2 : |(s - 1).re| ≤ 2 := by
          simp only [sub_re, one_re]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have h3 : |(s - 1).im| = |s.im| := by simp
        linarith
      have h2t : 2 + |s.im| ≤ 3 * (1 + |s.im|) := by linarith [abs_nonneg s.im]
      have hΛ : ‖completedRiemannZeta₀ s‖ ≤ M₀ := hM₀ s (by linarith) (by linarith)
      have hsq : (1 : ℝ) ≤ (1 + |s.im|) ^ 2 := by nlinarith [abs_nonneg s.im]
      calc ‖(s - 1) * s * completedRiemannZeta₀ s + 1‖
          ≤ ‖(s - 1) * s * completedRiemannZeta₀ s‖ + 1 :=
            (norm_add_le _ (1 : ℂ)).trans_eq (by rw [norm_one])
        _ = ‖s - 1‖ * ‖s‖ * ‖completedRiemannZeta₀ s‖ + 1 := by rw [norm_mul, norm_mul]
        _ ≤ (3 * (1 + |s.im|)) * (3 * (1 + |s.im|)) * M₀ + 1 * (1 + |s.im|) ^ 2 := by
            gcongr
            · linarith
            · linarith
            · linarith
        _ = (9 * M₀ + 1) * (1 + |s.im|) ^ 2 := by ring
    have hΓ_le : ‖Complex.Gamma (1 - s / 2)‖ ≤ MΓ := by
      refine norm_Gamma_strip ?_ ?_
      · simp only [sub_re, one_re, div_ofNat_re]; linarith
      · simp only [sub_re, one_re, div_ofNat_re]; linarith
    have hsin_le : ‖Complex.sin ((π : ℂ) * (s / 2))‖ ≤ Real.exp (π * |s.im| / 2) := by
      have him' : ((π : ℂ) * (s / 2)).im = π * s.im / 2 := by simp; ring
      have habs : |π * s.im / 2| = π * |s.im| / 2 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      simpa [him', habs] using norm_sin_le_exp_im ((π : ℂ) * (s / 2))
    have hden_ge : 1 ≤ ‖(π : ℂ) * (s / 2)‖ := by
      rw [norm_mul, norm_div, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
      have hsn : 1 ≤ ‖s‖ := (le_of_lt him).trans (Complex.abs_im_le_norm s)
      have hπ2 : (2 : ℝ) ≤ π := Real.two_le_pi
      calc (1 : ℝ) ≤ π / 2 * 1 := by linarith
        _ ≤ π / 2 * ‖s‖ := by gcongr
        _ = π * (‖s‖ / 2) := by ring
    have hπpow_le : ‖((π : ℂ) ^ (-s / 2))⁻¹‖ ≤ π ^ ((3 : ℝ) / 4) := by
      rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
      have hre : -(-s / 2).re ≤ 3 / 4 := by
        have : (-s / 2).re = -s.re / 2 := by simp
        linarith
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hre
    have hinv2 : ‖(2 : ℂ)⁻¹‖ ≤ 1 := by rw [norm_inv, Complex.norm_ofNat]; norm_num
    have hCfar_le : Cfar ≤ C := by dsimp [C]; linarith [le_max_right Mbox' Cfar]
    rw [norm_mul, norm_mul, norm_mul, norm_div, norm_mul]
    calc ‖(s - 1) * s * completedRiemannZeta₀ s + 1‖ *
          (‖(2 : ℂ)⁻¹‖ * ‖((π : ℂ) ^ (-s / 2))⁻¹‖ *
            (‖Complex.Gamma (1 - s / 2)‖ * ‖Complex.sin ((π : ℂ) * (s / 2))‖ / ‖(π : ℂ) * (s / 2)‖))
        ≤ ((9 * M₀ + 1) * (1 + |s.im|) ^ 2) *
          (1 * π ^ ((3 : ℝ) / 4) * (MΓ * Real.exp (π * |s.im| / 2) / 1)) := by
            gcongr
      _ = Cfar * (1 + |s.im|) ^ 2 * Real.exp (π * |s.im| / 2) := by dsimp [Cfar]; ring
      _ ≤ C * (1 + |s.im|) ^ 2 * Real.exp (π * |s.im| / 2) := by gcongr

/-- Reusable Phragmén-Lindelöf interpolation on a vertical strip `a ≤ Re z ≤ b` with exponential
interior growth and power-law bounds on the two vertical edges. -/
lemma phragmen_lindelof_power_strip {f : ℂ → ℂ} {a b α β M_a M_b C_in A_in : ℝ}
    (hab : a < b) (hMa : 0 ≤ M_a) (hMb : 0 ≤ M_b) (hCin : 0 ≤ C_in) (hAin : 0 ≤ A_in)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo a b))
    (hin : ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖f z‖ ≤ C_in * (1 + |z.im|) ^ 2 * Real.exp (A_in * |z.im|))
    (hed_a : ∀ t : ℝ, ‖f ((a : ℂ) + (t : ℂ) * I)‖ ≤ M_a * (1 + |t|) ^ α)
    (hed_b : ∀ t : ℝ, ‖f ((b : ℂ) + (t : ℂ) * I)‖ ≤ M_b * (1 + |t|) ^ β) :
    ∃ K : ℝ, 0 < K ∧ ∀ σ : ℝ, a ≤ σ → σ ≤ b → ∀ T : ℝ, 2 ≤ T →
      ‖f ((σ : ℂ) + (T : ℂ) * I)‖ ≤
        K * T ^ (α * (b - σ) / (b - a) + β * (σ - a) / (b - a)) := by
  let Ka : ℝ := M_a * Real.exp (a ^ 2 + α ^ 2 / 4) * (2 : ℝ) ^ α
  let Kb : ℝ := M_b * Real.exp (b ^ 2 + β ^ 2 / 4) * (2 : ℝ) ^ β
  let K : ℝ := max Ka Kb + 1
  have hKpos : 0 < K := by dsimp [K, Ka, Kb]; positivity
  refine ⟨K, hKpos, fun σ hσa hσb T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  let L : ℂ → ℂ := fun s =>
    (α : ℂ) * ((b : ℂ) - s) / ((b - a : ℝ) : ℂ) +
      (β : ℂ) * (s - (a : ℂ)) / ((b - a : ℝ) : ℂ)
  have hLre : ∀ z : ℂ, (L z).re = α * (b - z.re) / (b - a) + β * (z.re - a) / (b - a) := by
    intro z
    dsimp only [L]
    have h1 : (((α : ℂ) * ((b : ℂ) - z)) / ((b - a : ℝ) : ℂ)).re = α * (b - z.re) / (b - a) := by
      rw [div_ofReal_re]; simp
    have h2 : (((β : ℂ) * (z - (a : ℂ))) / ((b - a : ℝ) : ℂ)).re = β * (z.re - a) / (b - a) := by
      rw [div_ofReal_re]; simp
    rw [add_re, h1, h2]
  let g : ℂ → ℂ := fun s =>
    f s * Complex.exp ((s - (T : ℂ) * I) ^ 2) * (T : ℂ) ^ (-L s)
  have hg_diff : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo a b) := by
    have h1 : Differentiable ℂ (fun s : ℂ => Complex.exp ((s - (T : ℂ) * I) ^ 2)) := by fun_prop
    have hLdiff : Differentiable ℂ L := by
      dsimp only [L]
      fun_prop
    have h2 : Differentiable ℂ (fun s : ℂ => (T : ℂ) ^ (-L s)) := fun s =>
      ((hLdiff s).hasDerivAt.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hT0.ne'))).differentiableAt
    exact ⟨(hf.1.mul h1.differentiableOn).mul h2.differentiableOn,
      (hf.2.mul h1.continuous.continuousOn).mul h2.continuous.continuousOn⟩
  -- Helper: `‖cexp ((z - T * I)^2)‖ = exp (z.re ^ 2 - (z.im - T) ^ 2)`
  have hnorm_gauss : ∀ z : ℂ,
      ‖Complex.exp ((z - (T : ℂ) * I) ^ 2)‖ = Real.exp (z.re ^ 2 - (z.im - T) ^ 2) := by
    intro z
    rw [Complex.norm_exp]
    congr 1
    simp [sq, Complex.mul_re]
  -- Helper: `‖(T : ℂ) ^ (-L z)‖ = T ^ (-(L z).re)`
  have hnorm_T : ∀ z : ℂ, ‖(T : ℂ) ^ (-L z)‖ = T ^ (-(L z).re) := by
    intro z
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hT0, neg_re]
  -- Helper: edge bound `((1 + |t|) / T) ^ γ * exp (-(t - T)^2) ≤ 2 ^ γ * exp (γ^2 / 4)`
  have hedge_aux : ∀ γ : ℝ, 0 ≤ γ → ∀ t : ℝ,
      ((1 + |t|) / T) ^ γ * Real.exp (-(t - T) ^ 2) ≤ (2 : ℝ) ^ γ * Real.exp (γ ^ 2 / 4) := by
    intro γ hγ t
    have h1 : (1 + |t|) / T ≤ 2 * Real.exp |t - T| := by
      have htri : |t| ≤ |t - T| + T := by
        have := abs_add_le (t - T) T
        simpa [sub_add_cancel, abs_of_pos hT0] using this
      have hq : (1 + |t|) / T ≤ 2 * (1 + |t - T|) := by
        rw [div_le_iff₀ hT0]
        nlinarith [abs_nonneg (t - T)]
      have hexp : 1 + |t - T| ≤ Real.exp |t - T| := by linarith [Real.add_one_le_exp |t - T|]
      linarith
    have hpow : ((1 + |t|) / T) ^ γ ≤ (2 : ℝ) ^ γ * Real.exp (γ * |t - T|) := by
      calc ((1 + |t|) / T) ^ γ
          ≤ (2 * Real.exp |t - T|) ^ γ := Real.rpow_le_rpow (by positivity) h1 hγ
        _ = (2 : ℝ) ^ γ * (Real.exp |t - T|) ^ γ := Real.mul_rpow (by norm_num) (Real.exp_pos _).le
        _ = (2 : ℝ) ^ γ * Real.exp (γ * |t - T|) := by
            rw [← Real.exp_mul]; congr 2; ring
    have hcsq : γ * |t - T| - (t - T) ^ 2 ≤ γ ^ 2 / 4 := by
      have hsq : (|t - T| - γ / 2) ^ 2 ≥ 0 := sq_nonneg _
      have habs : |t - T| ^ 2 = (t - T) ^ 2 := sq_abs (t - T)
      nlinarith
    calc ((1 + |t|) / T) ^ γ * Real.exp (-(t - T) ^ 2)
        ≤ ((2 : ℝ) ^ γ * Real.exp (γ * |t - T|)) * Real.exp (-(t - T) ^ 2) := by gcongr
      _ = (2 : ℝ) ^ γ * Real.exp (γ * |t - T| - (t - T) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ γ * Real.exp (γ ^ 2 / 4) := by gcongr
  -- Growth bound inside strip: `g` is uniformly bounded on `re ⁻¹' Ioo a b`!
  have hgrowth : ∃ c < π / (b - a), ∃ B : ℝ,
      g =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Ioo a b)]
        fun z => Real.exp (B * Real.exp (c * |z.im|)) := by
    refine ⟨0, div_pos Real.pi_pos hba, 0, ?_⟩
    let M_in : ℝ :=
      C_in * Real.exp (max (a ^ 2) (b ^ 2) + (A_in + 2) * T + (A_in + 2) ^ 2 / 4)
    rw [Asymptotics.isBigO_iff]
    refine ⟨M_in, ?_⟩
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun z hz => ?_
    have hza : a ≤ z.re := hz.1.le
    have hzb : z.re ≤ b := hz.2.le
    simp only [zero_mul, Real.exp_zero, Real.norm_eq_abs, abs_one, mul_one]
    have hLnn : 0 ≤ (L z).re := by
      rw [hLre]
      have h1 : 0 ≤ α * (b - z.re) / (b - a) := div_nonneg (mul_nonneg hα (by linarith)) hba.le
      have h2 : 0 ≤ β * (z.re - a) / (b - a) := div_nonneg (mul_nonneg hβ (by linarith)) hba.le
      linarith
    have hTle1 : ‖(T : ℂ) ^ (-L z)‖ ≤ 1 := by
      rw [hnorm_T]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have hre2 : z.re ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
      rcases le_total 0 z.re with h0 | h0
      · have : z.re ^ 2 ≤ b ^ 2 := by nlinarith
        exact this.trans (le_max_right _ _)
      · have : z.re ^ 2 ≤ a ^ 2 := by nlinarith
        exact this.trans (le_max_left _ _)
    have h1t : (1 + |z.im|) ^ 2 ≤ Real.exp (2 * |z.im|) := by
      have h1 : 1 + |z.im| ≤ Real.exp |z.im| := by linarith [Real.add_one_le_exp |z.im|]
      calc (1 + |z.im|) ^ 2 ≤ (Real.exp |z.im|) ^ 2 := by gcongr
        _ = Real.exp (2 * |z.im|) := by rw [← Real.exp_nat_mul]; push_cast; rfl
    have hexp_le :
        2 * |z.im| + A_in * |z.im| + (z.re ^ 2 - (z.im - T) ^ 2) ≤
          max (a ^ 2) (b ^ 2) + (A_in + 2) * T + (A_in + 2) ^ 2 / 4 := by
      have htri : |z.im| ≤ |z.im - T| + T := by
        have := abs_add_le (z.im - T) T
        simpa [sub_add_cancel, abs_of_pos hT0] using this
      have hsq : (|z.im - T| - (A_in + 2) / 2) ^ 2 ≥ 0 := sq_nonneg _
      have habs : |z.im - T| ^ 2 = (z.im - T) ^ 2 := sq_abs (z.im - T)
      nlinarith
    rw [norm_mul, norm_mul, hnorm_gauss]
    calc ‖f z‖ * Real.exp (z.re ^ 2 - (z.im - T) ^ 2) * ‖(T : ℂ) ^ (-L z)‖
        ≤ (C_in * (1 + |z.im|) ^ 2 * Real.exp (A_in * |z.im|)) *
            Real.exp (z.re ^ 2 - (z.im - T) ^ 2) * 1 := by
              gcongr
              exact hin z hza hzb
      _ ≤ C_in * Real.exp (2 * |z.im|) * Real.exp (A_in * |z.im|) *
            Real.exp (z.re ^ 2 - (z.im - T) ^ 2) := by
              rw [mul_one]; gcongr
      _ = C_in * Real.exp (2 * |z.im| + A_in * |z.im| + (z.re ^ 2 - (z.im - T) ^ 2)) := by
              rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
      _ ≤ M_in := by dsimp [M_in]; gcongr
  -- Boundary `Re z = a`
  have hle_a : ∀ z : ℂ, z.re = a → ‖g z‖ ≤ K := by
    intro z hza
    have hz_eq : z = (a : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hza]
    have hLza : (L z).re = α := by
      rw [hLre, hza, sub_self, mul_zero, zero_div, add_zero, mul_div_cancel_right₀ _ hba.ne']
    rw [norm_mul, norm_mul, hnorm_gauss, hnorm_T, hza, hLza]
    have hfz : ‖f z‖ ≤ M_a * (1 + |z.im|) ^ α := by
      simpa [← hz_eq] using hed_a z.im
    have hcomb : (1 + |z.im|) ^ α * T ^ (-α) = ((1 + |z.im|) / T) ^ α := by
      rw [Real.div_rpow (by positivity) hT0.le, Real.rpow_neg hT0.le, div_eq_mul_inv]
    have hexp_split : Real.exp (a ^ 2 - (z.im - T) ^ 2) = Real.exp (a ^ 2) * Real.exp (-(z.im - T) ^ 2) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    calc ‖f z‖ * Real.exp (a ^ 2 - (z.im - T) ^ 2) * T ^ (-α)
        ≤ (M_a * (1 + |z.im|) ^ α) * Real.exp (a ^ 2 - (z.im - T) ^ 2) * T ^ (-α) := by gcongr
      _ = M_a * Real.exp (a ^ 2) * (((1 + |z.im|) ^ α * T ^ (-α)) * Real.exp (-(z.im - T) ^ 2)) := by
          rw [hexp_split]; ring
      _ = M_a * Real.exp (a ^ 2) * (((1 + |z.im|) / T) ^ α * Real.exp (-(z.im - T) ^ 2)) := by
          rw [hcomb]
      _ ≤ M_a * Real.exp (a ^ 2) * ((2 : ℝ) ^ α * Real.exp (α ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (hedge_aux α hα z.im) (by positivity)
      _ = Ka := by dsimp [Ka]; rw [Real.exp_add]; ring
      _ ≤ K := by dsimp [K]; linarith [le_max_left Ka Kb]
  -- Boundary `Re z = b`
  have hle_b : ∀ z : ℂ, z.re = b → ‖g z‖ ≤ K := by
    intro z hzb
    have hz_eq : z = (b : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [hzb]
    have hLzb : (L z).re = β := by
      rw [hLre, hzb, sub_self, mul_zero, zero_div, zero_add, mul_div_cancel_right₀ _ hba.ne']
    rw [norm_mul, norm_mul, hnorm_gauss, hnorm_T, hzb, hLzb]
    have hfz : ‖f z‖ ≤ M_b * (1 + |z.im|) ^ β := by
      simpa [← hz_eq] using hed_b z.im
    have hcomb : (1 + |z.im|) ^ β * T ^ (-β) = ((1 + |z.im|) / T) ^ β := by
      rw [Real.div_rpow (by positivity) hT0.le, Real.rpow_neg hT0.le, div_eq_mul_inv]
    have hexp_split : Real.exp (b ^ 2 - (z.im - T) ^ 2) = Real.exp (b ^ 2) * Real.exp (-(z.im - T) ^ 2) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    calc ‖f z‖ * Real.exp (b ^ 2 - (z.im - T) ^ 2) * T ^ (-β)
        ≤ (M_b * (1 + |z.im|) ^ β) * Real.exp (b ^ 2 - (z.im - T) ^ 2) * T ^ (-β) := by gcongr
      _ = M_b * Real.exp (b ^ 2) * (((1 + |z.im|) ^ β * T ^ (-β)) * Real.exp (-(z.im - T) ^ 2)) := by
          rw [hexp_split]; ring
      _ = M_b * Real.exp (b ^ 2) * (((1 + |z.im|) / T) ^ β * Real.exp (-(z.im - T) ^ 2)) := by
          rw [hcomb]
      _ ≤ M_b * Real.exp (b ^ 2) * ((2 : ℝ) ^ β * Real.exp (β ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left (hedge_aux β hβ z.im) (by positivity)
      _ = Kb := by dsimp [Kb]; rw [Real.exp_add]; ring
      _ ≤ K := by dsimp [K]; linarith [le_max_right Ka Kb]
  -- Apply `PhragmenLindelof.vertical_strip` at `z = σ + T * I`
  have hPL := PhragmenLindelof.vertical_strip hg_diff hgrowth hle_a hle_b
    (z := (σ : ℂ) + (T : ℂ) * I) (by simpa using hσa) (by simpa using hσb)
  rw [norm_mul, norm_mul, hnorm_gauss, hnorm_T] at hPL
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero,
    add_im, mul_im, zero_add, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hPL
  have hLval : (L ((σ : ℂ) + (T : ℂ) * I)).re = α * (b - σ) / (b - a) + β * (σ - a) / (b - a) := by
    rw [hLre]; simp
  rw [hLval] at hPL
  have hge1 : 1 ≤ Real.exp (σ ^ 2) := Real.one_le_exp (sq_nonneg σ)
  have hTpow_pos : 0 < T ^ (α * (b - σ) / (b - a) + β * (σ - a) / (b - a)) := by positivity
  have h1 : ‖f ((σ : ℂ) + (T : ℂ) * I)‖ *
      T ^ (-(α * (b - σ) / (b - a) + β * (σ - a) / (b - a))) ≤ K := by
    calc ‖f ((σ : ℂ) + (T : ℂ) * I)‖ * T ^ (-(α * (b - σ) / (b - a) + β * (σ - a) / (b - a)))
        = ‖f ((σ : ℂ) + (T : ℂ) * I)‖ * 1 * T ^ (-(α * (b - σ) / (b - a) + β * (σ - a) / (b - a))) := by
          ring
      _ ≤ ‖f ((σ : ℂ) + (T : ℂ) * I)‖ * Real.exp (σ ^ 2) *
            T ^ (-(α * (b - σ) / (b - a) + β * (σ - a) / (b - a))) := by gcongr
      _ ≤ K := hPL
  have hmul := mul_le_mul_of_nonneg_right h1 hTpow_pos.le
  rw [mul_assoc, ← Real.rpow_add hT0, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
  exact hmul

/-- The functional-equation factor `χ(s) = 2 * (2π)^{s-1} * Γ(1 - s) * cos(π (1 - s) / 2)`. -/
def chi (s : ℂ) : ℂ :=
  2 * ((2 * π : ℝ) : ℂ) ^ (s - 1) * Complex.Gamma (1 - s) * Complex.cos ((π : ℂ) * (1 - s) / 2)

lemma zeta_eq_chi_mul {s : ℂ} (hs : s.im ≠ 0) :
    riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs
    have := congrArg Complex.im h
    simpa using this
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs
    have : s = 0 := by linear_combination -h
    simp [this]
  have hfe := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at hfe
  rw [hfe, chi, neg_sub]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Exact norm-squared of `Γ(1 - i t)` for `t ≠ 0` via Euler reflection. -/
lemma norm_Gamma_one_sub_I_mul_sq {t : ℝ} (ht : t ≠ 0) :
    ‖Complex.Gamma (1 - (t : ℂ) * I)‖ ^ 2 = π * t / Real.sinh (π * t) := by
  have hconj : conj (Complex.Gamma (1 - (t : ℂ) * I)) = Complex.Gamma (1 + (t : ℂ) * I) := by
    rw [← Complex.Gamma_conj]
    congr 1
    simp [sub_eq_add_neg]
  have hsq : (‖Complex.Gamma (1 - (t : ℂ) * I)‖ ^ 2 : ℂ) =
      Complex.Gamma (1 + (t : ℂ) * I) * Complex.Gamma (1 - (t : ℂ) * I) := by
    rw [← hconj, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have htI : (t : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht) Complex.I_ne_zero
  have hprod : Complex.Gamma (1 + (t : ℂ) * I) * Complex.Gamma (1 - (t : ℂ) * I) =
      (((π * t / Real.sinh (π * t) : ℝ) : ℂ)) := by
    rw [add_comm (1 : ℂ), Complex.Gamma_add_one _ htI, mul_assoc, Complex.Gamma_mul_Gamma_one_sub]
    have hsin : Complex.sin ((π : ℂ) * ((t : ℂ) * I)) = ((Real.sinh (π * t) : ℝ) : ℂ) * I := by
      have : (π : ℂ) * ((t : ℂ) * I) = (((π * t : ℝ) : ℂ)) * I := by push_cast; ring
      rw [this, Complex.sin_mul_I, Complex.ofReal_sinh]
    rw [hsin]
    have hsh : Real.sinh (π * t) ≠ 0 := Real.sinh_eq_zero.not.mpr (mul_ne_zero Real.pi_pos.ne' ht)
    have hshC : ((Real.sinh (π * t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsh
    push_cast
    field_simp [hshC, Complex.I_ne_zero]
  rw [hprod] at hsq
  exact_mod_cast hsq

/-- Bound on `‖chi (t * I)‖` along `Re s = 0`. -/
lemma norm_chi_re_zero (t : ℝ) : ‖chi ((t : ℂ) * I)‖ ≤ 2 * (1 + |t|) ^ ((1 : ℝ) / 2) := by
  unfold chi
  have h2π : (0 : ℝ) < 2 * π := by positivity
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos h2π]
  have hre : ((t : ℂ) * I - 1).re = -1 := by simp
  rw [hre, Real.rpow_neg_one]
  have hcoef : 2 * (2 * π)⁻¹ = 1 / π := by field_simp [Real.pi_pos.ne']
  rw [hcoef]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · have hcos : Complex.cos ((π : ℂ) * (1 - (t : ℂ) * I) / 2) =
        ((Real.sinh (π * t / 2) : ℝ) : ℂ) * I := by
      have harg : (π : ℂ) * (1 - (t : ℂ) * I) / 2 = (π : ℂ) / 2 - (((π * t / 2 : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [harg, Complex.cos_pi_div_two_sub, Complex.sin_mul_I, Complex.ofReal_sinh]
    have hsq_le : (‖Complex.Gamma (1 - (t : ℂ) * I)‖ *
        ‖Complex.cos ((π : ℂ) * (1 - (t : ℂ) * I) / 2)‖) ^ 2 ≤ π * |t| / 2 := by
      rw [mul_pow, norm_Gamma_one_sub_I_mul_sq ht, hcos, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h2u : Real.sinh (π * t) = 2 * Real.sinh (π * t / 2) * Real.cosh (π * t / 2) := by
        have := Real.sinh_two_mul (π * t / 2)
        have h : 2 * (π * t / 2) = π * t := by ring
        rw [h] at this
        exact this
      have hsh_ne : Real.sinh (π * t / 2) ≠ 0 :=
        Real.sinh_eq_zero.not.mpr (by intro h; apply ht; nlinarith [Real.pi_pos])
      have hch_pos : 0 < Real.cosh (π * t / 2) := Real.cosh_pos _
      rw [h2u]
      have hsimp : π * t / (2 * Real.sinh (π * t / 2) * Real.cosh (π * t / 2)) *
          Real.sinh (π * t / 2) ^ 2 = (π * t / 2) * (Real.sinh (π * t / 2) / Real.cosh (π * t / 2)) := by
        field_simp [hsh_ne, hch_pos.ne']
      rw [hsimp]
      have htanh : |Real.sinh (π * t / 2) / Real.cosh (π * t / 2)| ≤ 1 := by
        rw [abs_div, abs_of_pos hch_pos, div_le_one hch_pos, abs_le, Real.sinh_eq, Real.cosh_eq]
        constructor <;> linarith [Real.exp_pos (π * t / 2), Real.exp_pos (-(π * t / 2))]
      calc (π * t / 2) * (Real.sinh (π * t / 2) / Real.cosh (π * t / 2))
          ≤ |(π * t / 2) * (Real.sinh (π * t / 2) / Real.cosh (π * t / 2))| := le_abs_self _
        _ = |π * t / 2| * |Real.sinh (π * t / 2) / Real.cosh (π * t / 2)| := abs_mul _ _
        _ ≤ |π * t / 2| * 1 := by gcongr
        _ = π * |t| / 2 := by rw [mul_one, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
    have hprod_le : ‖Complex.Gamma (1 - (t : ℂ) * I)‖ *
        ‖Complex.cos ((π : ℂ) * (1 - (t : ℂ) * I) / 2)‖ ≤ Real.sqrt (π * |t| / 2) := by
      rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact Real.sqrt_le_sqrt hsq_le
    have h1 : Real.sqrt (π * |t| / 2) ≤ Real.sqrt π * (1 + |t|) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.mul_rpow Real.pi_pos.le (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      nlinarith [Real.pi_pos, abs_nonneg t]
    have hπ1 : 1 / π * Real.sqrt π ≤ 2 := by
      have : Real.sqrt π ≤ π := by
        rw [Real.sqrt_le_left Real.pi_pos.le]
        nlinarith [Real.pi_gt_three]
      calc 1 / π * Real.sqrt π ≤ 1 / π * π := by gcongr
        _ = 1 := one_div_mul_cancel Real.pi_pos.ne'
        _ ≤ 2 := by norm_num
    calc 1 / π * ‖Complex.Gamma (1 - (t : ℂ) * I)‖ *
          ‖Complex.cos ((π : ℂ) * (1 - (t : ℂ) * I) / 2)‖
        = 1 / π * (‖Complex.Gamma (1 - (t : ℂ) * I)‖ *
            ‖Complex.cos ((π : ℂ) * (1 - (t : ℂ) * I) / 2)‖) := by ring
      _ ≤ 1 / π * Real.sqrt (π * |t| / 2) := by gcongr
      _ ≤ 1 / π * (Real.sqrt π * (1 + |t|) ^ ((1 : ℝ) / 2)) := by gcongr
      _ = (1 / π * Real.sqrt π) * (1 + |t|) ^ ((1 : ℝ) / 2) := by ring
      _ ≤ 2 * (1 + |t|) ^ ((1 : ℝ) / 2) := by gcongr

/-- Bound on `‖chi (-1 + t * I)‖` along `Re s = -1`. -/
lemma norm_chi_re_neg_one (t : ℝ) :
    ‖chi ((-1 : ℂ) + (t : ℂ) * I)‖ ≤ 8 * (Real.Gamma (1 / 4) + Real.Gamma 2 + 1) * (1 + |t|) ^ ((3 : ℝ) / 2) := by
  unfold chi
  have h2π : (0 : ℝ) < 2 * π := by positivity
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_cpow_eq_rpow_re_of_pos h2π]
  have hre : ((-1 : ℂ) + (t : ℂ) * I - 1).re = -2 := by simp; norm_num
  rw [hre]
  have hcoef : 2 * (2 * π) ^ (-2 : ℝ) ≤ 1 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2π.le, Real.rpow_natCast]
    have : 2 ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact this
  have h1s : 1 - ((-1 : ℂ) + (t : ℂ) * I) = (2 : ℂ) - (t : ℂ) * I := by ring
  rw [h1s]
  have hcos : Complex.cos ((π : ℂ) * ((2 : ℂ) - (t : ℂ) * I) / 2) = -((Real.cosh (π * t / 2) : ℝ) : ℂ) := by
    have harg : (π : ℂ) * ((2 : ℂ) - (t : ℂ) * I) / 2 = -(((π * t / 2 : ℝ) : ℂ) * I) + (π : ℂ) := by
      push_cast; ring
    rw [harg, Complex.cos_add_pi, Complex.cos_neg, Complex.cos_mul_I, Complex.ofReal_cosh]
  rw [hcos, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _)]
  by_cases ht1 : |t| ≤ 1
  · have hΓ : ‖Complex.Gamma ((2 : ℂ) - (t : ℂ) * I)‖ ≤ Real.Gamma (1 / 4) + Real.Gamma 2 := by
      refine norm_Gamma_strip ?_ ?_
      · simp; norm_num
      · simp
    have hch : Real.cosh (π * t / 2) ≤ 8 := by
      rw [Real.cosh_eq]
      have h1 : |π * t / 2| ≤ 2 := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
        have := Real.pi_lt_four
        nlinarith
      have h2 : Real.exp (π * t / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [le_abs_self (π * t / 2)])
      have h3 : Real.exp (-(π * t / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [neg_le_abs (π * t / 2)])
      have he2 : Real.exp 2 ≤ 8 := by
        have h := Real.exp_one_lt_d9
        have hpos := Real.exp_pos 1
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      linarith
    have hpow : (1 : ℝ) ≤ (1 + |t|) ^ ((3 : ℝ) / 2) :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
    have hΓpos : 0 < Real.Gamma (1 / 4) + Real.Gamma 2 := by
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc 2 * (2 * π) ^ (-2 : ℝ) * ‖Complex.Gamma ((2 : ℂ) - (t : ℂ) * I)‖ * Real.cosh (π * t / 2)
        ≤ 1 * (Real.Gamma (1 / 4) + Real.Gamma 2) * 8 := by gcongr
      _ ≤ 8 * (Real.Gamma (1 / 4) + Real.Gamma 2 + 1) * 1 := by linarith
      _ ≤ 8 * (Real.Gamma (1 / 4) + Real.Gamma 2 + 1) * (1 + |t|) ^ ((3 : ℝ) / 2) := by gcongr
  · push Not at ht1
    have ht : t ≠ 0 := fun h => by rw [h, abs_zero] at ht1; linarith
    have hΓstep : Complex.Gamma ((2 : ℂ) - (t : ℂ) * I) =
        (1 - (t : ℂ) * I) * Complex.Gamma (1 - (t : ℂ) * I) := by
      have hne : (1 : ℂ) - (t : ℂ) * I ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this
      have := Complex.Gamma_add_one ((1 : ℂ) - (t : ℂ) * I) hne
      convert this using 2
      ring
    have hsq_le : (‖Complex.Gamma ((2 : ℂ) - (t : ℂ) * I)‖ * Real.cosh (π * t / 2)) ^ 2 ≤
        16 * (1 + |t|) ^ 3 := by
      rw [hΓstep, norm_mul, mul_pow, mul_pow, norm_Gamma_one_sub_I_mul_sq ht]
      have h1t : ‖(1 : ℂ) - (t : ℂ) * I‖ ^ 2 = 1 + t ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; ring
      rw [h1t]
      have h2u : Real.sinh (π * t) = 2 * Real.sinh (π * t / 2) * Real.cosh (π * t / 2) := by
        have := Real.sinh_two_mul (π * t / 2)
        have h : 2 * (π * t / 2) = π * t := by ring
        rw [h] at this
        exact this
      have hsh_ne : Real.sinh (π * t / 2) ≠ 0 :=
        Real.sinh_eq_zero.not.mpr (by intro h; apply ht; nlinarith [Real.pi_pos])
      have hch_pos : 0 < Real.cosh (π * t / 2) := Real.cosh_pos _
      rw [h2u]
      have hsimp : (1 + t ^ 2) * (π * t / (2 * Real.sinh (π * t / 2) * Real.cosh (π * t / 2))) *
          Real.cosh (π * t / 2) ^ 2 =
          (1 + t ^ 2) * (π * t / 2) * (Real.cosh (π * t / 2) / Real.sinh (π * t / 2)) := by
        field_simp [hsh_ne, hch_pos.ne']
      rw [hsimp]
      -- For `|t| > 1`, `|π * t / 2| ≥ 3 / 2`, so `|cosh u / sinh u| ≤ 2`
      have hcoth : |Real.cosh (π * t / 2) / Real.sinh (π * t / 2)| ≤ 2 := by
        set u : ℝ := |π * t / 2|
        have hu : 3 / 2 ≤ u := by
          dsimp [u]
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
          nlinarith [Real.pi_gt_three]
        have habs_ch : Real.cosh (π * t / 2) = Real.cosh u := by
          dsimp [u]; rcases le_total 0 (π * t / 2) with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_nonpos h, Real.cosh_neg]
        have habs_sh : |Real.sinh (π * t / 2)| = Real.sinh u := by
          dsimp [u]; rcases le_total 0 (π * t / 2) with h | h
          · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
          · rw [abs_of_nonpos h, Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        rw [abs_div, abs_of_pos hch_pos, habs_ch, habs_sh]
        have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr (by linarith)
        rw [div_le_iff₀ hsh_pos, Real.cosh_eq, Real.sinh_eq]
        have hexp : 3 ≤ Real.exp (2 * u) := by
          have := Real.add_one_le_exp (2 * u); linarith
        have hmul : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
        have h2e : Real.exp u * Real.exp u = Real.exp (2 * u) := by
          rw [← Real.exp_add]; congr 1; ring
        have hpos_e : 0 < Real.exp u := Real.exp_pos u
        nlinarith [mul_pos hpos_e hpos_e]
      have h1t_le : (1 + t ^ 2) * (π * |t| / 2) * 2 ≤ 16 * (1 + |t|) ^ 3 := by
        have hπ4 := Real.pi_lt_four
        have htsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
        rw [htsq]
        have ha : 0 ≤ |t| := abs_nonneg t
        nlinarith [sq_nonneg |t|, mul_nonneg ha (sq_nonneg |t|)]
      calc (1 + t ^ 2) * (π * t / 2) * (Real.cosh (π * t / 2) / Real.sinh (π * t / 2))
          ≤ |(1 + t ^ 2) * (π * t / 2) * (Real.cosh (π * t / 2) / Real.sinh (π * t / 2))| :=
            le_abs_self _
        _ = (1 + t ^ 2) * (π * |t| / 2) * |Real.cosh (π * t / 2) / Real.sinh (π * t / 2)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 + t ^ 2),
                abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
        _ ≤ (1 + t ^ 2) * (π * |t| / 2) * 2 := by gcongr
        _ ≤ 16 * (1 + |t|) ^ 3 := h1t_le
    have hprod_le : ‖Complex.Gamma ((2 : ℂ) - (t : ℂ) * I)‖ * Real.cosh (π * t / 2) ≤
        4 * (1 + |t|) ^ ((3 : ℝ) / 2) := by
      have h1 : ‖Complex.Gamma ((2 : ℂ) - (t : ℂ) * I)‖ * Real.cosh (π * t / 2) ≤
          Real.sqrt (16 * (1 + |t|) ^ 3) := by
        rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg _) (Real.cosh_pos _).le)]
        exact Real.sqrt_le_sqrt hsq_le
      refine h1.trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by norm_num,
          Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hΓpos : 0 ≤ Real.Gamma (1 / 4) + Real.Gamma 2 := by
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
      have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    calc 2 * (2 * π) ^ (-2 : ℝ) * ‖Complex.Gamma ((2 : ℂ) - (t : ℂ) * I)‖ * Real.cosh (π * t / 2)
        = (2 * (2 * π) ^ (-2 : ℝ)) * (‖Complex.Gamma ((2 : ℂ) - (t : ℂ) * I)‖ * Real.cosh (π * t / 2)) := by
          ring
      _ ≤ 1 * (4 * (1 + |t|) ^ ((3 : ℝ) / 2)) := by gcongr
      _ ≤ 8 * (Real.Gamma (1 / 4) + Real.Gamma 2 + 1) * (1 + |t|) ^ ((3 : ℝ) / 2) := by
          have : 0 ≤ (1 + |t|) ^ ((3 : ℝ) / 2) := by positivity
          nlinarith

/-- Upper bound `‖chi (σ + T * I)‖ ≤ M * T ^ (1 / 2 - σ)` for `σ ∈ [-1, 0]` and `T ≥ 2`. -/
lemma norm_chi_strip :
    ∃ M : ℝ, 0 < M ∧ ∀ σ : ℝ, -1 ≤ σ → σ ≤ 0 → ∀ T : ℝ, 2 ≤ T →
      ‖chi ((σ : ℂ) + (T : ℂ) * I)‖ ≤ M * T ^ ((1 : ℝ) / 2 - σ) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hdiff : DiffContOnCl ℂ chi (Complex.re ⁻¹' Ioo (-1 : ℝ) 0) := by
    have hopen : DifferentiableOn ℂ chi {s : ℂ | s.re < 1} := by
      intro s hs
      have h1s : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := by
        intro m h
        have hre := congrArg Complex.re h
        simp only [sub_re, one_re, neg_re, natCast_re] at hre
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith [show s.re < 1 from hs]
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => ((2 * π : ℝ) : ℂ) ^ (z - 1)) s :=
        ((hasDerivAt_id s).sub_const 1).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr h2π.ne')) |>.differentiableAt
      have hd2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (1 - z)) s :=
        (Complex.differentiableAt_Gamma (1 - s) h1s).comp s (by fun_prop)
      have hd3 : DifferentiableAt ℂ (fun z : ℂ => Complex.cos ((π : ℂ) * (1 - z) / 2)) s := by
        fun_prop
      exact (((differentiableAt_const _).mul hd1).mul hd2).mul hd3 |>.differentiableWithinAt
    have hsub : closure (Complex.re ⁻¹' Ioo (-1 : ℝ) 0) ⊆ {s : ℂ | s.re < 1} := by
      intro z hz
      have hcl : closure (Complex.re ⁻¹' Ioo (-1 : ℝ) 0) ⊆ Complex.re ⁻¹' Icc (-1 : ℝ) 0 := by
        refine closure_minimal (preimage_mono Ioo_subset_Icc_self) ?_
        exact isClosed_Icc.preimage Complex.continuous_re
      have hmem := hcl hz
      change z.re < 1
      linarith [hmem.2]
    exact ⟨hopen.mono (subset_closure.trans hsub), (hopen.mono hsub).continuousOn⟩
  let MΓ : ℝ := Real.Gamma (1 / 4) + Real.Gamma 2
  have hMΓ : 0 ≤ MΓ := by
    dsimp [MΓ]
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
    have := Real.Gamma_pos_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hin : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 0 →
      ‖chi z‖ ≤ (2 * MΓ) * (1 + |z.im|) ^ 2 * Real.exp ((π / 2) * |z.im|) := by
    intro z hz1 hz2
    unfold chi
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_cpow_eq_rpow_re_of_pos h2π]
    have hpow : (2 * π) ^ (z - 1).re ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) ?_
      simp; linarith
    have hΓ : ‖Complex.Gamma (1 - z)‖ ≤ MΓ :=
      norm_Gamma_strip (by simp; linarith) (by simp; linarith)
    have hcos : ‖Complex.cos ((π : ℂ) * (1 - z) / 2)‖ ≤ Real.exp ((π / 2) * |z.im|) := by
      have him : ((π : ℂ) * (1 - z) / 2).im = -(π / 2 * z.im) := by simp; ring
      have habs : |-(π / 2 * z.im)| = π / 2 * |z.im| := by
        rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < π / 2)]
      simpa [him, habs] using norm_cos_le_exp_im ((π : ℂ) * (1 - z) / 2)
    have h1 : (1 : ℝ) ≤ (1 + |z.im|) ^ 2 := by nlinarith [abs_nonneg z.im]
    calc 2 * (2 * π) ^ (z - 1).re * ‖Complex.Gamma (1 - z)‖ * ‖Complex.cos ((π : ℂ) * (1 - z) / 2)‖
        ≤ 2 * 1 * MΓ * Real.exp ((π / 2) * |z.im|) := by gcongr
      _ = 2 * MΓ * 1 * Real.exp ((π / 2) * |z.im|) := by ring
      _ ≤ (2 * MΓ) * (1 + |z.im|) ^ 2 * Real.exp ((π / 2) * |z.im|) := by gcongr
  obtain ⟨M, hMpos, hM⟩ := phragmen_lindelof_power_strip
    (a := -1) (b := 0) (α := 3 / 2) (β := 1 / 2)
    (M_a := 8 * (MΓ + 1)) (M_b := 2) (C_in := 2 * MΓ) (A_in := π / 2)
    (by norm_num) (by positivity) (by norm_num) (by positivity) (by positivity)
    (by norm_num) (by norm_num) hdiff hin
    (fun t => by
      have := norm_chi_re_neg_one t
      dsimp only [MΓ]
      simpa [Complex.ofReal_neg, Complex.ofReal_one] using this)
    (fun t => by simpa using norm_chi_re_zero t)
  refine ⟨M, hMpos, fun σ hσ1 hσ2 T hT => ?_⟩
  have h := hM σ hσ1 hσ2 T hT
  have hexp : (3 : ℝ) / 2 * (0 - σ) / (0 - -1) + (1 : ℝ) / 2 * (σ - -1) / (0 - -1) = 1 / 2 - σ := by
    ring
  rwa [hexp] at h

/-- Phragmén-Lindelöf convexity bound for `riemannZeta`:
for `0 < ε ≤ 1 / 8`, `σ ∈ [-ε, 1 + ε]`, `|T| ≥ 2`,
`‖ζ(σ + i T)‖ ≤ C * |T| ^ ((1 + ε - σ) / 2)`. -/
lemma norm_zeta_convexity {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, -ε ≤ σ → σ ≤ 1 + ε → ∀ T : ℝ, 2 ≤ |T| →
      ‖riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ C * |T| ^ ((1 + ε - σ) / 2) := by
  obtain ⟨Cexp, hCexp_pos, hCexp⟩ := norm_riemannZeta₁_strip_exp
  obtain ⟨Mχ, hMχ_pos, hMχ⟩ := norm_chi_strip
  let Z1 : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ (1 + ε)
  have hZ1_nn : 0 ≤ Z1 := tsum_nonneg fun _ => by positivity
  -- Compact bound for `ζ(-ε + i t)` when `|t| ≤ 2`
  have hcont_left : Continuous (fun t : ℝ => riemannZeta (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
  obtain ⟨Mloc, hMloc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2 : ℝ) 2) hcont_left.continuousOn
  let Mloc' : ℝ := max Mloc 0
  -- Bound `f(s) = riemannZeta₁ s / (s + 2)` on `[-ε, 1 + ε]`
  let f : ℂ → ℂ := fun s => riemannZeta₁ s / (s + 2)
  have hdiff : DiffContOnCl ℂ f (Complex.re ⁻¹' Ioo (-ε) (1 + ε)) := by
    have hopen : DifferentiableOn ℂ f {s : ℂ | -1 < s.re} := by
      intro s hs
      have hne : s + 2 ≠ 0 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith [show -1 < s.re from hs]
      exact (differentiable_riemannZeta₁ s).div (by fun_prop) hne |>.differentiableWithinAt
    have hsub : closure (Complex.re ⁻¹' Ioo (-ε) (1 + ε)) ⊆ {s : ℂ | -1 < s.re} := by
      intro z hz
      have hcl : closure (Complex.re ⁻¹' Ioo (-ε) (1 + ε)) ⊆ Complex.re ⁻¹' Icc (-ε) (1 + ε) :=
        closure_minimal (preimage_mono Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      have hmem := hcl hz
      change -1 < z.re
      linarith [hmem.1]
    exact ⟨hopen.mono (subset_closure.trans hsub), (hopen.mono hsub).continuousOn⟩
  have hin : ∀ z : ℂ, -ε ≤ z.re → z.re ≤ 1 + ε →
      ‖f z‖ ≤ Cexp * (1 + |z.im|) ^ 2 * Real.exp ((π / 2) * |z.im|) := by
    intro z hz1 hz2
    dsimp only [f]
    rw [norm_div]
    have hden : 1 ≤ ‖z + 2‖ := by
      have := Complex.abs_re_le_norm (z + 2)
      have hre : (z + 2).re = z.re + 2 := by simp
      rw [hre, abs_of_pos (by linarith)] at this
      linarith
    have hnum := hCexp z (by linarith) (by linarith)
    calc ‖riemannZeta₁ z‖ / ‖z + 2‖ ≤ ‖riemannZeta₁ z‖ / 1 := by gcongr
      _ = ‖riemannZeta₁ z‖ := div_one _
      _ ≤ Cexp * (1 + |z.im|) ^ 2 * Real.exp (π * |z.im| / 2) := hnum
      _ = Cexp * (1 + |z.im|) ^ 2 * Real.exp ((π / 2) * |z.im|) := by ring_nf
  -- Helper: `‖(s - 1) / (s + 2)‖ ≤ 1` when `s.re = -ε` or `s.re = 1 + ε`
  have hfrac_le1 : ∀ s : ℂ, -1 / 2 ≤ s.re → ‖(s - 1) / (s + 2)‖ ≤ 1 := by
    intro s hs
    have hne : s + 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, add_re, add_im,
      add_zero, re_ofNat, im_ofNat]
    nlinarith
  -- Right edge `Re s = 1 + ε`
  have hed_b : ∀ t : ℝ, ‖f (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Z1 * (1 + |t|) ^ (0 : ℝ) := by
    intro t
    simp only [Real.rpow_zero, mul_one]
    set s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * I
    have hs1 : s ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hf_eq : f s = ((s - 1) / (s + 2)) * riemannZeta s := by
      dsimp only [f]
      have h := riemannZeta_eq_inv_sub_mul hs1
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [h1]; ring
    rw [hf_eq, norm_mul]
    have hfr := hfrac_le1 s (by simp [s]; linarith)
    have hζ := norm_zeta_le_tsum (σ := 1 + ε) (by linarith) t
    calc ‖(s - 1) / (s + 2)‖ * ‖riemannZeta s‖ ≤ 1 * Z1 := by gcongr
      _ = Z1 := one_mul _
  -- Left edge `Re s = -ε`
  let Ma : ℝ := max Mloc' (Mχ * Z1)
  have hed_a : ∀ t : ℝ, ‖f (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by
    intro t
    set s : ℂ := ((-ε : ℝ) : ℂ) + (t : ℂ) * I
    have hs1 : s ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hf_eq : f s = ((s - 1) / (s + 2)) * riemannZeta s := by
      dsimp only [f]
      have h := riemannZeta_eq_inv_sub_mul hs1
      have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
        rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      rw [h1]; ring
    rw [hf_eq, norm_mul]
    have hfr := hfrac_le1 s (by simp [s]; linarith)
    have hζ_le : ‖riemannZeta s‖ ≤ Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by
      by_cases ht2 : |t| ≤ 2
      · have hmem : t ∈ Icc (-2 : ℝ) 2 := abs_le.mp ht2
        have hloc := hMloc t hmem
        have hpow : (1 : ℝ) ≤ (1 + |t|) ^ ((1 : ℝ) / 2 + ε) :=
          Real.one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
        have hMa_ge : Mloc ≤ Ma := (le_max_left Mloc 0).trans (le_max_left Mloc' (Mχ * Z1))
        have hMa_nn : 0 ≤ Ma := by dsimp [Ma, Mloc']; positivity
        calc ‖riemannZeta s‖ ≤ Mloc := hloc
          _ ≤ Ma := hMa_ge
          _ = Ma * 1 := (mul_one _).symm
          _ ≤ Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by gcongr
      · push Not at ht2
        -- Use conjugate symmetry to reduce to `t ≥ 2`
        have hsym : ‖riemannZeta s‖ = ‖riemannZeta (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I)‖ := by
          rcases le_total 0 t with ht0 | ht0
          · rw [abs_of_nonneg ht0]
          · rw [abs_of_nonpos ht0]
            have hconj : ((-ε : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = conj s := by
              apply Complex.ext <;> simp [s]
            rw [hconj, riemannZeta_conj, norm_conj]
        rw [hsym]
        have him_ne : (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I).im ≠ 0 := by
          intro h; simp only [add_im, ofReal_im, ofReal_re, mul_im, I_im, mul_one, I_re, mul_zero,
            add_zero, zero_add] at h; linarith
        rw [zeta_eq_chi_mul him_ne, norm_mul]
        have hχ := hMχ (-ε) (by linarith) (by linarith) |t| ht2.le
        have h1s : 1 - (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I) =
            ((1 + ε : ℝ) : ℂ) + ((-|t| : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        have hζr : ‖riemannZeta (1 - (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I))‖ ≤ Z1 := by
          rw [h1s]; exact norm_zeta_le_tsum (by linarith) (-|t|)
        have hpow : |t| ^ ((1 : ℝ) / 2 - (-ε)) ≤ (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by
          rw [sub_neg_eq_add]
          exact Real.rpow_le_rpow (abs_nonneg t) (by linarith) (by positivity)
        have hMa_ge : Mχ * Z1 ≤ Ma := le_max_right Mloc' (Mχ * Z1)
        calc ‖chi (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I)‖ *
              ‖riemannZeta (1 - (((-ε : ℝ) : ℂ) + ((|t| : ℝ) : ℂ) * I))‖
            ≤ (Mχ * |t| ^ ((1 : ℝ) / 2 - (-ε))) * Z1 := by gcongr
          _ = (Mχ * Z1) * |t| ^ ((1 : ℝ) / 2 - (-ε)) := by ring
          _ ≤ Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := by gcongr
    calc ‖(s - 1) / (s + 2)‖ * ‖riemannZeta s‖
        ≤ 1 * (Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε)) := by gcongr
      _ = Ma * (1 + |t|) ^ ((1 : ℝ) / 2 + ε) := one_mul _
  obtain ⟨K, hKpos, hK⟩ := phragmen_lindelof_power_strip
    (a := -ε) (b := 1 + ε) (α := 1 / 2 + ε) (β := 0)
    (M_a := Ma) (M_b := Z1) (C_in := Cexp) (A_in := π / 2)
    (by linarith) (by dsimp [Ma, Mloc']; positivity) hZ1_nn hCexp_pos.le (by positivity)
    (by positivity) le_rfl hdiff hin hed_a hed_b
  refine ⟨3 * K, by positivity, fun σ hσ1 hσ2 T hT => ?_⟩
  -- Reduce to `|T| ≥ 2` using `riemannZeta_conj`
  have hsym : ‖riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ =
      ‖riemannZeta ((σ : ℂ) + ((|T| : ℝ) : ℂ) * I)‖ := by
    rcases le_total 0 T with hT0 | hT0
    · rw [abs_of_nonneg hT0]
    · rw [abs_of_nonpos hT0]
      have hconj : (σ : ℂ) + ((-T : ℝ) : ℂ) * I = conj ((σ : ℂ) + (T : ℂ) * I) := by
        apply Complex.ext <;> simp
      rw [hconj, riemannZeta_conj, norm_conj]
  rw [hsym]
  have hPL := hK σ hσ1 hσ2 |T| hT
  have hexp : ((1 : ℝ) / 2 + ε) * ((1 + ε) - σ) / ((1 + ε) - (-ε)) +
      0 * (σ - (-ε)) / ((1 + ε) - (-ε)) = (1 + ε - σ) / 2 := by
    have hden : (1 + ε) - (-ε) ≠ 0 := by linarith
    field_simp [hden]
    ring
  rw [hexp] at hPL
  set s : ℂ := (σ : ℂ) + ((|T| : ℝ) : ℂ) * I
  have hs1 : s ≠ 1 := fun h => by
    have := congrArg Complex.im h
    simp only [s, add_im, ofReal_im, ofReal_re, mul_im, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, one_im] at this
    linarith
  have hf_eq : f s = ((s - 1) / (s + 2)) * riemannZeta s := by
    dsimp only [f]
    have h := riemannZeta_eq_inv_sub_mul hs1
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have h1 : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    rw [h1]; ring
  rw [hf_eq, norm_mul] at hPL
  -- Show `1 / 3 ≤ ‖(s - 1) / (s + 2)‖` since `|T| ≥ 2` and `σ + 2 ≤ 4`
  have hlow : (1 : ℝ) / 3 ≤ ‖(s - 1) / (s + 2)‖ := by
    have hne : s + 2 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [s] at this; linarith
    rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr hne)]
    have hsq : ((1 : ℝ) / 3 * ‖s + 2‖) ^ 2 ≤ ‖s - 1‖ ^ 2 := by
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_zero, add_zero, add_im, mul_im, zero_add, sub_re, one_re, sub_im, one_im,
        re_ofNat, im_ofNat]
      have hσ_lo : -1 ≤ σ := by linarith
      have hσ_hi : σ ≤ 2 := by linarith
      nlinarith [sq_nonneg (σ - 1)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have h1 : (1 : ℝ) / 3 * ‖riemannZeta s‖ ≤ K * |T| ^ ((1 + ε - σ) / 2) :=
    (mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hPL
  linarith

/- ========================================================================== -/
/- Section 5: Cauchy rectangle shift, symmetry, and edge bounds               -/
/- ========================================================================== -/

/-- The Perron integrand `ζ(s)^2 * x^s / s`. -/
def integrand (x : ℝ) (s : ℂ) : ℂ :=
  riemannZeta s ^ 2 * (x : ℂ) ^ s / s

/-- Truncation height `T(x) = 2 * π * √((⌊√x⌋₊ + 1 / 2) * x)`. -/
def Tfun (x : ℝ) : ℝ :=
  2 * π * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)

/-- Elementary size bounds for `Tfun x` when `x ≥ 10000`. -/
lemma Tfun_bounds {x : ℝ} (hx : 10000 ≤ x) :
    4 * x ^ ((3 : ℝ) / 4) ≤ Tfun x ∧ Tfun x ≤ 10 * x ^ ((3 : ℝ) / 4) ∧
      2 ≤ Tfun x ∧ 1 ≤ x / Tfun x := by
  have hx0 : 0 < x := by linarith
  have hsq : 100 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]; norm_num; linarith
  have hsq_pos : 0 < Real.sqrt x := by linarith
  have hfl_lo : Real.sqrt x - 1 < (⌊Real.sqrt x⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt x); linarith
  have hfl_hi : (⌊Real.sqrt x⌋₊ : ℝ) ≤ Real.sqrt x := Nat.floor_le hsq_pos.le
  have hhalf_lo : (1 / 2 : ℝ) * Real.sqrt x ≤ (⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2 := by linarith
  have hhalf_hi : (⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2 ≤ (3 / 2 : ℝ) * Real.sqrt x := by linarith
  have hsqx : Real.sqrt (Real.sqrt x * x) = x ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_add_one hx0.ne',
        ← Real.rpow_mul hx0.le]
    congr 1; norm_num
  have hlo : 4 * x ^ ((3 : ℝ) / 4) ≤ Tfun x := by
    unfold Tfun
    have hmul : (1 / 2 : ℝ) * (Real.sqrt x * x) ≤ (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) := by
      nlinarith
    have hrt : Real.sqrt (1 / 2) * x ^ ((3 : ℝ) / 4) ≤
        Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) := by
      rw [← hsqx, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hmul
    have hconst : 4 ≤ 2 * π * Real.sqrt (1 / 2) := by
      have hsq1 : (4 : ℝ) ^ 2 ≤ (2 * π * Real.sqrt (1 / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        have := Real.pi_gt_three
        nlinarith
      exact le_of_sq_le_sq hsq1 (by positivity)
    calc 4 * x ^ ((3 : ℝ) / 4)
        ≤ (2 * π * Real.sqrt (1 / 2)) * x ^ ((3 : ℝ) / 4) := by gcongr
      _ = 2 * π * (Real.sqrt (1 / 2) * x ^ ((3 : ℝ) / 4)) := by ring
      _ ≤ 2 * π * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) := by gcongr
  have hhi : Tfun x ≤ 10 * x ^ ((3 : ℝ) / 4) := by
    unfold Tfun
    have hmul : (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) ≤ (3 / 2 : ℝ) * (Real.sqrt x * x) := by
      nlinarith
    have hrt : Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) ≤
        Real.sqrt (3 / 2) * x ^ ((3 : ℝ) / 4) := by
      rw [← hsqx, ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hmul
    have hconst : 2 * π * Real.sqrt (3 / 2) ≤ 10 := by
      have hsq1 : (2 * π * Real.sqrt (3 / 2)) ^ 2 ≤ (10 : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        have := Real.pi_lt_four
        have := Real.pi_pos
        nlinarith
      exact le_of_sq_le_sq hsq1 (by norm_num)
    calc 2 * π * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)
        ≤ 2 * π * (Real.sqrt (3 / 2) * x ^ ((3 : ℝ) / 4)) := by gcongr
      _ = (2 * π * Real.sqrt (3 / 2)) * x ^ ((3 : ℝ) / 4) := by ring
      _ ≤ 10 * x ^ ((3 : ℝ) / 4) := by gcongr
  have h2 : 2 ≤ Tfun x := by
    have : (1 : ℝ) ≤ x ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hdiv : 1 ≤ x / Tfun x := by
    rw [one_le_div (by linarith)]
    have h10 : 10 * x ^ ((3 : ℝ) / 4) ≤ x := by
      have hq : 10 ≤ x ^ ((1 : ℝ) / 4) := by
        have h4 : (10 : ℝ) ^ (4 : ℕ) ≤ x := by norm_num; linarith
        have hpow := Real.rpow_le_rpow (by norm_num) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hpow
        norm_num at hpow
        exact hpow
      have hmul : 10 * x ^ ((3 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 4) := by gcongr
      rw [← Real.rpow_add hx0] at hmul
      norm_num at hmul
      exact hmul
    linarith
  exact ⟨hlo, hhi, h2, hdiv⟩

/-- Cauchy rectangle shift identity from `Re s = 1 + ε` to `Re s = -ε`, extracting the double-pole
residue at `s = 1` and the simple-pole residue `1 / 4` at `s = 0`. -/
lemma cauchy_shift_identity {ε x T : ℝ} (hε : 0 < ε) (hx : 0 < x) (hT : 0 < T) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T, integrand x (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)) -
      ((x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x : ℝ) : ℂ) -
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T, integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) =
    ((1 / 4 : ℝ) : ℂ) -
    (1 / (2 * (π : ℂ) * I)) *
      (∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (-T : ℝ) * I)) +
    (1 / (2 * (π : ℂ) * I)) *
      (∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (T : ℝ) * I)) := by
  let R1 : ℂ := ((x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x : ℝ) : ℂ)
  let P1 : ℂ → ℂ := fun s => (x : ℂ) * ((s - 1) ^ 2)⁻¹ + R1 * (s - 1)⁻¹
  let P0 : ℂ → ℂ := fun s => ((1 / 4 : ℝ) : ℂ) * (s - (0 : ℂ))⁻¹
  -- Holomorphic numerator at `s = 1`: `h s = riemannZeta₁ s ^ 2 * x ^ s / s`
  let h : ℂ → ℂ := fun s => riemannZeta₁ s ^ 2 * (x : ℂ) ^ s / s
  have hdiff_h : DifferentiableOn ℂ h ({0}ᶜ) := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta₁ z ^ 2) s :=
      (differentiable_riemannZeta₁ s).pow 2
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
      ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableAt
    exact ((h1.mul h2).div differentiableAt_id hs).differentiableWithinAt
  have hh1 : h 1 = (x : ℂ) := by
    simp [h]
  have hhderiv1 : HasDerivAt h R1 1 := by
    have hd1 : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) 1 := by
      have := (differentiable_riemannZeta₁ 1).hasDerivAt
      rwa [deriv_riemannZeta₁_one] at this
    have hd1sq : HasDerivAt (fun z : ℂ => riemannZeta₁ z ^ 2)
        (2 * (Real.eulerMascheroniConstant : ℂ)) 1 := by
      have := hd1.pow 2
      refine this.congr_deriv ?_
      simp [riemannZeta₁_one]
    have hd2 : HasDerivAt (fun z : ℂ => (x : ℂ) ^ z) ((x : ℂ) * Complex.log (x : ℂ)) 1 := by
      have := (hasDerivAt_id (1 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      refine this.congr_deriv ?_
      simp
    have hdmul := hd1sq.mul hd2
    have hddiv := hdmul.div (hasDerivAt_id (1 : ℂ)) one_ne_zero
    refine hddiv.congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, riemannZeta₁_one, one_pow, Complex.cpow_one, one_mul,
      mul_one, div_one, ← Complex.ofReal_log hx.le]
    dsimp only [R1]
    push_cast
    ring
  -- Twice-desloped function `F1` differentiable on `{0}ᶜ`
  let F1 : ℂ → ℂ := dslope (dslope h 1) 1
  have h1mem : ({0}ᶜ : Set ℂ) ∈ 𝓝 (1 : ℂ) := isOpen_compl_singleton.mem_nhds one_ne_zero
  have hdiff_d1 : DifferentiableOn ℂ (dslope h 1) ({0}ᶜ) :=
    (Complex.differentiableOn_dslope h1mem).mpr hdiff_h
  have hdiff_F1 : DifferentiableOn ℂ F1 ({0}ᶜ) :=
    (Complex.differentiableOn_dslope h1mem).mpr hdiff_d1
  have hF1_eq : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → F1 s = integrand x s - P1 s := by
    intro s hs0 hs1
    have hne1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hds1 : dslope h 1 1 = R1 := by
      rw [dslope_same, hhderiv1.deriv]
    have hds_s : dslope h 1 s = (h s - (x : ℂ)) / (s - 1) := by
      rw [dslope_of_ne _ hs1, slope_def_field, hh1]
    have hF1s : F1 s = (dslope h 1 s - R1) / (s - 1) := by
      dsimp only [F1]
      rw [dslope_of_ne _ hs1, slope_def_field, hds1]
    have hint_eq : integrand x s = h s / (s - 1) ^ 2 := by
      unfold integrand
      dsimp only [h]
      rw [riemannZeta_eq_inv_sub_mul hs1]
      field_simp [hs0, hne1]
    rw [hF1s, hds_s, hint_eq]
    dsimp only [P1]
    field_simp [hne1]
    ring
  -- Desloped function `F0` at `s = 0`, differentiable on `{1}ᶜ`
  let g0 : ℂ → ℂ := fun s => riemannZeta s ^ 2 * (x : ℂ) ^ s
  have hdiff_g0 : DifferentiableOn ℂ g0 ({1}ᶜ) := by
    intro s hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta z ^ 2) s :=
      (differentiableAt_riemannZeta hs).pow 2
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ z) s :=
      ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableAt
    exact (h1.mul h2).differentiableWithinAt
  let F0 : ℂ → ℂ := dslope g0 0
  have h0mem : ({1}ᶜ : Set ℂ) ∈ 𝓝 (0 : ℂ) := isOpen_compl_singleton.mem_nhds zero_ne_one
  have hdiff_F0 : DifferentiableOn ℂ F0 ({1}ᶜ) :=
    (Complex.differentiableOn_dslope h0mem).mpr hdiff_g0
  have hF0_eq : ∀ s : ℂ, s ≠ 0 → F0 s = integrand x s - P0 s := by
    intro s hs0
    dsimp only [F0, P0]
    rw [dslope_of_ne _ hs0, slope_def_field]
    have hg0 : g0 0 = ((1 / 4 : ℝ) : ℂ) := by
      dsimp only [g0]
      rw [riemannZeta_zero, Complex.cpow_zero, mul_one]
      norm_num
    rw [hg0]
    unfold integrand
    dsimp only [g0]
    simp only [sub_zero, div_eq_mul_inv]
    ring
  -- Glue into an entire function `F`
  let F : ℂ → ℂ := fun s => if s = 0 then F0 0 - P1 0 else F1 s - P0 s
  have hdiff_P0 : DifferentiableOn ℂ P0 ({0}ᶜ) := by
    intro s hs
    have hne : s - (0 : ℂ) ≠ 0 := by simpa using hs
    have hinv : DifferentiableAt ℂ (fun z : ℂ => (z - (0 : ℂ))⁻¹) s :=
      ((differentiableAt_id).sub (differentiableAt_const _)).inv hne
    exact ((differentiableAt_const _).mul hinv).differentiableWithinAt
  have hdiff_P1 : DifferentiableOn ℂ P1 ({1}ᶜ) := by
    intro s hs
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) * ((z - 1) ^ 2)⁻¹) s :=
      (differentiableAt_const _).mul
        ((((differentiableAt_id).sub (differentiableAt_const _)).pow 2).inv (pow_ne_zero 2 hne))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => R1 * (z - 1)⁻¹) s :=
      (differentiableAt_const _).mul (((differentiableAt_id).sub (differentiableAt_const _)).inv hne)
    exact (h1.add h2).differentiableWithinAt
  have hdiff_F : Differentiable ℂ F := by
    intro s
    by_cases hs0 : s = 0
    · subst hs0
      have hagree : F =ᶠ[𝓝 (0 : ℂ)] fun z => F0 z - P1 z := by
        filter_upwards [h0mem] with z hz
        dsimp only [F]
        by_cases hz0 : z = 0
        · rw [if_pos hz0, hz0]
        · rw [if_neg hz0, hF1_eq z hz0 hz, hF0_eq z hz0]
          ring
      exact ((hdiff_F0.sub hdiff_P1).differentiableAt h0mem).congr_of_eventuallyEq hagree
    · have hsmem : ({0}ᶜ : Set ℂ) ∈ 𝓝 s := isOpen_compl_singleton.mem_nhds hs0
      have hagree : F =ᶠ[𝓝 s] fun z => F1 z - P0 z := by
        filter_upwards [hsmem] with z hz
        dsimp only [F]
        rw [if_neg (Set.mem_compl_singleton_iff.mp hz)]
      exact ((hdiff_F1.sub hdiff_P0).differentiableAt hsmem).congr_of_eventuallyEq hagree
  have hrectF : rectIntegral F (-ε) (1 + ε) T = 0 :=
    rectIntegral_eq_zero_of_differentiableOn hdiff_F.differentiableOn
  -- Evaluate `rectIntegral P1` and `rectIntegral P0`
  have hrectP1 : rectIntegral P1 (-ε) (1 + ε) T = R1 * (2 * (π : ℂ) * I) := by
    have hne_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) - 1 ≠ 0 := fun σ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) - 1 ≠ 0 := fun σ h => by
      have := congrArg Complex.im h; simp at this; linarith
    have hne_r : ∀ t : ℝ, (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) - 1 ≠ 0 := fun t h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hne_l : ∀ t : ℝ, (((-ε : ℝ) : ℂ) + (t : ℂ) * I) - 1 ≠ 0 := fun t h => by
      have := congrArg Complex.re h; simp at this; linarith
    dsimp only [P1]
    rw [rectIntegral_add
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun σ => pow_ne_zero 2 (hne_bot σ)))).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_bot)).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun σ => pow_ne_zero 2 (hne_top σ)))).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_top)).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun t => pow_ne_zero 2 (hne_r t)))).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_r)).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun t => pow_ne_zero 2 (hne_l t)))).intervalIntegrable _ _)
      ((continuous_const.mul (Continuous.inv₀ (by fun_prop) hne_l)).intervalIntegrable _ _)]
    rw [rectIntegral_const_mul, rectIntegral_const_mul]
    have hr1 := rectIntegral_inv_sub_sq (a := -ε) (b := 1 + ε) (p := 1) (T := T)
      (by linarith) (by linarith) hT
    have hr2 := rectIntegral_inv_sub (a := -ε) (b := 1 + ε) (p := 1) (T := T)
      (by linarith) (by linarith) hT
    simp only [Complex.ofReal_one] at hr1 hr2
    rw [hr1, hr2]
    simp
  have hrectP0 : rectIntegral P0 (-ε) (1 + ε) T = ((1 / 4 : ℝ) : ℂ) * (2 * (π : ℂ) * I) := by
    dsimp only [P0]
    rw [rectIntegral_const_mul]
    have hr0 := rectIntegral_inv_sub (a := -ε) (b := 1 + ε) (p := 0) (T := T)
      (by linarith) (by linarith) hT
    simp only [Complex.ofReal_zero] at hr0
    rw [hr0]
  -- Relate `rectIntegral F` to `rectIntegral (integrand x) - rectIntegral P1 - rectIntegral P0`
  have hF_bdry : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → F s = integrand x s - (P1 s + P0 s) := by
    intro s hs0 hs1
    dsimp only [F]
    rw [if_neg hs0, hF1_eq s hs0 hs1]
    ring
  have hcont_int : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ContinuousAt (integrand x) s := by
    intro s hs0 hs1
    have h1 : ContinuousAt (fun z : ℂ => riemannZeta z ^ 2) s :=
      (differentiableAt_riemannZeta hs1).continuousAt.pow 2
    have h2 : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z) s :=
      ((hasDerivAt_id s).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuousAt
    exact (h1.mul h2).div continuousAt_id hs0
  have hcont_P : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → ContinuousAt (fun z => P1 z + P0 z) s := by
    intro s hs0 hs1
    exact (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds hs1)).continuousAt.add
      (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds hs0)).continuousAt
  have hne0_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 0 := fun σ h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne1_bot : ∀ σ : ℝ, ((σ : ℂ) + (-T : ℝ) * I) ≠ 1 := fun σ h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne0_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 0 := fun σ h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne1_top : ∀ σ : ℝ, ((σ : ℂ) + (T : ℝ) * I) ≠ 1 := fun σ h => by
    have := congrArg Complex.im h; simp at this; linarith
  have hne0_r : ∀ t : ℝ, (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne1_r : ∀ t : ℝ, (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne0_l : ∀ t : ℝ, (((-ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 0 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hne1_l : ∀ t : ℝ, (((-ε : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := fun t h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hrect_split : rectIntegral F (-ε) (1 + ε) T =
      rectIntegral (integrand x) (-ε) (1 + ε) T -
        (rectIntegral P1 (-ε) (1 + ε) T + rectIntegral P0 (-ε) (1 + ε) T) := by
    have hcongr : rectIntegral F (-ε) (1 + ε) T =
        rectIntegral (fun s => integrand x s - (P1 s + P0 s)) (-ε) (1 + ε) T := by
      unfold rectIntegral
      congr 1; congr 1; congr 1
      · exact intervalIntegral.integral_congr fun σ _ => hF_bdry _ (hne0_bot σ) (hne1_bot σ)
      · exact intervalIntegral.integral_congr fun σ _ => hF_bdry _ (hne0_top σ) (hne1_top σ)
      · congr 1; exact intervalIntegral.integral_congr fun t _ => hF_bdry _ (hne0_r t) (hne1_r t)
      · congr 1; exact intervalIntegral.integral_congr fun t _ => hF_bdry _ (hne0_l t) (hne1_l t)
    rw [hcongr]
    have hsub := rectIntegral_sub (f := integrand x) (g := fun s => P1 s + P0 s) (a := -ε) (b := 1 + ε) (T := T)
      ((continuous_iff_continuousAt.mpr fun σ => (hcont_int _ (hne0_bot σ) (hne1_bot σ)).comp
        (f := fun u : ℝ => (u : ℂ) + (-T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ => (hcont_P _ (hne0_bot σ) (hne1_bot σ)).comp
        (f := fun u : ℝ => (u : ℂ) + (-T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ => (hcont_int _ (hne0_top σ) (hne1_top σ)).comp
        (f := fun u : ℝ => (u : ℂ) + (T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ => (hcont_P _ (hne0_top σ) (hne1_top σ)).comp
        (f := fun u : ℝ => (u : ℂ) + (T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t => (hcont_int _ (hne0_r t) (hne1_r t)).comp
        (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t => (hcont_P _ (hne0_r t) (hne1_r t)).comp
        (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t => (hcont_int _ (hne0_l t) (hne1_l t)).comp
        (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t => (hcont_P _ (hne0_l t) (hne1_l t)).comp
        (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
    have hadd := rectIntegral_add (f := P1) (g := P0) (a := -ε) (b := 1 + ε) (T := T)
      ((continuous_iff_continuousAt.mpr fun σ =>
        (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds (hne1_bot σ))).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (-T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ =>
        (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds (hne0_bot σ))).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (-T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ =>
        (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds (hne1_top σ))).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun σ =>
        (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds (hne0_top σ))).continuousAt.comp
          (f := fun u : ℝ => (u : ℂ) + (T : ℝ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds (hne1_r t))).continuousAt.comp
          (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds (hne0_r t))).continuousAt.comp
          (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hdiff_P1.differentiableAt (isOpen_compl_singleton.mem_nhds (hne1_l t))).continuousAt.comp
          (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
      ((continuous_iff_continuousAt.mpr fun t =>
        (hdiff_P0.differentiableAt (isOpen_compl_singleton.mem_nhds (hne0_l t))).continuousAt.comp
          (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)).intervalIntegrable _ _)
    rw [hsub, hadd]
  have hrectG : rectIntegral (integrand x) (-ε) (1 + ε) T =
      (R1 + ((1 / 4 : ℝ) : ℂ)) * (2 * (π : ℂ) * I) := by
    linear_combination hrectF - hrect_split + hrectP1 + hrectP0
  set Ibot := ∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (-T : ℝ) * I)
  set Itop := ∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (T : ℝ) * I)
  set Ir := ∫ t : ℝ in (-T)..T, integrand x (((1 + ε : ℝ) : ℂ) + (t : ℂ) * I)
  set Il := ∫ t : ℝ in (-T)..T, integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)
  have hrectG' : Ibot - Itop + I * Ir - I * Il = (R1 + ((1 / 4 : ℝ) : ℂ)) * (2 * (π : ℂ) * I) :=
    hrectG
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h2πI : 2 * (π : ℂ) * I ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero
  apply mul_left_cancel₀ h2πI
  change (2 * (π : ℂ) * I) * ((1 / (2 * (π : ℂ))) * Ir - R1 - (1 / (2 * (π : ℂ))) * Il) =
    (2 * (π : ℂ) * I) * (((1 / 4 : ℝ) : ℂ) - (1 / (2 * (π : ℂ) * I)) * Ibot + (1 / (2 * (π : ℂ) * I)) * Itop)
  field_simp [hπ, Complex.I_ne_zero]
  linear_combination hrectG'

/-- Conjugate symmetry on the left vertical segment `Re s = -ε`. -/
lemma left_vertical_eq_two_re {ε x T : ℝ} (hε : 0 < ε) (hx : 0 < x) :
    (1 / (2 * (π : ℂ))) *
      (∫ t : ℝ in (-T)..T, integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) =
    (((1 / π) * ∫ t : ℝ in (0 : ℝ)..T, (integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re : ℝ) : ℂ) := by
  let g : ℝ → ℂ := fun t => integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne0 : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hne1 : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h1 : ContinuousAt (fun z : ℂ => riemannZeta z ^ 2) (((-ε : ℝ) : ℂ) + (t : ℂ) * I) :=
      (differentiableAt_riemannZeta hne1).continuousAt.pow 2
    have h2 : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z) (((-ε : ℝ) : ℂ) + (t : ℂ) * I) :=
      ((hasDerivAt_id _).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).continuousAt
    exact ((h1.mul h2).div continuousAt_id hne0).comp
      (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
  have hconj : ∀ t : ℝ, g (-t) = conj (g t) := by
    intro t
    dsimp only [g, integrand]
    have harg : ((-ε : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I = conj (((-ε : ℝ) : ℂ) + (t : ℂ) * I) := by
      apply Complex.ext <;> simp
    have hcpow : (x : ℂ) ^ (conj (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) =
        conj ((x : ℂ) ^ (((-ε : ℝ) : ℂ) + (t : ℂ) * I)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
          ← Complex.exp_conj, map_mul, ← Complex.ofReal_log hx.le, Complex.conj_ofReal]
    rw [harg, riemannZeta_conj, hcpow, map_div₀, map_mul, map_pow]
  have hsplit : ∫ t : ℝ in (-T)..T, g t = (∫ t : ℝ in (-T)..0, g t) + (∫ t : ℝ in (0 : ℝ)..T, g t) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)).symm
  have hneg : ∫ t : ℝ in (-T)..0, g t = ∫ t : ℝ in (0 : ℝ)..T, conj (g t) := by
    have h1 := intervalIntegral.integral_comp_neg (f := g) (a := (0 : ℝ)) (b := T)
    simp only [neg_zero] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun t _ => hconj t
  have hsum : ∫ t : ℝ in (-T)..T, g t = 2 * ((∫ t : ℝ in (0 : ℝ)..T, (g t).re : ℝ) : ℂ) := by
    have hcont_conj : Continuous (fun t : ℝ => conj (g t)) := Complex.continuous_conj.comp hcont
    rw [hsplit, hneg, ← intervalIntegral.integral_add
        (hcont_conj.intervalIntegrable 0 T) (hcont.intervalIntegrable 0 T)]
    have hadd : ∀ t : ℝ, conj (g t) + g t = 2 * ((g t).re : ℂ) := fun t => by
      rw [add_comm, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
    simp_rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  change (1 / (2 * (π : ℂ))) * (∫ t : ℝ in (-T)..T, g t) =
    (((1 / π) * ∫ t : ℝ in (0 : ℝ)..T, (g t).re : ℝ) : ℂ)
  rw [hsum]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
  field_simp [hπ]

/-- Horizontal edge bound on `Im s = ±T(x)` from Phragmén-Lindelöf convexity. -/
lemma norm_horizontal_le {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 10000 ≤ x → ∀ sgn : ℝ, |sgn| = Tfun x →
      ‖∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤
        C * x ^ ((1 : ℝ) / 4 + ε) := by
  obtain ⟨Cζ, hCζ_pos, hCζ⟩ := norm_zeta_convexity hε hε8
  refine ⟨Cζ ^ 2, by positivity, fun x hx sgn hsgn => ?_⟩
  have hx0 : 0 < x := by linarith
  obtain ⟨hTlo, _, hT2, hxT⟩ := Tfun_bounds hx
  set T : ℝ := Tfun x
  have hT0 : 0 < T := by linarith
  have hle : ∀ σ ∈ Set.uIoc (-ε) (1 + ε),
      ‖integrand x ((σ : ℂ) + (sgn : ℝ) * I)‖ ≤ (Cζ ^ 2 / 4) * x ^ ((1 : ℝ) / 4 + ε) := by
    intro σ hσ
    rw [Set.uIoc_of_le (by linarith)] at hσ
    have hσ1 : -ε ≤ σ := hσ.1.le
    have hσ2 : σ ≤ 1 + ε := hσ.2
    unfold integrand
    rw [norm_div, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
    have hζ := hCζ σ hσ1 hσ2 sgn (by linarith)
    rw [hsgn] at hζ
    have hζ2 : ‖riemannZeta ((σ : ℂ) + (sgn : ℝ) * I)‖ ^ 2 ≤ Cζ ^ 2 * T ^ (1 + ε - σ) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hζ 2
      rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0.le] at hsq
      have hexp : (1 + ε - σ) / 2 * (2 : ℕ) = 1 + ε - σ := by push_cast; ring
      rwa [hexp] at hsq
    have hden : T ≤ ‖(σ : ℂ) + (sgn : ℝ) * I‖ := by
      have := Complex.abs_im_le_norm ((σ : ℂ) + (sgn : ℝ) * I)
      simpa [hsgn] using this
    have hcomb : T ^ (1 + ε - σ) * x ^ σ / T = T ^ ε * (x / T) ^ σ := by
      rw [Real.div_rpow hx0.le hT0.le, mul_div_right_comm, ← Real.rpow_sub_one hT0.ne',
          show 1 + ε - σ - 1 = ε - σ by ring, Real.rpow_sub hT0]
      ring
    have hxT_pow : (x / T) ^ σ ≤ (x / T) ^ (1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hxT hσ2
    have hcancel : T ^ ε * (x / T) ^ (1 + ε) = x ^ (1 + ε) / T := by
      rw [Real.div_rpow hx0.le hT0.le, Real.rpow_add hT0, Real.rpow_one]
      have hTe : T ^ ε ≠ 0 := (Real.rpow_pos_of_pos hT0 ε).ne'
      field_simp [hTe, hT0.ne']
    have hfinal : x ^ (1 + ε) / T ≤ (1 / 4) * x ^ ((1 : ℝ) / 4 + ε) := by
      calc x ^ (1 + ε) / T
          ≤ x ^ (1 + ε) / (4 * x ^ ((3 : ℝ) / 4)) := by gcongr
        _ = (1 / 4) * (x ^ (1 + ε) / x ^ ((3 : ℝ) / 4)) := by ring
        _ = (1 / 4) * x ^ ((1 : ℝ) / 4 + ε) := by
            rw [← Real.rpow_sub hx0]; congr 2; ring
    calc ‖riemannZeta ((σ : ℂ) + (sgn : ℝ) * I)‖ ^ 2 * x ^ σ / ‖(σ : ℂ) + (sgn : ℝ) * I‖
        ≤ (Cζ ^ 2 * T ^ (1 + ε - σ)) * x ^ σ / T := by gcongr
      _ = Cζ ^ 2 * (T ^ (1 + ε - σ) * x ^ σ / T) := by ring
      _ = Cζ ^ 2 * (T ^ ε * (x / T) ^ σ) := by rw [hcomb]
      _ ≤ Cζ ^ 2 * (T ^ ε * (x / T) ^ (1 + ε)) := by gcongr
      _ = Cζ ^ 2 * (x ^ (1 + ε) / T) := by rw [hcancel]
      _ ≤ Cζ ^ 2 * ((1 / 4) * x ^ ((1 : ℝ) / 4 + ε)) := by gcongr
      _ = (Cζ ^ 2 / 4) * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hle
  have hlen : |(1 + ε) - (-ε)| ≤ 2 := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith
  calc ‖∫ σ : ℝ in (-ε)..(1 + ε), integrand x ((σ : ℂ) + (sgn : ℝ) * I)‖
      ≤ (Cζ ^ 2 / 4) * x ^ ((1 : ℝ) / 4 + ε) * |(1 + ε) - (-ε)| := hi
    _ ≤ (Cζ ^ 2 / 4) * x ^ ((1 : ℝ) / 4 + ε) * 2 := by gcongr
    _ ≤ Cζ ^ 2 * x ^ ((1 : ℝ) / 4 + ε) := by
        have : 0 ≤ Cζ ^ 2 * x ^ ((1 : ℝ) / 4 + ε) := by positivity
        linarith

/-- Uniform `O_ε(1)` bound for the `[0, 1]` piece of the left vertical integral. -/
lemma norm_left_unit_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∫ t : ℝ in (0 : ℝ)..1, (integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re| ≤ C := by
  let q : ℝ → ℂ := fun t =>
    riemannZeta (((-ε : ℝ) : ℂ) + (t : ℂ) * I) ^ 2 / (((-ε : ℝ) : ℂ) + (t : ℂ) * I)
  have hcont : Continuous q := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne0 : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hne1 : ((-ε : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h1 : ContinuousAt (fun z : ℂ => riemannZeta z ^ 2 / z) (((-ε : ℝ) : ℂ) + (t : ℂ) * I) :=
      ((differentiableAt_riemannZeta hne1).continuousAt.pow 2).div continuousAt_id hne0
    exact h1.comp (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hcont.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hle : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re‖ ≤ max M 0 + 1 := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h1 : ‖(integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re‖ ≤
        ‖integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
      rw [Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
    have h2 : ‖integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ = ‖q t‖ * x ^ (-ε) := by
      have heq : integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I) =
          q t * (x : ℂ) ^ (((-ε : ℝ) : ℂ) + (t : ℂ) * I) := by
        unfold integrand; dsimp [q]; ring
      rw [heq, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero]
    have hpow : x ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
    have hqt : ‖q t‖ ≤ max M 0 + 1 := by linarith [hM t hmem, le_max_left M 0]
    calc ‖(integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)).re‖
        ≤ ‖integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * I)‖ := h1
      _ = ‖q t‖ * x ^ (-ε) := h2
      _ ≤ (max M 0 + 1) * 1 := by gcongr
      _ = max M 0 + 1 := mul_one _
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hle
  simpa [Real.norm_eq_abs] using hi

end
end DDP_H1

/- ========================================================================== -/
/- Section 6: Final theorem                                                   -/
/- ========================================================================== -/

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H1 := by
  intro ε hε hε8
  obtain ⟨Cper, hCper_pos, hCper⟩ := DDP_H1.perron_divisorSummatory_error hε hε8
  obtain ⟨Chor, hChor_pos, hChor⟩ := DDP_H1.norm_horizontal_le hε hε8
  obtain ⟨Cunit, hCunit_pos, hCunit⟩ := DDP_H1.norm_left_unit_le hε
  let Ctot : ℝ := Cper + 1 + Chor + Cunit
  apply Asymptotics.IsBigO.of_bound Ctot
  filter_upwards [Filter.eventually_ge_atTop (10000 : ℝ)] with x hx
  have hx0 : 0 < x := by linarith
  have hx4 : 4 ≤ x := by linarith
  obtain ⟨hTlo, _, hT2, _⟩ := DDP_H1.Tfun_bounds hx
  set T : ℝ := DDP_H1.Tfun x
  have hT0 : 0 < T := by linarith
  have hpow1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
    Real.one_le_rpow (by linarith) (by positivity)
  -- Continuity of the left vertical real integrand for splitting `∫ 0..T = ∫ 0..1 + ∫ 1..T`
  have hcont_re : Continuous (fun t : ℝ =>
      (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re) := by
    refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun t => ?_)
    have hne0 : ((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hne1 : ((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h1 : ContinuousAt (fun z : ℂ => riemannZeta z ^ 2) (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      (differentiableAt_riemannZeta hne1).continuousAt.pow 2
    have h2 : ContinuousAt (fun z : ℂ => (x : ℂ) ^ z) (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I) :=
      ((hasDerivAt_id _).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx0.ne'))).continuousAt
    exact ((h1.mul h2).div continuousAt_id hne0).comp
      (f := fun u : ℝ => ((-ε : ℝ) : ℂ) + (u : ℂ) * Complex.I) (by fun_prop)
  have hsplit_0T :
      ∫ t : ℝ in (0 : ℝ)..T, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re =
      (∫ t : ℝ in (0 : ℝ)..1, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re) +
      (∫ t : ℝ in (1 : ℝ)..T, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont_re.intervalIntegrable 0 1) (hcont_re.intervalIntegrable 1 T)).symm
  -- Assemble the complex identity
  have hper := hCper x hx4 T hTlo
  have hshift := DDP_H1.cauchy_shift_identity hε hx0 hT0
  have hsym := DDP_H1.left_vertical_eq_two_re hε hx0 (T := T)
  set Ir : ℂ := (1 / (2 * (Real.pi : ℂ))) *
    (∫ t : ℝ in (-T)..T, DDP_H1.integrand x (((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set Il : ℂ := (1 / (2 * (Real.pi : ℂ))) *
    (∫ t : ℝ in (-T)..T, DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I))
  set Ibot : ℂ := (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (∫ σ : ℝ in (-ε)..(1 + ε), DDP_H1.integrand x ((σ : ℂ) + (-T : ℝ) * Complex.I))
  set Itop : ℂ := (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    (∫ σ : ℝ in (-ε)..(1 + ε), DDP_H1.integrand x ((σ : ℂ) + (T : ℝ) * Complex.I))
  set J01 : ℝ := (1 / Real.pi) *
    ∫ t : ℝ in (0 : ℝ)..1, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
  set J1T : ℝ := (1 / Real.pi) *
    ∫ t : ℝ in (1 : ℝ)..T, (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re
  have hIl_eq : Il = ((J01 + J1T : ℝ) : ℂ) := by
    rw [hsym, hsplit_0T]
    dsimp only [J01, J1T]
    push_cast
    ring
  have hmain_eq :
      ((DirichletDivisorProblem.divisorError x - J1T : ℝ) : ℂ) =
      ((DirichletDivisorProblem.divisorSummatory x : ℂ) - Ir) +
      (((1 / 4 : ℝ) : ℂ) - Ibot + Itop) + ((J01 : ℝ) : ℂ) := by
    unfold DirichletDivisorProblem.divisorError
    have hshift' : Ir - ((x * Real.log x + (2 * Real.eulerMascheroniConstant - 1) * x : ℝ) : ℂ) - Il =
        ((1 / 4 : ℝ) : ℂ) - Ibot + Itop := hshift
    rw [hIl_eq] at hshift'
    push_cast at hshift' ⊢
    linear_combination hshift'
  have hnorm_lhs :
      ‖DirichletDivisorProblem.divisorError x - J1T‖ =
      ‖((DirichletDivisorProblem.divisorError x - J1T : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real]
  -- Bound each of the four pieces
  have hb_per : ‖(DirichletDivisorProblem.divisorSummatory x : ℂ) - Ir‖ ≤
      Cper * x ^ ((1 : ℝ) / 4 + ε) := hper
  have hb_bot : ‖Ibot‖ ≤ (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) := by
    dsimp only [Ibot]
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h1 := hChor x hx (-T) (by rw [abs_neg, abs_of_pos hT0])
    have hπ1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hcoef : 1 / (2 * Real.pi) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    calc 1 / (2 * Real.pi) *
          ‖∫ σ : ℝ in (-ε)..(1 + ε), DDP_H1.integrand x ((σ : ℂ) + (-T : ℝ) * Complex.I)‖
        ≤ (1 / 2) * (Chor * x ^ ((1 : ℝ) / 4 + ε)) := by gcongr
      _ = (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hb_top : ‖Itop‖ ≤ (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) := by
    dsimp only [Itop]
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have h1 := hChor x hx T (abs_of_pos hT0)
    have hπ1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hcoef : 1 / (2 * Real.pi) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    calc 1 / (2 * Real.pi) *
          ‖∫ σ : ℝ in (-ε)..(1 + ε), DDP_H1.integrand x ((σ : ℂ) + (T : ℝ) * Complex.I)‖
        ≤ (1 / 2) * (Chor * x ^ ((1 : ℝ) / 4 + ε)) := by gcongr
      _ = (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hb_unit : ‖((J01 : ℝ) : ℂ)‖ ≤ Cunit * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [J01]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have h1 := hCunit x (by linarith)
    have hπ1 : (1 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    calc (1 / Real.pi) * |∫ t : ℝ in (0 : ℝ)..1,
            (DDP_H1.integrand x (((-ε : ℝ) : ℂ) + (t : ℂ) * Complex.I)).re|
        ≤ 1 * Cunit := by gcongr
      _ = Cunit * 1 := by ring
      _ ≤ Cunit * x ^ ((1 : ℝ) / 4 + ε) := by gcongr
  have hb_quarter : ‖((1 / 4 : ℝ) : ℂ)‖ ≤ 1 * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith
  have hmatch :
      DirichletDivisorProblem.divisorError x -
        (1 / Real.pi) *
          (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
            (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
              (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) =
      DirichletDivisorProblem.divisorError x - J1T := by
    dsimp only [J1T, T, DDP_H1.Tfun, DDP_H1.integrand]
    simp only [Complex.ofReal_neg]
  rw [hmatch, hnorm_lhs, hmain_eq, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have htri1 := norm_add_le
    (((DirichletDivisorProblem.divisorSummatory x : ℂ) - Ir) + (((1 / 4 : ℝ) : ℂ) - Ibot + Itop))
    ((J01 : ℝ) : ℂ)
  have htri2 := norm_add_le
    ((DirichletDivisorProblem.divisorSummatory x : ℂ) - Ir)
    (((1 / 4 : ℝ) : ℂ) - Ibot + Itop)
  have htri3 := norm_add_le (((1 / 4 : ℝ) : ℂ) - Ibot) Itop
  have htri4 := norm_sub_le ((1 / 4 : ℝ) : ℂ) Ibot
  have hsumC :
      Cper * x ^ ((1 : ℝ) / 4 + ε) + 1 * x ^ ((1 : ℝ) / 4 + ε) +
        (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) + (Chor / 2) * x ^ ((1 : ℝ) / 4 + ε) +
        Cunit * x ^ ((1 : ℝ) / 4 + ε) =
      Ctot * x ^ ((1 : ℝ) / 4 + ε) := by
    dsimp only [Ctot]; ring
  linarith

