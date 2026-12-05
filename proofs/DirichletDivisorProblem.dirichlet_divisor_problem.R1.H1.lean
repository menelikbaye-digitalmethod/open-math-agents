import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1
import Mathlib

/-!
# Truncated Voronoï formula for the Dirichlet divisor problem

Proof of `OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.H1` combining
the Perron contour shift, Stirling asymptotic, and stationary phase steps.
-/


/-
# Truncated Voronoï formula via Perron contour shift, Stirling asymptotic, and stationary phase

Reduction `DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1` of the truncated Voronoï
formula at `N = ⌊√x⌋`.

Setting `T(x) = 2 * π * √((⌊√x⌋ + 1 / 2) * x)` and restricting to `0 < ε ≤ 1 / 8`, we decompose
the truncated Voronoï formula into three independently provable analytic steps:
- `H1`: Effective Perron formula, Cauchy rectangle shift from `Re s = 1 + ε` to `Re s = -ε`
  extracting the double-pole residue `x * log x + (2 * γ - 1) * x` at `s = 1` (and `O(1)` at
  `s = 0`), and Phragmén-Lindelöf convexity bounds on the horizontal segments at height `±T(x)`.
- `H2`: Functional equation `ζ(s) = χ(s) * ζ(1 - s)`, complex Stirling asymptotic for
  `χ(-ε + i * t) ^ 2 / (-ε + i * t)`, and term-by-term integration of the absolutely convergent
  Dirichlet series `ζ(1 + ε - i * t) ^ 2 = ∑' n, d(n) / n ^ (1 + ε - i * t)`.
- `H3`: Purely real stationary-phase evaluation of the oscillatory integrals for `1 ≤ n ≤ ⌊√x⌋`
  together with van der Corput first- and second-derivative bounds for `n > ⌊√x⌋` and tails.

The main theorem combines `H1`, `H2`, `H3` with the parent reduction's unconditional `O(1)` bound
`divisorError_add_two_sawtooth_bound` and monotonicity of `x ^ (1 / 4 + ε)` for `ε > 1 / 8`.
-/

-- Credit: @carterleffen

namespace OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1

open Filter Asymptotics DirichletDivisorProblem

/-- Effective Perron formula, contour shift to `Re s = -ε`, and convexity bounds on the horizontal
segments at height `T(x) = 2 * π * √((⌊√x⌋ + 1 / 2) * x)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    (fun x : ℝ =>
      divisorError x -
        (1 / Real.pi) *
          (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
            (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
              (-(ε : ℂ) + (t : ℂ) * Complex.I)).re))
    =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε)

/-- Functional equation for `ζ(-ε + i * t)`, complex Stirling reduction for `χ(-ε + i * t) ^ 2`,
and term-by-term integration of `ζ(1 + ε - i * t) ^ 2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    (fun x : ℝ =>
      (1 / Real.pi) *
        (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
          (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
            (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) -
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
            (t / (2 * Real.pi)) ^ (2 * ε) *
              Real.cos (t * Real.log (4 * Real.pi ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))))
    =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε)

/-- Real stationary-phase and van der Corput evaluation of the oscillatory series, recovering
Voronoï's truncated cosine sum at `N = ⌊√x⌋`. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
    (fun x : ℝ =>
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          (∫ t in (1 : ℝ)..(2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)),
            (t / (2 * Real.pi)) ^ (2 * ε) *
              Real.cos (t * Real.log (4 * Real.pi ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))) -
      (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
        ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
            Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4))
    =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε)

theorem main : H1 → H2 → H3 → OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.H1 := by
  intro h1 h2 h3 ε hε
  let δ : ℝ := min ε (1 / 8)
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_right ε (1 / 8)
  have hδε : δ ≤ ε := min_le_left ε (1 / 8)
  have h0 :
      (fun x : ℝ =>
        (-2 : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Int.fract (x / (k : ℝ)) - 1 / 2)) -
          divisorError x)
      =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + δ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨12, Filter.eventually_atTop.mpr ⟨4, fun x hx => ?_⟩⟩
    have hb :=
      OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.divisorError_add_two_sawtooth_bound
        hx
    have hsub :
        (-2 : ℝ) * (∑ k ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Int.fract (x / (k : ℝ)) - 1 / 2)) -
          divisorError x =
        -(divisorError x +
          2 * ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt x⌋₊, (Int.fract (x / (k : ℝ)) - 1 / 2)) := by
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hsub, abs_neg]
    have hpow : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) :=
      Real.one_le_rpow (by linarith) (by linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) by linarith)]
    linarith
  have hsum := ((h0.add (h1 δ hδ0 hδ8)).add (h2 δ hδ0 hδ8)).add (h3 δ hδ0 hδ8)
  have hmono : (fun x : ℝ => x ^ ((1 : ℝ) / 4 + δ)) =O[atTop] fun x => x ^ ((1 : ℝ) / 4 + ε) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  exact (hsum.congr' (Eventually.of_forall fun x => by ring) EventuallyEq.rfl).trans hmono

end OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1

section Child1

/-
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

lemma step_H1 : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H1 := by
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

end Child1

section Child2

/-
# Functional equation and complex Stirling reduction for the truncated Voronoï formula

Proof of `OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H2`.

For `0 < ε ≤ 1 / 8` and `T(x) = 2 * π * √((⌊√x⌋ + 1 / 2) * x)`, we prove that
`(1 / π) * ∫ t in 1..T(x), Re(ζ(-ε + i*t)^2 * x^(-ε + i*t) / (-ε + i*t))`
differs from
`(1 / (2 * π^2 * x^ε)) * ∑' n, (d(n) / n^(1 + ε)) * ∫ t in 1..T(x), (t / (2*π))^(2*ε) * cos(t * log(4*π^2*e^2*n*x / t^2))`
by `O(x^(1/4 + ε))` as `x → ∞`.

The proof proceeds in four steps:
1. Explicit vertical Stirling formula `Γ(z) = exp((z - 1/2) * log z - z + log(2*π)/2 + θ(z))`
   for `Im z ≠ 0` with `‖θ(z)‖ ≤ 1 / (12 * |Im z|) + 1 / (24 * (Im z)^2)` via third-order
   Euler-Maclaurin summation on Gudermann's remainder.
   (The vertical Stirling section and `sq_zeta_eq` / `zeta_eq_chi_mul` are adapted from
   `proofs/DirichletDivisorProblem.divisor_error_hardy.lean` — HardyDivisorOmega,
   Copyright 2026 Sky, GitHub: ChironTheCentaur, licensed under the Apache License, Version 2.0.)
2. Functional equation `ζ(s) = χ(s) * ζ(1 - s)` and the absolutely convergent Dirichlet series
   `ζ(1 + ε - i*t)^2 = ∑' n, d(n) / n^(1 + ε - i*t)`.
3. Uniform complex Stirling asymptotic
   `‖χ(-ε + i*t)^2 / (-ε + i*t) - M(ε, t)‖ ≤ (96 * e^12 + 7) * t^(2*ε - 1)`
   for all `0 < ε ≤ 1/8` and `t ≥ 1`, where
   `M(ε, t) = (1 / (2*π)) * (t / (2*π))^(2*ε) * exp(i * t * log(4*π^2*e^2 / t^2))`.
4. Dominated term-by-term integration over `[1, T(x)]` and integration of the `O(x^(-ε) * t^(2*ε - 1))`
   remainder, giving `O(x^(-ε) * T(x)^(2*ε)) = O(x^(ε / 2)) = O(x^(1/4 + ε))`.
-/

-- Credit: @carterleffen

namespace DirichletDivisorH2

open Complex Filter Topology Set MeasureTheory intervalIntegral LSeries
open scoped Real Nat

noncomputable section

-- ============================================================================
-- Section 1: Explicit vertical Stirling formula with Gudermann remainder
-- Adapted from HardyDivisorOmega (Apache License 2.0)
-- ============================================================================

/-- The third Bernoulli polynomial `B3(u) = u^3 - 3u^2/2 + u/2`. -/
def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

lemma abs_B3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 16 := by
  unfold B3
  have h01 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg h01 (sq_nonneg (u - 1 / 2)), sq_nonneg (u - 1 / 2), mul_nonneg h0 h01,
      mul_nonneg (sub_nonneg.2 h1) h01]

/-- Gudermann's term `g(w) = (w + 1/2) * (log(w + 1) - log w) - 1`. -/
def gT (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1

/-- `g(w)` minus its telescoping main part `1/(12w) - 1/(12(w + 1))`. -/
def hT (w : ℂ) : ℂ := gT w - (1 / (12 * w) - 1 / (12 * (w + 1)))

lemma slit {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + u ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hw

lemma ne0 {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + (u : ℂ) ≠ 0 := slitPlane_ne_zero (slit hw u)

/-- An antiderivative of `B3(u) / (w + u)^3`. -/
def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

lemma hasDerivAt_prim {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw u
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw u)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

lemma continuous_integrand {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3 := by
  refine Continuous.div ?_ (by fun_prop) (fun u => pow_ne_zero 3 (ne0 hw u))
  unfold B3; push_cast; fun_prop

lemma hT_eq_integral {w : ℂ} (hw : w.im ≠ 0) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_prim hw u)
    ((continuous_integrand hw).intervalIntegrable _ _)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw 0
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw 1
  simp only [hT, gT, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

/-- `phi v s = s / (v^2 * √(s^2 + v^2))`, an antiderivative of `(s^2 + v^2)^(-3/2)`. -/
def phi (v s : ℝ) : ℝ := s / (v ^ 2 * √(s ^ 2 + v ^ 2))

lemma hasDerivAt_phi {v : ℝ} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (phi v) (1 / ((s ^ 2 + v ^ 2) * √(s ^ 2 + v ^ 2))) s := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hs : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (v ^ 2)
  have H := (hasDerivAt_id s).div ((hs.sqrt hq.ne').const_mul (v ^ 2)) (by positivity)
  have hsq := Real.sq_sqrt hq.le
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · symm
    simp only [id]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [hsq]; ring
  all_goals simp [phi]

lemma abs_phi_le {v : ℝ} (hv : v ≠ 0) (s : ℝ) : |phi v s| ≤ 1 / v ^ 2 := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hv2 : 0 < v ^ 2 := by positivity
  have habs : |s| ≤ √(s ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [phi, abs_div, abs_of_pos (by positivity : 0 < v ^ 2 * √(s ^ 2 + v ^ 2)), div_le_div_iff₀
    (by positivity) hv2]
  nlinarith

lemma norm_integrand_le {w : ℂ} (hw : w.im ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
      * √((w.re + u) ^ 2 + w.im ^ 2))) := by
  have hq : 0 < (w.re + u) ^ 2 + w.im ^ 2 := by positivity
  have hn : ‖w + (u : ℂ)‖ = √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
  have hcube : ‖w + (u : ℂ)‖ ^ 3 = ((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [hn, pow_succ, Real.sq_sqrt hq.le]
  rw [norm_div, norm_pow, hcube, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div (|B3 u|)]
  gcongr
  exact abs_B3_le hu.1 hu.2

lemma norm_hT_le {w : ℂ} (hw : w.im ≠ 0) :
    ‖hT w‖ ≤ 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
  rw [hT_eq_integral hw, norm_mul]
  have hb : ∀ u : ℝ, 0 < (w.re + u) ^ 2 + w.im ^ 2 := fun u => by positivity
  have hcont : Continuous fun u : ℝ =>
      1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2)) := by
    refine Continuous.div continuous_const (by fun_prop) (fun u => ?_)
    have := hb u; positivity
  have hI : ∫ u in (0 : ℝ)..1, 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2))
      = phi w.im (w.re + 1) - phi w.im w.re := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun u => phi w.im (w.re + u))
      (fun u _ => ((hasDerivAt_phi hw (w.re + u)).comp u
        ((hasDerivAt_id u).const_add w.re)).congr_deriv (by simp))
      (hcont.intervalIntegrable _ _)]
    simp
  calc ‖-(1 / 3 : ℂ)‖ * ‖∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3‖
      ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, ‖(B3 u : ℂ) / (w + u) ^ 3‖ := by
        gcongr
        · norm_num
        · exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
          * √((w.re + u) ^ 2 + w.im ^ 2))) := by
        gcongr
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_integrand hw).norm.intervalIntegrable _ _)
          ((hcont.const_mul _).intervalIntegrable _ _) (fun u hu => norm_integrand_le hw hu)
    _ = 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
        rw [intervalIntegral.integral_const_mul, hI]; ring

lemma norm_hT_add_le {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ‖hT (z + k)‖ ≤ 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) := by
  have hw : (z + k).im ≠ 0 := by simpa using hz
  have := norm_hT_le hw
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero] at this
  push_cast; convert this using 3; ring_nf

lemma sum_norm_hT_le {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) := by
  calc ∑ k ∈ Finset.range n, ‖hT (z + k)‖
      ≤ ∑ k ∈ Finset.range n, 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) :=
        Finset.sum_le_sum fun k _ => norm_hT_add_le hz k
    _ = 1 / 48 * (phi z.im (z.re + n) - phi z.im (z.re + (0 : ℕ))) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ => phi z.im (z.re + k))]
    _ ≤ 1 / 48 * (1 / z.im ^ 2 + 1 / z.im ^ 2) := by
        have h1 := abs_phi_le hz (z.re + n)
        have h2 := abs_phi_le hz (z.re + (0 : ℕ))
        rw [abs_le] at h1 h2
        gcongr; linarith
    _ = 1 / (24 * z.im ^ 2) := by
        have : z.im ^ 2 ≠ 0 := by positivity
        field_simp; ring

lemma summable_hT {z : ℂ} (hz : z.im ≠ 0) : Summable fun k : ℕ => hT (z + k) :=
  Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

lemma norm_tsum_hT_le {z : ℂ} (hz : z.im ≠ 0) : ‖∑' k : ℕ, hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) :=
  (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

/-- The Stirling remainder `theta(z) = 1/(12z) + ∑_{k ≥ 0} hT(z + k)`. -/
def theta (z : ℂ) : ℂ := 1 / (12 * z) + ∑' k : ℕ, hT (z + k)

/-- Explicit bound for every `z` off the real axis: `‖theta z‖ ≤ 1/(12|Im z|) + 1/(24 (Im z)^2)`. -/
theorem norm_theta_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖theta z‖ ≤ 1 / (12 * |z.im|) + 1 / (24 * z.im ^ 2) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tsum_hT_le hz))
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  gcongr
  exact Complex.abs_im_le_norm z

lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), log (z + j) =
      (z + n + 1 / 2) * log (z + n) - (z - 1 / 2) * log z - n - ∑ k ∈ Finset.range n, gT (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, gT]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

lemma GammaSeq_eq_exp {z : ℂ} (hz : z.im ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = cexp (z * (Real.log n : ℂ) + (Real.log (n ! : ℕ) : ℂ)
      - ∑ j ∈ Finset.range (n + 1), log (z + j)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  rw [GammaSeq, exp_sub, exp_add, exp_sum, cpow_def_of_ne_zero hn', natCast_log, natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _ => (exp_log (hj j)).symm

lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n) atTop
      (𝓝 (Real.log (2 * π) / 2)) := by
  have h := ((Real.continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  have hlim : Real.log √π + 1 / 2 * Real.log 2 = Real.log (2 * π) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) hn0.ne', Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

lemma tendsto_log_shift {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz 0
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt log 1 1 := by
    simpa using hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul
      (z * (z + 1 / 2)) |>.const_add z
  have := hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    have := ne0 hz n
    contrapose! this
    have : z + n = n * (1 + z / n) := by field_simp; ring
    simp_all
  have hsplit : log (z + n) = (Real.log n : ℂ) + log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]; congr 1; push_cast; field_simp; ring
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

lemma tendsto_sum_gT {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT (z + k)) atTop (𝓝 (theta z)) := by
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  have hf : Tendsto (fun n : ℕ => 1 / (12 * (z + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (z / n + 1)⁻¹ * (1 / (n : ℂ)) / 12) atTop
        (𝓝 ((0 + 1)⁻¹ * 0 / 12)) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))).div_const 12
    simp only [zero_add, inv_one, mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : z / n + 1 ≠ 0 := by
      intro h; apply hj n; field_simp at h; linear_combination h
    field_simp
  have hS := (summable_hT hz).hasSum.tendsto_sum_nat
  have := (hf.const_sub (1 / (12 * z))).add hS
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hg : ∀ k : ℕ, gT (z + (k : ℂ)) = (1 / (12 * (z + (k : ℂ)))
      - 1 / (12 * (z + ((k + 1 : ℕ) : ℂ)))) + hT (z + (k : ℂ)) := by
    intro k; simp only [hT]; push_cast; rw [add_assoc]; ring
  have hsum : ∑ k ∈ Finset.range n, gT (z + (k : ℂ)) = (1 / (12 * z) - 1 / (12 * (z + (n : ℂ))))
      + ∑ k ∈ Finset.range n, hT (z + (k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun k _ => hg k), Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k : ℕ => 1 / (12 * (z + (k : ℂ))))]
    simp
  exact hsum.symm

/-- Stirling's formula with Gudermann remainder, valid for every `z` off the real axis. -/
theorem Gamma_eq_exp {z : ℂ} (hz : z.im ≠ 0) :
    Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + theta z) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have hG : Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z))) := by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [GammaSeq_eq_exp hz (by omega), Function.comp, sum_log_eq]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring

-- ============================================================================
-- Section 2: Functional equation and Dirichlet series for `ζ(s)^2`
-- ============================================================================

/-- The functional-equation factor `χ(s)` satisfying `ζ(s) = χ(s) * ζ(1 - s)`. -/
def chi (s : ℂ) : ℂ :=
  2 * (2 * π) ^ (s - 1) * Gamma (1 - s) * cos (π * (1 - s) / 2)

/-- Functional equation `ζ(s) = χ(s) * ζ(1 - s)` off the real axis. -/
theorem zeta_eq_chi_mul {s : ℂ} (hs : s.im ≠ 0) : riemannZeta s = chi s * riemannZeta (1 - s) := by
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
  have := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at this
  rw [this, chi, neg_sub]

/-- `ζ(s)^2 = ∑' n, d(n) / n^s` for `Re s > 1`, with absolute convergence. -/
lemma sq_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (n.divisors.card : ℂ) / (n : ℂ) ^ s) = riemannZeta s ^ 2 ∧
      Summable (fun n : ℕ => (n.divisors.card : ℂ) / (n : ℂ) ^ s) := by
  open ArithmeticFunction in
  set Z : ArithmeticFunction ℂ :=
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ) := by
    funext n; simp [Z]
  have h1 : (fun n : ℕ => ((n.divisors.card : ℕ) : ℂ)) = ⇑(Z * Z) := by
    have hsig : (fun n : ℕ => ((n.divisors.card : ℕ) : ℂ)) = fun n => ((sigma 0 n : ℕ) : ℂ) := by
      funext n; simp [sigma_zero_apply]
    rw [hsig, ← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
    funext n; simp only [Z, ← natCoe_mul, natCoe_apply]
  have hsZ : LSeriesSummable ⇑Z s := by rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs
  have hL : LSeries (fun n => ((n.divisors.card : ℕ) : ℂ)) s = riemannZeta s ^ 2 := by
    rw [h1, LSeries_mul' hsZ hsZ, hZ, LSeries_zeta_eq_riemannZeta hs, sq]
  have hS : LSeriesSummable (fun n => ((n.divisors.card : ℕ) : ℂ)) s := by
    rw [h1]; exact LSeriesSummable_mul hsZ hsZ
  have hterm : (fun n : ℕ => LSeries.term (fun k => ((k.divisors.card : ℕ) : ℂ)) s n) =
      (fun n : ℕ => (n.divisors.card : ℂ) / (n : ℂ) ^ s) := by
    funext n
    cases n with
    | zero => simp [LSeries.term]
    | succ k => simp [LSeries.term]
  refine ⟨?_, ?_⟩
  · simpa [LSeries, hterm] using hL
  · simpa [LSeriesSummable, hterm] using hS

lemma norm_divisor_term_eq (n : ℕ) {s : ℂ} :
    ‖(n.divisors.card : ℂ) / (n : ℂ) ^ s‖ = (n.divisors.card : ℝ) / (n : ℝ) ^ s.re := by
  cases n with
  | zero => simp
  | succ k =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hk]

lemma summable_divisor_real {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ σ) := by
  have h := (sq_zeta_eq (s := (σ : ℂ)) (by simpa using hσ)).2.norm
  simpa [norm_divisor_term_eq] using h

lemma norm_zeta_sq_le {σ t : ℝ} (hσ : 1 < σ) :
    ‖riemannZeta ((σ : ℂ) - (t : ℂ) * I) ^ 2‖ ≤
      ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ := by
  set w : ℂ := (σ : ℂ) - (t : ℂ) * I
  have hw : 1 < w.re := by simpa [w] using hσ
  obtain ⟨heq, hsum⟩ := sq_zeta_eq hw
  rw [← heq]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans (le_of_eq ?_)
  congr 1
  funext n
  rw [norm_divisor_term_eq]
  simp [w]

-- ============================================================================
-- Section 3: Complex Stirling asymptotic for `χ(-ε + i*t)^2 / (-ε + i*t)`
-- ============================================================================

/-- Leading asymptotic kernel `M(ε, t) = (1 / (2*π)) * (t / (2*π))^(2*ε) * exp(i * t * log(4*π^2*e^2 / t^2))`. -/
def mainKernel (ε t : ℝ) : ℂ :=
  (1 / (2 * π : ℂ)) * (((t / (2 * π)) ^ (2 * ε) : ℝ) : ℂ) *
    cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ))

lemma abs_log_one_add_le {u : ℝ} (hu : 0 ≤ u) : |Real.log (1 + u)| ≤ u := by
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
  linarith

lemma abs_arctan_sub_self_le {u : ℝ} (hu : 0 ≤ u) : |Real.arctan u - u| ≤ u ^ 3 / 3 := by
  have hf_mono : MonotoneOn (fun y : ℝ => y - Real.arctan y) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · exact fun y _ =>
        ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).differentiableAt.differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + y ^ 2)) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      rw [hd.deriv]
      have h1 : 1 / (1 + y ^ 2) ≤ 1 := by
        rw [one_div]; exact inv_le_one_of_one_le₀ (by nlinarith)
      linarith
  have hg_mono : MonotoneOn (fun y : ℝ => y ^ 3 / 3 - (y - Real.arctan y)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 3).div_const 3).sub
        (continuous_id.sub Real.continuous_arctan)).continuousOn
    · intro y _
      have hd1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
        simpa using (hasDerivAt_pow 3 y).div_const 3
      have hd2 : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + y ^ 2)) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro y _
      have hd1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
        simpa using (hasDerivAt_pow 3 y).div_const 3
      have hd2 : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + y ^ 2)) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      have hd : HasDerivAt (fun y : ℝ => y ^ 3 / 3 - (y - Real.arctan y))
          (y ^ 2 - (1 - 1 / (1 + y ^ 2))) y := hd1.sub hd2
      rw [hd.deriv]
      have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
      have heq : y ^ 2 - (1 - 1 / (1 + y ^ 2)) = y ^ 4 / (1 + y ^ 2) := by
        field_simp; ring
      rw [heq]
      positivity
  have h01 : 0 ≤ u - Real.arctan u := by
    have := hf_mono Set.self_mem_Ici hu hu
    simpa using this
  have h02 : u - Real.arctan u ≤ u ^ 3 / 3 := by
    have := hg_mono Set.self_mem_Ici hu hu
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.arctan_zero, sub_zero] at this
    linarith
  rw [abs_sub_comm, abs_of_nonneg h01]
  exact h02

lemma arg_sub_mul_I {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    arg ((a : ℂ) - (t : ℂ) * I) = -(π / 2) + Real.arctan (a / t) := by
  set r : ℝ := √(a ^ 2 + t ^ 2)
  set θ : ℝ := -(π / 2) + Real.arctan (a / t)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hat_pos : 0 < Real.arctan (a / t) := Real.arctan_pos.2 (div_pos ha ht)
  have hat_lt : Real.arctan (a / t) < π / 2 := Real.arctan_lt_pi_div_two (a / t)
  have hθ : θ ∈ Ioc (-π) π := by
    dsimp only [θ]
    constructor <;> linarith [Real.pi_pos]
  have hsq : √(1 + (a / t) ^ 2) = r / t := by
    have h1 : 1 + (a / t) ^ 2 = (a ^ 2 + t ^ 2) / t ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  have hcos : Real.cos θ = a / r := by
    have hθ' : θ = Real.arctan (a / t) - π / 2 := by ring
    rw [hθ', Real.cos_sub_pi_div_two, Real.sin_arctan, hsq]
    field_simp
  have hsin : Real.sin θ = -(t / r) := by
    have hθ' : θ = Real.arctan (a / t) - π / 2 := by ring
    rw [hθ', Real.sin_sub_pi_div_two, Real.cos_arctan, hsq]
    field_simp
  have hrepr : (a : ℂ) - (t : ℂ) * I = (r : ℂ) * (cos (θ : ℂ) + sin (θ : ℂ) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp <;> field_simp
  rw [hrepr]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

lemma log_sub_mul_I {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    log ((a : ℂ) - (t : ℂ) * I) =
      ((Real.log t : ℂ) - ((π / 2 : ℝ) : ℂ) * I + ((a / t : ℝ) : ℂ) * I) +
        (((Real.log (1 + a ^ 2 / t ^ 2) / 2 : ℝ) : ℂ) +
          (((Real.arctan (a / t) - a / t : ℝ) : ℂ) * I)) := by
  have hnorm : ‖(a : ℂ) - (t : ℂ) * I‖ = t * √(1 + a ^ 2 / t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have h1 : ((a : ℂ) - (t : ℂ) * I).re ^ 2 + ((a : ℂ) - (t : ℂ) * I).im ^ 2 =
        t ^ 2 * (1 + a ^ 2 / t ^ 2) := by
      simp; field_simp; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  have hre : Real.log ‖(a : ℂ) - (t : ℂ) * I‖ = Real.log t + Real.log (1 + a ^ 2 / t ^ 2) / 2 := by
    rw [hnorm, Real.log_mul ht.ne' (Real.sqrt_pos.2 (by positivity)).ne',
      Real.log_sqrt (by positivity)]
  rw [Complex.log, hre, arg_sub_mul_I ha ht]
  push_cast
  ring

lemma norm_cexp_sub_one_le (z : ℂ) : ‖cexp z - 1‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => cexp ((u : ℂ) * z)) (z * cexp ((u : ℂ) * z)) u := by
    intro u
    have h1 : HasDerivAt (fun w : ℂ => cexp (w * z)) (cexp ((u : ℂ) * z) * z) (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).mul_const z).cexp
    have h2 := h1.comp_ofReal
    convert h2 using 1
    ring
  have hcont : Continuous (fun u : ℝ => z * cexp ((u : ℂ) * z)) := by fun_prop
  have hftc : ∫ u in (0 : ℝ)..1, z * cexp ((u : ℂ) * z) = cexp z - 1 := by
    rw [integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) (hcont.intervalIntegrable _ _)]
    simp
  rw [← hftc]
  have hbound : ∀ u ∈ uIoc (0 : ℝ) 1, ‖z * cexp ((u : ℂ) * z)‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [norm_mul, Complex.norm_exp, mul_comm ‖z‖]
    have hre : ((u : ℂ) * z).re = u * z.re := by simp
    rw [hre]
    gcongr
    have hzre : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
    have h1 : u * z.re ≤ u * ‖z‖ := mul_le_mul_of_nonneg_left hzre hu.1.le
    have h2 : u * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hint

/-- Uniform complex Stirling asymptotic for `χ(-ε + i*t)^2 / (-ε + i*t)` on `t ≥ 1`, `0 < ε ≤ 1/8`. -/
theorem norm_chi_sq_div_sub_mainKernel_le {ε t : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (ht : 1 ≤ t) :
    ‖chi (-(ε : ℂ) + (t : ℂ) * I) ^ 2 / (-(ε : ℂ) + (t : ℂ) * I) - mainKernel ε t‖ ≤
      (96 * Real.exp 12 + 7) * t ^ (2 * ε - 1) := by
  have ht0 : 0 < t := by linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set a : ℝ := 1 + ε
  have ha0 : 0 < a := by linarith
  have ha9 : a ≤ 9 / 8 := by linarith
  set s : ℂ := -(ε : ℂ) + (t : ℂ) * I
  set w : ℂ := (a : ℂ) - (t : ℂ) * I
  have hw_eq : 1 - s = w := by simp only [s, w, a]; push_cast; ring
  have hs_ne : s ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [s] at this
    linarith
  have hw_im : w.im ≠ 0 := by simp [w]; linarith
  -- Gamma Stirling remainder
  set δ1 : ℝ := Real.log (1 + a ^ 2 / t ^ 2) / 2
  set δ2 : ℝ := Real.arctan (a / t) - a / t
  set RΓ : ℂ := I * (((a * (a - 1 / 2) / t : ℝ) : ℂ)) +
    (w - 1 / 2) * ((δ1 : ℂ) + (δ2 : ℂ) * I) + theta w
  set L0 : ℂ := ((a - 1 / 2 : ℝ) : ℂ) * (Real.log t : ℂ) - ((π * t / 2 : ℝ) : ℂ) +
    ((Real.log (2 * π) / 2 : ℝ) : ℂ) +
    I * (((-t * Real.log t + t - π / 2 * (a - 1 / 2) : ℝ) : ℂ))
  have hΓ_exp : Gamma w = cexp L0 * cexp RΓ := by
    rw [Gamma_eq_exp hw_im, ← Complex.exp_add]
    congr 1
    rw [log_sub_mul_I ha0 ht0]
    simp only [L0, RΓ, w, δ1, δ2]
    push_cast
    field_simp [ht0.ne']
    ring_nf
    simp [I_sq]
    ring
  -- Bound on ‖RΓ‖
  have hδ1 : |δ1| ≤ 1 / t ^ 2 := by
    have h1 := abs_log_one_add_le (show 0 ≤ a ^ 2 / t ^ 2 by positivity)
    have h2 : a ^ 2 / 2 ≤ 1 := by nlinarith
    have h3 : |δ1| = |Real.log (1 + a ^ 2 / t ^ 2)| / 2 := by
      simp [δ1, abs_div]
    rw [h3]
    calc |Real.log (1 + a ^ 2 / t ^ 2)| / 2
        ≤ (a ^ 2 / t ^ 2) / 2 := by linarith
      _ = (a ^ 2 / 2) / t ^ 2 := by ring
      _ ≤ 1 / t ^ 2 := by gcongr
  have hδ2 : |δ2| ≤ 1 / t ^ 2 := by
    have h1 := abs_arctan_sub_self_le (show 0 ≤ a / t by positivity)
    have h2 : a ^ 3 / 3 ≤ 1 := by nlinarith [sq_nonneg a]
    have h3 : (a / t) ^ 3 / 3 = (a ^ 3 / 3) / (t ^ 2 * t) := by ring
    have h4 : (a ^ 3 / 3) / (t ^ 2 * t) ≤ 1 / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg t]
    exact h1.trans (h3 ▸ h4)
  have hnorm_w_half : ‖w - 1 / 2‖ ≤ 2 * t := by
    have hsub : w - 1 / 2 = ((a - 1 / 2 : ℝ) : ℂ) + ((-(t : ℝ) : ℝ) : ℂ) * I := by
      simp only [w]; push_cast; ring
    rw [hsub]
    calc ‖((a - 1 / 2 : ℝ) : ℂ) + ((-(t : ℝ) : ℝ) : ℂ) * I‖
        ≤ ‖((a - 1 / 2 : ℝ) : ℂ)‖ + ‖((-(t : ℝ) : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |a - 1 / 2| + |t| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      _ ≤ 1 + t := by
          rw [abs_of_nonneg (by linarith), abs_of_pos ht0]
          linarith
      _ ≤ 2 * t := by linarith
  have hnorm_δ : ‖(δ1 : ℂ) + (δ2 : ℂ) * I‖ ≤ 2 / t ^ 2 := by
    calc ‖(δ1 : ℂ) + (δ2 : ℂ) * I‖
        ≤ ‖(δ1 : ℂ)‖ + ‖(δ2 : ℂ) * I‖ := norm_add_le _ _
      _ = |δ1| + |δ2| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 / t ^ 2 + 1 / t ^ 2 := add_le_add hδ1 hδ2
      _ = 2 / t ^ 2 := by ring
  have hnorm_θ : ‖theta w‖ ≤ 1 / t := by
    have h := norm_theta_le hw_im
    have him : |w.im| = t := by simp [w, abs_of_pos ht0]
    have him2 : w.im ^ 2 = t ^ 2 := by simp [w]
    rw [him, him2] at h
    have h1 : 1 / (24 * t ^ 2) ≤ 1 / (24 * t) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h2 : 1 / (12 * t) + 1 / (24 * t) = 1 / (8 * t) := by field_simp; ring
    have h3 : 1 / (8 * t) ≤ 1 / t := one_div_le_one_div_of_le ht0 (by linarith)
    linarith
  have hnorm_term1 : ‖I * (((a * (a - 1 / 2) / t : ℝ) : ℂ))‖ ≤ 1 / t := by
    have ha_half : 0 < a - 1 / 2 := by linarith
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h1 : a * (a - 1 / 2) ≤ 1 := by nlinarith
    exact div_le_div_of_nonneg_right h1 ht0.le
  have hnorm_term2 : ‖(w - 1 / 2) * ((δ1 : ℂ) + (δ2 : ℂ) * I)‖ ≤ 4 / t := by
    rw [norm_mul]
    calc ‖w - 1 / 2‖ * ‖(δ1 : ℂ) + (δ2 : ℂ) * I‖
        ≤ (2 * t) * (2 / t ^ 2) :=
          mul_le_mul hnorm_w_half hnorm_δ (norm_nonneg _) (by positivity)
      _ = 4 / t := by field_simp; ring
  have hnorm_RΓ : ‖RΓ‖ ≤ 6 / t := by
    calc ‖RΓ‖
        ≤ ‖I * (((a * (a - 1 / 2) / t : ℝ) : ℂ)) +
            (w - 1 / 2) * ((δ1 : ℂ) + (δ2 : ℂ) * I)‖ + ‖theta w‖ := norm_add_le _ _
      _ ≤ ‖I * (((a * (a - 1 / 2) / t : ℝ) : ℂ))‖ +
            ‖(w - 1 / 2) * ((δ1 : ℂ) + (δ2 : ℂ) * I)‖ + ‖theta w‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 1 / t + 4 / t + 1 / t := add_le_add (add_le_add hnorm_term1 hnorm_term2) hnorm_θ
      _ = 6 / t := by ring
  -- Cosine factorization
  set η2 : ℂ := cexp (-((π * t : ℝ) : ℂ) - I * ((π * a : ℝ) : ℂ))
  have hcos_eq : cos (π * w / 2) =
      (1 / 2 : ℂ) * cexp (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ)) * (1 + η2) := by
    rw [Complex.cos.eq_1]
    have he1 : (π * w / 2) * I = ((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ) := by
      simp only [w]; push_cast; ring_nf; simp [I_sq]; ring
    have he2 : -(π * w / 2) * I =
        (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ)) +
          (-((π * t : ℝ) : ℂ) - I * ((π * a : ℝ) : ℂ)) := by
      simp only [w]; push_cast; ring_nf; simp [I_sq]; ring
    have hexp2 : cexp (-(π * w / 2) * I) =
        cexp (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ)) * η2 := by
      rw [he2, Complex.exp_add]
    rw [he1, hexp2]
    ring
  have hnorm_η2 : ‖η2‖ ≤ 1 / t := by
    rw [Complex.norm_exp]
    have hre : (-((π * t : ℝ) : ℂ) - I * ((π * a : ℝ) : ℂ)).re = -(π * t) := by simp
    rw [hre, Real.exp_neg]
    have hexp : t ≤ Real.exp (π * t) := by
      have h1 := Real.add_one_le_exp (π * t)
      nlinarith [Real.pi_gt_three]
    rw [one_div]
    exact inv_anti₀ ht0 hexp
  -- Power factor (2 * π) ^ (s - 1)
  have hpow_eq : ((2 * π : ℂ)) ^ (s - 1) =
      cexp (((-a : ℝ) : ℂ) * (Real.log (2 * π) : ℂ) +
        I * ((t * Real.log (2 * π) : ℝ) : ℂ)) := by
    have h2π_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2π.ne'
    have hcast : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, cpow_def_of_ne_zero h2π_ne, ← Complex.ofReal_log h2π.le]
    congr 1
    simp only [s, a]
    push_cast
    ring
  -- Assemble chi(s)^2 / s = mainKernel(ε, t) * (E1^2 * E2^2 * E3)
  set E1 : ℂ := cexp RΓ
  set E2 : ℂ := 1 + η2
  set E3 : ℂ := (I * (t : ℂ)) / s
  have hchi_sq_div :
      chi s ^ 2 / s = mainKernel ε t * (E1 ^ 2 * E2 ^ 2 * E3) := by
    have hchi_eq : chi s =
        cexp (((1 / 2 + ε : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℝ) : ℂ) +
          I * (((t * (Real.log (2 * π) - Real.log t + 1) + π / 4 : ℝ) : ℂ))) * (E1 * E2) := by
      rw [chi, hw_eq, hpow_eq, hΓ_exp, hcos_eq]
      have hmul :
          2 * cexp (((-a : ℝ) : ℂ) * (Real.log (2 * π) : ℂ) +
            I * ((t * Real.log (2 * π) : ℝ) : ℂ)) * (cexp L0 * E1) *
            ((1 / 2 : ℂ) * cexp (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ)) * E2) =
          (cexp (((-a : ℝ) : ℂ) * (Real.log (2 * π) : ℂ) +
            I * ((t * Real.log (2 * π) : ℝ) : ℂ)) * cexp L0 *
            cexp (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ))) * (E1 * E2) := by ring
      rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      rw [Real.log_div ht0.ne' h2π.ne']
      simp only [L0, a]
      push_cast
      ring
    have hmain_exp :
        cexp (((1 / 2 + ε : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℝ) : ℂ) +
          I * (((t * (Real.log (2 * π) - Real.log t + 1) + π / 4 : ℝ) : ℂ))) ^ 2 =
        (I * (t : ℂ)) * mainKernel ε t := by
      rw [sq, ← Complex.exp_add]
      have hlog_eq :
          2 * (Real.log (2 * π) - Real.log t + 1) =
            Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) := by
        have h4 : 4 * π ^ 2 * Real.exp 2 = (2 * π) ^ 2 * Real.exp 2 := by ring
        rw [h4, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos 2).ne',
          Real.log_pow, Real.log_pow, Real.log_exp]
        ring
      have hexp_split :
          (((1 / 2 + ε : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℝ) : ℂ) +
            I * (((t * (Real.log (2 * π) - Real.log t + 1) + π / 4 : ℝ) : ℂ))) +
          (((1 / 2 + ε : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℝ) : ℂ) +
            I * (((t * (Real.log (2 * π) - Real.log t + 1) + π / 4 : ℝ) : ℂ))) =
          (((Real.log (t / (2 * π)) : ℝ) : ℂ) +
            (((2 * ε) * Real.log (t / (2 * π)) : ℝ) : ℂ)) +
          (((π : ℂ) / 2) * I +
            I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ)) := by
        rw [← hlog_eq]
        push_cast
        ring
      rw [hexp_split, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log (div_pos ht0 h2π),
        ← Complex.ofReal_exp, mul_comm (2 * ε), ← Real.rpow_def_of_pos (div_pos ht0 h2π),
        Complex.exp_pi_div_two_mul_I]
      simp only [mainKernel]
      push_cast
      ring
    rw [hchi_eq, mul_pow, hmain_exp, mul_pow]
    simp only [E3]
    field_simp [hs_ne]
  -- Bound ‖E1^2 * E2^2 * E3 - 1‖
  have hE1_sub : ‖E1 ^ 2 - 1‖ ≤ 12 * Real.exp 12 / t := by
    have hE1_sq : E1 ^ 2 = cexp (2 * RΓ) := by
      simp only [E1, sq, ← Complex.exp_add]; congr 1; ring
    rw [hE1_sq]
    have h2R : ‖2 * RΓ‖ ≤ 12 / t := by
      rw [norm_mul, Complex.norm_ofNat]
      calc (2 : ℝ) * ‖RΓ‖ ≤ 2 * (6 / t) := by linarith
        _ = 12 / t := by ring
    have h2R12 : ‖2 * RΓ‖ ≤ 12 := h2R.trans (div_le_self (by norm_num) ht)
    calc ‖cexp (2 * RΓ) - 1‖
        ≤ Real.exp ‖2 * RΓ‖ * ‖2 * RΓ‖ := norm_cexp_sub_one_le (2 * RΓ)
      _ ≤ Real.exp 12 * (12 / t) :=
          mul_le_mul (Real.exp_le_exp.2 h2R12) h2R (norm_nonneg _) (Real.exp_pos 12).le
      _ = 12 * Real.exp 12 / t := by ring
  have hE2_sub : ‖E2 ^ 2 - 1‖ ≤ 3 / t := by
    have h1 : E2 ^ 2 - 1 = 2 * η2 + η2 ^ 2 := by simp only [E2]; ring
    have hη1 : ‖η2‖ ≤ 1 := hnorm_η2.trans (div_le_self (by norm_num) ht)
    rw [h1]
    calc ‖2 * η2 + η2 ^ 2‖
        ≤ ‖2 * η2‖ + ‖η2 ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖η2‖ + ‖η2‖ * ‖η2‖ := by rw [norm_mul, Complex.norm_ofNat, norm_pow, sq]
      _ ≤ 2 * (1 / t) + 1 * (1 / t) :=
          add_le_add (by linarith) (mul_le_mul hη1 hnorm_η2 (norm_nonneg _) zero_le_one)
      _ = 3 / t := by ring
  have hE2_norm : ‖E2 ^ 2‖ ≤ 4 := by
    have hη1 : ‖η2‖ ≤ 1 := hnorm_η2.trans (div_le_self (by norm_num) ht)
    have hE2_1 : ‖E2‖ ≤ 2 := by
      calc ‖(1 : ℂ) + η2‖ ≤ ‖(1 : ℂ)‖ + ‖η2‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by simp [hη1]
        _ = 2 := by norm_num
    rw [norm_pow]
    nlinarith [norm_nonneg E2]
  have hE3_sub : ‖E3 - 1‖ ≤ 1 / t := by
    have h1 : E3 - 1 = (ε : ℂ) / s := by
      simp only [E3]
      field_simp [hs_ne]
      simp only [s]
      ring
    rw [h1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    have hst : t ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s
      simpa [s, abs_of_pos ht0] using this
    calc ε / ‖s‖ ≤ ε / t := div_le_div_of_nonneg_left hε0.le ht0 hst
      _ ≤ 1 / t := div_le_div_of_nonneg_right (by linarith) ht0.le
  have hE3_norm : ‖E3‖ ≤ 2 := by
    have h1 : ‖E3 - 1‖ ≤ 1 := hE3_sub.trans (div_le_self (by norm_num) ht)
    have h2 : E3 = (E3 - 1) + 1 := by ring
    rw [h2]
    calc ‖(E3 - 1) + 1‖ ≤ ‖E3 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp [h1]
      _ = 2 := by norm_num
  have hprod_sub : ‖E1 ^ 2 * E2 ^ 2 * E3 - 1‖ ≤ (96 * Real.exp 12 + 7) / t := by
    have hsplit : E1 ^ 2 * E2 ^ 2 * E3 - 1 =
        (E1 ^ 2 - 1) * E2 ^ 2 * E3 + (E2 ^ 2 - 1) * E3 + (E3 - 1) := by ring
    rw [hsplit]
    calc ‖(E1 ^ 2 - 1) * E2 ^ 2 * E3 + (E2 ^ 2 - 1) * E3 + (E3 - 1)‖
        ≤ ‖(E1 ^ 2 - 1) * E2 ^ 2 * E3 + (E2 ^ 2 - 1) * E3‖ + ‖E3 - 1‖ := norm_add_le _ _
      _ ≤ ‖(E1 ^ 2 - 1) * E2 ^ 2 * E3‖ + ‖(E2 ^ 2 - 1) * E3‖ + ‖E3 - 1‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖E1 ^ 2 - 1‖ * ‖E2 ^ 2‖ * ‖E3‖ + ‖E2 ^ 2 - 1‖ * ‖E3‖ + ‖E3 - 1‖ := by
          simp only [norm_mul]
      _ ≤ (12 * Real.exp 12 / t) * 4 * 2 + (3 / t) * 2 + 1 / t := by
          gcongr
      _ = (96 * Real.exp 12 + 7) / t := by ring
  -- Norm of mainKernel ε t
  have hmain_norm : ‖mainKernel ε t‖ ≤ t ^ (2 * ε) := by
    simp only [mainKernel, norm_mul, norm_div, norm_one]
    have hexp1 : ‖cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have h2π1 : (1 : ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    rw [hexp1, mul_one, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      abs_of_nonneg (Real.rpow_nonneg (div_nonneg ht0.le h2π.le) _),
      Real.div_rpow ht0.le h2π.le, one_div]
    have hpow_ge : 1 ≤ (2 * π) ^ (2 * ε) := Real.one_le_rpow h2π1 (by linarith)
    have hdiv_le : t ^ (2 * ε) / (2 * π) ^ (2 * ε) ≤ t ^ (2 * ε) :=
      div_le_self (Real.rpow_nonneg ht0.le _) hpow_ge
    calc (2 * π)⁻¹ * (t ^ (2 * ε) / (2 * π) ^ (2 * ε))
        ≤ 1 * t ^ (2 * ε) :=
          mul_le_mul (inv_le_one_of_one_le₀ h2π1) hdiv_le (by positivity) zero_le_one
      _ = t ^ (2 * ε) := one_mul _
  -- Final assembly
  rw [hchi_sq_div]
  have hfac : mainKernel ε t * (E1 ^ 2 * E2 ^ 2 * E3) - mainKernel ε t =
      mainKernel ε t * (E1 ^ 2 * E2 ^ 2 * E3 - 1) := by ring
  rw [hfac, norm_mul]
  calc ‖mainKernel ε t‖ * ‖E1 ^ 2 * E2 ^ 2 * E3 - 1‖
      ≤ t ^ (2 * ε) * ((96 * Real.exp 12 + 7) / t) :=
        mul_le_mul hmain_norm hprod_sub (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
    _ = (96 * Real.exp 12 + 7) * (t ^ (2 * ε) / t) := by ring
    _ = (96 * Real.exp 12 + 7) * t ^ (2 * ε - 1) := by
        rw [Real.rpow_sub ht0, Real.rpow_one]

-- ============================================================================
-- Section 4: Term-by-term integration and main asymptotic bound
-- ============================================================================

/-- Pointwise identification of the main series integrand with `Re(M(ε, t) * ζ(1+ε-it)^2 * x^(-ε+it))`. -/
lemma main_series_pointwise {ε x t : ℝ} (hε0 : 0 < ε) (hx : 0 < x) (ht : 0 < t) :
    (1 / (2 * π * x ^ ε)) *
      (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
        ((t / (2 * π)) ^ (2 * ε) *
          Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))) =
    (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * I) ^ 2 *
      (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * I)).re := by
  set w : ℂ := ((1 + ε : ℝ) : ℂ) - (t : ℂ) * I
  set s : ℂ := -(ε : ℂ) + (t : ℂ) * I
  have hw : 1 < w.re := by simp [w, hε0]
  obtain ⟨hzeta, hsum⟩ := sq_zeta_eq hw
  have hsum_all : Summable (fun n : ℕ =>
      mainKernel ε t * ((n.divisors.card : ℂ) / (n : ℂ) ^ w) * (x : ℂ) ^ s) :=
    (hsum.mul_left (mainKernel ε t)).mul_right ((x : ℂ) ^ s)
  have hrhs : mainKernel ε t * riemannZeta w ^ 2 * (x : ℂ) ^ s =
      ∑' n : ℕ, mainKernel ε t * ((n.divisors.card : ℂ) / (n : ℂ) ^ w) * (x : ℂ) ^ s := by
    rw [← hzeta, ← tsum_mul_left, ← tsum_mul_right]
  rw [hrhs, Complex.re_tsum hsum_all, ← tsum_mul_left]
  congr 1
  funext n
  cases n with
  | zero => simp
  | succ k =>
    set m : ℕ := k + 1
    have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hmw : ((m : ℂ) ^ w)⁻¹ =
        ((((m : ℝ) ^ (1 + ε))⁻¹ : ℝ) : ℂ) * cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)) := by
      have hlogm : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hm0.le]
      rw [cpow_def_of_ne_zero hmc, ← Complex.exp_neg, hlogm]
      have hexp : -((Real.log (m : ℝ) : ℂ) * w) =
          (((-(1 + ε) * Real.log (m : ℝ) : ℝ) : ℂ)) +
            I * ((t * Real.log (m : ℝ) : ℝ) : ℂ) := by
        simp only [w]
        push_cast
        ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
      congr 2
      rw [mul_comm (-(1 + ε)), ← Real.rpow_def_of_pos hm0, Real.rpow_neg hm0.le]
    have hxs : (x : ℂ) ^ s =
        (((x ^ ε)⁻¹ : ℝ) : ℂ) * cexp (I * ((t * Real.log x : ℝ) : ℂ)) := by
      rw [cpow_def_of_ne_zero hxc]
      have hexp : Complex.log (x : ℂ) * s =
          (((-ε * Real.log x : ℝ) : ℂ)) + I * ((t * Real.log x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_log hx.le]
        simp only [s]
        push_cast
        ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
      congr 2
      rw [mul_comm (-ε), ← Real.rpow_def_of_pos hx, Real.rpow_neg hx.le]
    have hlog_sum :
        Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) + Real.log (m : ℝ) + Real.log x =
          Real.log (4 * π ^ 2 * Real.exp 2 * (m : ℝ) * x / t ^ 2) := by
      rw [← Real.log_mul (by positivity) hm0.ne', ← Real.log_mul (by positivity) hx.ne']
      congr 1
      ring
    have hprod :
        mainKernel ε t * ((m.divisors.card : ℂ) / (m : ℂ) ^ w) * (x : ℂ) ^ s =
        (((1 / (2 * π * x ^ ε)) * (((m.divisors.card : ℝ) / (m : ℝ) ^ (1 + ε)) *
          (t / (2 * π)) ^ (2 * ε)) : ℝ) : ℂ) *
        cexp (((t * Real.log (4 * π ^ 2 * Real.exp 2 * (m : ℝ) * x / t ^ 2) : ℝ) : ℂ) * I) := by
      rw [div_eq_mul_inv, hmw, hxs]
      simp only [mainKernel]
      have hexp_mul :
          cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ)) *
            cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)) *
            cexp (I * ((t * Real.log x : ℝ) : ℂ)) =
          cexp (((t * Real.log (4 * π ^ 2 * Real.exp 2 * (m : ℝ) * x / t ^ 2) : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [← hlog_sum]
        push_cast
        ring
      calc (1 / (2 * π : ℂ)) * (((t / (2 * π)) ^ (2 * ε) : ℝ) : ℂ) *
            cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ)) *
            ((m.divisors.card : ℂ) * (((((m : ℝ) ^ (1 + ε))⁻¹ : ℝ) : ℂ) *
              cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)))) *
            ((((x ^ ε)⁻¹ : ℝ) : ℂ) * cexp (I * ((t * Real.log x : ℝ) : ℂ)))
          = ((1 / (2 * π : ℂ)) * (((t / (2 * π)) ^ (2 * ε) : ℝ) : ℂ) * (m.divisors.card : ℂ) *
              ((((m : ℝ) ^ (1 + ε))⁻¹ : ℝ) : ℂ) * (((x ^ ε)⁻¹ : ℝ) : ℂ)) *
            (cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ)) *
              cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)) *
              cexp (I * ((t * Real.log x : ℝ) : ℂ))) := by ring
        _ = _ := by
            rw [hexp_mul]
            congr 1
            push_cast
            ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    ring

/-- Interchange of `∑'` and `∫` in the oscillatory series term of `H2`. -/
lemma tsum_integral_eq_integral_mainKernel {ε x T : ℝ} (hε0 : 0 < ε) (hx : 0 < x) (hT : 1 ≤ T) :
    (1 / (2 * π ^ 2 * x ^ ε)) *
      (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
        (∫ t in (1 : ℝ)..T, (t / (2 * π)) ^ (2 * ε) *
          Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))) =
    (1 / π) * ∫ t in (1 : ℝ)..T,
      (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * I) ^ 2 *
        (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * I)).re := by
  let F : ℕ → ℝ → ℝ := fun n t =>
    ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
      ((t / (2 * π)) ^ (2 * ε) *
        Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hF_bound : ∀ (n : ℕ) {t : ℝ}, t ∈ Ioc (1 : ℝ) T →
      ‖F n t‖ ≤ ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (T / (2 * π)) ^ (2 * ε) := by
    intro n t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [F, Real.norm_eq_abs, abs_mul]
    have h1 : |(n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)| =
        (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) :=
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h2 : |(t / (2 * π)) ^ (2 * ε)| = (t / (2 * π)) ^ (2 * ε) :=
      abs_of_nonneg (Real.rpow_nonneg (div_nonneg ht0.le h2π.le) _)
    rw [h1, h2]
    have h3 : (t / (2 * π)) ^ (2 * ε) *
        |Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2))| ≤
        (T / (2 * π)) ^ (2 * ε) := by
      calc (t / (2 * π)) ^ (2 * ε) *
            |Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2))|
          ≤ (t / (2 * π)) ^ (2 * ε) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
              (Real.rpow_nonneg (div_nonneg ht0.le h2π.le) _)
        _ = (t / (2 * π)) ^ (2 * ε) := mul_one _
        _ ≤ (T / (2 * π)) ^ (2 * ε) :=
            Real.rpow_le_rpow (div_nonneg ht0.le h2π.le)
              (div_le_div_of_nonneg_right ht.2 h2π.le) (by linarith)
    exact mul_le_mul_of_nonneg_left h3
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Icc 1 T) := by
    intro n
    cases n with
    | zero =>
      have h0 : F 0 = fun _ => 0 := by funext t; simp [F]
      rw [h0]
      exact continuousOn_const
    | succ k =>
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
      · refine ContinuousOn.rpow_const (continuousOn_id.div_const _) (fun t ht => Or.inl ?_)
        have ht0 : 0 < t := by linarith [ht.1]
        exact (div_pos ht0 h2π).ne'
      · refine Real.continuous_cos.comp_continuousOn (continuousOn_id.mul ?_)
        refine ContinuousOn.log ?_ (fun t ht => ?_)
        · exact continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => by
            have ht0 : 0 < t := by linarith [ht.1]
            positivity)
        · have ht0 : 0 < t := by linarith [ht.1]
          have hm0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          exact (div_pos (by positivity) (by positivity)).ne'
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioc 1 T) volume :=
    fun n => (hF_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm_sum : Summable (fun n : ℕ => ∫ t in Ioc (1 : ℝ) T, ‖F n t‖) := by
    have hdom : Summable (fun n : ℕ =>
        ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (T / (2 * π)) ^ (2 * ε) * (T - 1)) :=
      ((summable_divisor_real (by linarith)).mul_right _).mul_right _
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hdom
    have hle : ∫ t in Ioc (1 : ℝ) T, ‖F n t‖ ≤
        ∫ _t in Ioc (1 : ℝ) T,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (T / (2 * π)) ^ (2 * ε) := by
      refine setIntegral_mono_on (hF_int n).norm (integrableOn_const (by simp))
        measurableSet_Ioc (fun t ht => hF_bound n ht)
    refine hle.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT, mul_comm]
  have hswap :
      (∑' n : ℕ, ∫ t in Ioc (1 : ℝ) T, F n t) = ∫ t in Ioc (1 : ℝ) T, ∑' n : ℕ, F n t :=
    (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hnorm_sum).tsum_eq
  have hpull :
      (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
        (∫ t in (1 : ℝ)..T, (t / (2 * π)) ^ (2 * ε) *
          Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))) =
      ∫ t in Ioc (1 : ℝ) T, ∑' n : ℕ, F n t := by
    rw [← hswap]
    congr 1
    funext n
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT]
  rw [hpull, intervalIntegral.integral_of_le hT]
  have hcoeff : (1 / (2 * π ^ 2 * x ^ ε)) = (1 / π) * (1 / (2 * π * x ^ ε)) := by ring
  rw [hcoeff, mul_assoc, ← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  exact main_series_pointwise hε0 hx (by linarith [ht.1])

lemma continuousOn_zeta_integrand {ε x T : ℝ} (hx : 0 < x) :
    ContinuousOn
      (fun t : ℝ =>
        (riemannZeta (-(ε : ℂ) + (t : ℂ) * I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * I) /
          (-(ε : ℂ) + (t : ℂ) * I)).re)
      (Icc 1 T) := by
  have hs_cont : Continuous (fun t : ℝ => -(ε : ℂ) + (t : ℂ) * I) := by fun_prop
  refine Complex.continuous_re.comp_continuousOn ?_
  refine ContinuousOn.div ?_ hs_cont.continuousOn (fun t ht => ?_)
  · refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.pow (fun t ht => ?_) 2
      have hs1 : -(ε : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h
        have := congrArg Complex.im h
        simp at this
        linarith [ht.1]
      exact (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => -(ε : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta hs1).continuousAt hs_cont.continuousAt).continuousWithinAt
    · exact (continuous_const.cpow hs_cont (fun _ => Or.inl (by simpa using hx))).continuousOn
  · intro h
    have := congrArg Complex.im h
    simp at this
    linarith [ht.1]

lemma continuousOn_mainKernel_integrand {ε x T : ℝ} (hε0 : 0 < ε) (hx : 0 < x) :
    ContinuousOn
      (fun t : ℝ =>
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * I)).re)
      (Icc 1 T) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hw_cont : Continuous (fun t : ℝ => ((1 + ε : ℝ) : ℂ) - (t : ℂ) * I) := by fun_prop
  have hs_cont : Continuous (fun t : ℝ => -(ε : ℂ) + (t : ℂ) * I) := by fun_prop
  refine Complex.continuous_re.comp_continuousOn ?_
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · unfold mainKernel
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.rpow_const (continuousOn_id.div_const _) (fun t ht => Or.inl ?_)
      have ht0 : 0 < t := by linarith [ht.1]
      exact (div_pos ht0 h2π).ne'
    · refine Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_))
      refine continuousOn_id.mul (ContinuousOn.log ?_ (fun t ht => ?_))
      · exact continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => by
          have ht0 : 0 < t := by linarith [ht.1]
          positivity)
      · have ht0 : 0 < t := by linarith [ht.1]
        exact (div_pos (by positivity) (by positivity)).ne'
  · refine ContinuousOn.pow (fun t ht => ?_) 2
    have hw1 : ((1 + ε : ℝ) : ℂ) - (t : ℂ) * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) - (u : ℂ) * I)
      (differentiableAt_riemannZeta hw1).continuousAt hw_cont.continuousAt).continuousWithinAt
  · exact (continuous_const.cpow hs_cont (fun _ => Or.inl (by simpa using hx))).continuousOn

lemma T_ge_one {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ 2 * π * √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x) := by
  have hinner : (1 / 2 : ℝ) ≤ ((⌊√x⌋₊ : ℝ) + 1 / 2) * x := by
    have h0 : (0 : ℝ) ≤ (⌊√x⌋₊ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsq : 1 / 2 ≤ √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x) := by
    calc (1 / 2 : ℝ) = √(1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.pi_gt_three]

lemma T_le_ten_rpow {x : ℝ} (hx : 1 ≤ x) :
    2 * π * √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x) ≤ 10 * x ^ ((3 : ℝ) / 4) := by
  have hx0 : 0 < x := by linarith
  have hsq1 : 1 ≤ √x := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have hfl : (⌊√x⌋₊ : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
  have hinner : ((⌊√x⌋₊ : ℝ) + 1 / 2) * x ≤ 2 * (√x * x) := by nlinarith
  have hprod : √x * x = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hx0.ne']
    norm_num
  have hsqrt_prod : √(2 * (√x * x)) = √2 * x ^ ((3 : ℝ) / 4) := by
    rw [hprod, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ ((3 : ℝ) / 2)),
      ← Real.rpow_mul hx0.le]
    norm_num
  have hsqrt2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2π : 2 * π * √2 ≤ 10 := by
    nlinarith [Real.pi_lt_d2, Real.sqrt_nonneg 2]
  calc 2 * π * √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x)
      ≤ 2 * π * √(2 * (√x * x)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by positivity)
    _ = (2 * π * √2) * x ^ ((3 : ℝ) / 4) := by rw [hsqrt_prod]; ring
    _ ≤ 10 * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h2π (Real.rpow_nonneg hx0.le _)

end

end DirichletDivisorH2

lemma step_H2 : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H2 := by
  intro ε hε0 hε8
  open DirichletDivisorH2 in
  let S : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
  have hS0 : 0 ≤ S := tsum_nonneg fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let C : ℝ := (1 / Real.pi) * (96 * Real.exp 12 + 7) * S * (10 / (2 * ε))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
  have hx0 : 0 < x := by linarith
  set T : ℝ := 2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)
  have hT1 : 1 ≤ T := T_ge_one hx
  have hT10 : T ≤ 10 * x ^ ((3 : ℝ) / 4) := T_le_ten_rpow hx
  rw [tsum_integral_eq_integral_mainKernel hε0 hx0 hT1]
  have hsub_int :
      (1 / Real.pi) *
        (∫ t in (1 : ℝ)..T,
          (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
            (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) -
      (1 / Real.pi) *
        (∫ t in (1 : ℝ)..T,
          (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) =
      (1 / Real.pi) *
        ∫ t in (1 : ℝ)..T,
          ((riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
            (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
          (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((continuousOn_zeta_integrand hx0).intervalIntegrable_of_Icc hT1)
      ((continuousOn_mainKernel_integrand hε0 hx0).intervalIntegrable_of_Icc hT1)]
  rw [hsub_int, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have hdiff_cont : ContinuousOn
      (fun t : ℝ =>
        (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
          (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re)
      (Set.Icc 1 T) :=
    (continuousOn_zeta_integrand hx0).sub (continuousOn_mainKernel_integrand hε0 hx0)
  have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T,
      |(riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
        (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
        (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
      (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
        (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re| ≤
      ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * t ^ (2 * ε - 1) := by
    intro t ht
    have hs_im : (-(ε : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by simp; linarith [ht.1]
    have h1s : 1 - (-(ε : ℂ) + (t : ℂ) * Complex.I) = ((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I := by
      push_cast; ring
    have hfe : riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) =
        chi (-(ε : ℂ) + (t : ℂ) * Complex.I) *
          riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) := by
      rw [zeta_eq_chi_mul hs_im, h1s]
    have halg :
        (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
          (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re =
        ((chi (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 / (-(ε : ℂ) + (t : ℂ) * Complex.I) -
          mainKernel ε t) *
          riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re := by
      rw [← Complex.sub_re, hfe, mul_pow]
      congr 1
      ring
    rw [halg]
    have hre_le := Complex.abs_re_le_norm
      ((chi (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 / (-(ε : ℂ) + (t : ℂ) * Complex.I) -
        mainKernel ε t) *
        riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
        (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I))
    have hxn : ‖(x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ (-ε) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    refine hre_le.trans ?_
    rw [norm_mul, norm_mul, hxn]
    have hst := norm_chi_sq_div_sub_mainKernel_le hε0 hε8 ht.1
    have hzt : ‖riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2‖ ≤ S :=
      norm_zeta_sq_le (by linarith)
    have ht0 : 0 < t := by linarith [ht.1]
    calc ‖chi (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 / (-(ε : ℂ) + (t : ℂ) * Complex.I) -
            mainKernel ε t‖ *
          ‖riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2‖ * x ^ (-ε)
        ≤ ((96 * Real.exp 12 + 7) * t ^ (2 * ε - 1)) * S * x ^ (-ε) := by
          gcongr
      _ = ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * t ^ (2 * ε - 1) := by ring
  have hrpow_cont : ContinuousOn (fun t : ℝ => t ^ (2 * ε - 1)) (Set.Icc 1 T) :=
    ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
  have hint_bound :
      |∫ t in (1 : ℝ)..T,
        ((riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
          (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re)| ≤
      ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * (T ^ (2 * ε) / (2 * ε)) := by
    have hni := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := fun t : ℝ =>
        (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
          (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) hT1
    calc |∫ t in (1 : ℝ)..T,
            ((riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
              (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
            (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re)|
        ≤ ∫ t in (1 : ℝ)..T,
            |(riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
              (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
            (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re| := by
          simpa only [Real.norm_eq_abs] using hni
      _ ≤ ∫ t in (1 : ℝ)..T, ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * t ^ (2 * ε - 1) := by
          refine intervalIntegral.integral_mono_on hT1
            (hdiff_cont.abs.intervalIntegrable_of_Icc hT1)
            ((hrpow_cont.const_mul _).intervalIntegrable_of_Icc hT1) hpt
      _ = ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * ∫ t in (1 : ℝ)..T, t ^ (2 * ε - 1) :=
          intervalIntegral.integral_const_mul _ _
      _ = ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) *
            ((T ^ (2 * ε - 1 + 1) - (1 : ℝ) ^ (2 * ε - 1 + 1)) / (2 * ε - 1 + 1)) := by
          rw [integral_rpow (Or.inl (by linarith))]
      _ ≤ ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * (T ^ (2 * ε) / (2 * ε)) := by
          have hsub1 : (T ^ (2 * ε - 1 + 1) - (1 : ℝ) ^ (2 * ε - 1 + 1)) / (2 * ε - 1 + 1) ≤
              T ^ (2 * ε) / (2 * ε) := by
            have he : 2 * ε - 1 + 1 = 2 * ε := by ring
            rw [he, Real.one_rpow]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left hsub1 (by positivity)
  have hT_pow : x ^ (-ε) * T ^ (2 * ε) ≤ 10 * x ^ ((1 : ℝ) / 4 + ε) := by
    have h1 : T ^ (2 * ε) ≤ (10 * x ^ ((3 : ℝ) / 4)) ^ (2 * ε) :=
      Real.rpow_le_rpow (by linarith) hT10 (by linarith)
    have h2 : (10 * x ^ ((3 : ℝ) / 4)) ^ (2 * ε) = 10 ^ (2 * ε) * x ^ ((3 : ℝ) / 2 * ε) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul hx0.le]
      congr 2; ring
    have h10 : (10 : ℝ) ^ (2 * ε) ≤ 10 := by
      calc (10 : ℝ) ^ (2 * ε) ≤ (10 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 10 := Real.rpow_one 10
    have h3 : x ^ (-ε) * x ^ ((3 : ℝ) / 2 * ε) = x ^ (ε / 2) := by
      rw [← Real.rpow_add hx0]
      congr 1; ring
    have h4 : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    calc x ^ (-ε) * T ^ (2 * ε)
        ≤ x ^ (-ε) * (10 ^ (2 * ε) * x ^ ((3 : ℝ) / 2 * ε)) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Real.rpow_nonneg hx0.le _)
      _ = 10 ^ (2 * ε) * (x ^ (-ε) * x ^ ((3 : ℝ) / 2 * ε)) := by ring
      _ = 10 ^ (2 * ε) * x ^ (ε / 2) := by rw [h3]
      _ ≤ 10 * x ^ ((1 : ℝ) / 4 + ε) :=
          mul_le_mul h10 h4 (Real.rpow_nonneg hx0.le _) (by norm_num)
  calc (1 / Real.pi) *
        |∫ t in (1 : ℝ)..T,
          ((riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
            (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
          (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re)|
      ≤ (1 / Real.pi) * (((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * (T ^ (2 * ε) / (2 * ε))) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = ((1 / Real.pi) * (96 * Real.exp 12 + 7) * S * (1 / (2 * ε))) * (x ^ (-ε) * T ^ (2 * ε)) := by
        ring
    _ ≤ ((1 / Real.pi) * (96 * Real.exp 12 + 7) * S * (1 / (2 * ε))) *
          (10 * x ^ ((1 : ℝ) / 4 + ε)) :=
        mul_le_mul_of_nonneg_left hT_pow (by positivity)
    _ = C * x ^ ((1 : ℝ) / 4 + ε) := by
        dsimp only [C]; ring
end Child2

section Child3

/-
# Stationary-phase and van der Corput evaluation for Voronoï's truncated formula

This file proves step `H3` of the depth-2 reduction
`DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1`.

For `0 < ε ≤ 1 / 8`, `N = ⌊√x⌋`, and `T = 2 * π * √((N + 1 / 2) * x)`, we evaluate the
oscillatory Dirichlet series
`(1 / (2 * π ^ 2 * x ^ ε)) * ∑' n, (d(n) / n ^ (1 + ε)) * ∫ t in 1..T, (t / (2 * π)) ^ (2 * ε) * cos (φ_n(t))`
up to `O_ε(x ^ (1 / 4 + ε))`, where `φ_n(t) = t * log (4 * π ^ 2 * e ^ 2 * n * x / t ^ 2)`.

Key ingredients:
1. Elementary divisor and harmonic sum bounds (`d(n) ≤ 2 * √n` and summability of `d(n) / n ^ (1 + ε)`).
2. Monotone van der Corput first-derivative oscillatory integral bounds via integration by parts.
3. Complex Gaussian integral limit yielding the Fresnel integral with explicit cutoff error `1 / A + 1 / B`.
4. Exact real-analytic Morse change of variables `v(s) ^ 2 = 2 * (1 - s + s * log s)` via `dslope`,
   eliminating phase-approximation errors completely and reducing the non-Fresnel remainder to a
   single integration by parts on the compact interval `[1 / 2, 2]`.
-/

-- Credit: @carterleffen

open Filter MeasureTheory Set Topology Real
open scoped Real

namespace DirichletDivisorH3

/- ### Section 1: Elementary arithmetic, divisor, and harmonic bounds -/

private lemma divisors_card_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  set m : ℕ := Nat.sqrt n
  have hsub : n.divisors ⊆
      (n.divisors.filter (· ≤ m)) ∪ (n.divisors.filter (m < ·)) := by
    intro a ha
    by_cases h : a ≤ m
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, not_le.mp h⟩)
  have h1 : (n.divisors.filter (· ≤ m)).card ≤ m := by
    calc (n.divisors.filter (· ≤ m)).card
        ≤ (Finset.Icc 1 m).card := by
          apply Finset.card_le_card
          intro a ha
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
          exact ⟨Nat.pos_of_dvd_of_pos ha.1.1 (by omega), ha.2⟩
      _ = m := by simp
  have h2 : (n.divisors.filter (m < ·)).card ≤ m := by
    have hinj : Set.InjOn (fun a => n / a) (n.divisors.filter (m < ·)) := by
      intro a ha b hb hab
      dsimp only at hab
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at ha hb
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (by omega)
      have hmul_a : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
      have hmul_b : b * (n / b) = n := Nat.mul_div_cancel' hb.1.1
      have hq_pos : 0 < n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha.1.1) ha0
      rw [hab] at hmul_a
      exact Nat.eq_of_mul_eq_mul_right (hab ▸ hq_pos) (hmul_a.trans hmul_b.symm)
    have hmaps : Set.MapsTo (fun a => n / a) (n.divisors.filter (m < ·)) (Finset.Icc 1 m) := by
      intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ha ⊢
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha.1.1 (by omega)
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) ha.1.1) ha0, ?_⟩
      have hlt : n < (m + 1) * (m + 1) := by
        simpa [sq] using Nat.lt_succ_sqrt' n
      have hmul : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
      have hle : m + 1 ≤ a := ha.2
      by_contra hgt
      have hgt' : m + 1 ≤ n / a := by omega
      have hge : (m + 1) * (m + 1) ≤ a * (n / a) := Nat.mul_le_mul hle hgt'
      omega
    calc (n.divisors.filter (m < ·)).card
        ≤ (Finset.Icc 1 m).card := Finset.card_le_card_of_injOn (fun a => n / a) hmaps hinj
      _ = m := by simp
  have hcard : n.divisors.card ≤ 2 * m := by
    calc n.divisors.card
        ≤ ((n.divisors.filter (· ≤ m)) ∪ (n.divisors.filter (m < ·))).card :=
          Finset.card_le_card hsub
      _ ≤ (n.divisors.filter (· ≤ m)).card + (n.divisors.filter (m < ·)).card :=
          Finset.card_union_le _ _
      _ ≤ m + m := add_le_add h1 h2
      _ = 2 * m := by ring
  have hm_le : (m : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg m) (Nat.cast_nonneg n), sq]
    exact_mod_cast Nat.sqrt_le n
  calc (n.divisors.card : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hcard
    _ = 2 * (m : ℝ) := by push_cast; ring
    _ ≤ 2 * Real.sqrt (n : ℝ) := by linarith

private lemma summable_divisors_div_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
  have h1 : Summable (fun k : ℕ => ((k : ℝ) ^ (1 + ε))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have hnonneg : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) := fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine summable_of_sum_le hnonneg (c := (∑' k : ℕ, ((k : ℝ) ^ (1 + ε))⁻¹) ^ 2) fun s => ?_
  set M : ℕ := s.sup id + 1
  have hsM : ∀ n ∈ s, n < M := fun n hn =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  have hstep :
      ∑ n ∈ s, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) ≤
        ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          ((p.1 : ℝ) ^ (1 + ε))⁻¹ * ((p.2 : ℝ) ^ (1 + ε))⁻¹ := by
    have hrewrite :
        ∑ n ∈ s, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) =
          ∑ x ∈ s.sigma (fun n => n.divisors),
            ((x.2 : ℝ) ^ (1 + ε))⁻¹ * (((x.1 / x.2 : ℕ) : ℝ) ^ (1 + ε))⁻¹ := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hterm : ∀ d ∈ n.divisors,
          ((d : ℝ) ^ (1 + ε))⁻¹ * (((n / d : ℕ) : ℝ) ^ (1 + ε))⁻¹ =
            1 / (n : ℝ) ^ (1 + ε) := by
        intro d hd
        rw [Nat.mem_divisors] at hd
        have hmul : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hd.1
        rw [one_div, ← mul_inv, ← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg (n / d)), hmul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hrewrite]
    let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hinj : Set.InjOn e ↑(s.sigma fun n => n.divisors) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx hy
      have h1' : x.2 = y.2 := congrArg Prod.fst hxy
      have h2' : x.1 / x.2 = y.1 / y.2 := congrArg Prod.snd hxy
      have hx_eq : x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' hx.2.1).symm
      have hy_eq : y.1 = y.2 * (y.1 / y.2) := (Nat.mul_div_cancel' hy.2.1).symm
      have hfst : x.1 = y.1 := by rw [hx_eq, hy_eq, h2', h1']
      exact Sigma.ext hfst (heq_of_eq h1')
    have himg :
        ∑ x ∈ s.sigma (fun n => n.divisors),
            ((x.2 : ℝ) ^ (1 + ε))⁻¹ * (((x.1 / x.2 : ℕ) : ℝ) ^ (1 + ε))⁻¹ =
          ∑ p ∈ (s.sigma (fun n => n.divisors)).image e,
            ((p.1 : ℝ) ^ (1 + ε))⁻¹ * ((p.2 : ℝ) ^ (1 + ε))⁻¹ :=
      (Finset.sum_image (f := fun p : ℕ × ℕ => ((p.1 : ℝ) ^ (1 + ε))⁻¹ * ((p.2 : ℝ) ^ (1 + ε))⁻¹)
        (g := e) fun x hx y hy hxy => hinj hx hy hxy).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hx
      simp only [e, Finset.mem_product, Finset.mem_range]
      have hnM : x.1 < M := hsM x.1 hx.1
      have hn0 : 0 < x.1 := Nat.pos_of_ne_zero hx.2.2
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd hn0 hx.2.1) hnM,
        lt_of_le_of_lt (Nat.div_le_self x.1 x.2) hnM⟩
    · intro p _ _
      exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  calc ∑ n ∈ s, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
      ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M,
          ((p.1 : ℝ) ^ (1 + ε))⁻¹ * ((p.2 : ℝ) ^ (1 + ε))⁻¹ := hstep
    _ = (∑ a ∈ Finset.range M, ((a : ℝ) ^ (1 + ε))⁻¹) ^ 2 := by
        rw [Finset.sum_product, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only
        rw [← Finset.mul_sum]
    _ ≤ (∑' k : ℕ, ((k : ℝ) ^ (1 + ε))⁻¹) ^ 2 := by
        gcongr
        exact h1.sum_le_tsum (Finset.range M) fun k _ =>
          inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma sum_inv_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hpos : (0 : ℝ) < ((m : ℝ) + 1) / (m : ℝ) := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos hpos
    rw [inv_div, Real.log_div (by positivity) hm_pos.ne'] at h1
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [hcast]
      have h2 : (1 : ℝ) / ((m : ℝ) + 1) = 1 - (m : ℝ) / ((m : ℝ) + 1) := by
        field_simp
        ring
      linarith
    linarith

private lemma sum_inv_add_half_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤ 3 + Real.log (N : ℝ) := by
  have hsplit : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : (1 : ℝ) / ((0 : ℕ) + 1 / 2 : ℝ) = 2 := by norm_num
  rw [h0]
  have hle1 : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / ((k : ℝ) + 1 / 2) ≤
      ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hk).1
    exact one_div_le_one_div_of_le hk_pos (by linarith)
  have hle2 : ∑ k ∈ Finset.Icc 1 (N - 1), (1 : ℝ) / (k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => by positivity)
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  linarith [sum_inv_Icc_le N hN]

private lemma log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε :=
    le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 ε)) (by linarith)
  rw [Real.log_rpow hx0] at h1
  exact (le_div_iff₀ hε).mpr (by linarith)

/- ### Section 2: Van der Corput first-derivative oscillatory integral bounds -/

private lemma abs_integral_cos_le_of_deriv_antitone
    {a b : ℝ} (hab : a ≤ b) {w w' φ φ' φ'' : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hw_deriv : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw'_nonneg : ∀ t ∈ Icc a b, 0 ≤ w' t)
    (hw'_cont : ContinuousOn w' (Icc a b))
    (hφ_deriv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hφ'_pos : ∀ t ∈ Icc a b, 0 < φ' t)
    (hφ'_deriv : ∀ t ∈ Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_nonpos : ∀ t ∈ Icc a b, φ'' t ≤ 0)
    (hφ''_cont : ContinuousOn φ'' (Icc a b)) :
    |∫ t in a..b, w t * Real.cos (φ t)| ≤ 2 * w b / φ' b := by
  set g : ℝ → ℝ := fun t => w t / φ' t
  set g' : ℝ → ℝ := fun t => (w' t * φ' t - w t * φ'' t) / φ' t ^ 2
  have hg_deriv : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hw_deriv t ht).div (hφ'_deriv t ht) (hφ'_pos t ht).ne'
  have hsin_deriv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ t) * φ' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hφ_deriv t ht).sin
  have hw_cont : ContinuousOn w (Icc a b) := fun t ht =>
    (hw_deriv t ht).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun t ht =>
    (hφ'_deriv t ht).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc a b) := fun t ht =>
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Icc a b) := by
    refine ((hw'_cont.mul hφ'_cont).sub (hw_cont.mul hφ''_cont)).div (hφ'_cont.pow 2) ?_
    intro t ht
    exact pow_ne_zero 2 (hφ'_pos t ht).ne'
  have hg'_int : IntervalIntegrable g' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hg'_cont.integrableOn_Icc
  have hsin'_int : IntervalIntegrable (fun t => Real.cos (φ t) * φ' t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((Real.continuous_cos.comp_continuousOn hφ_cont).mul hφ'_cont).integrableOn_Icc
  have heq : (∫ t in a..b, w t * Real.cos (φ t)) =
      ∫ t in a..b, g t * (Real.cos (φ t) * φ' t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have hne : φ' t ≠ 0 := (hφ'_pos t ht).ne'
    dsimp only [g]
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hsin_deriv hg'_int hsin'_int]
  have hg'_nonneg : ∀ t ∈ Icc a b, 0 ≤ g' t := by
    intro t ht
    have h1 : 0 ≤ w' t * φ' t := mul_nonneg (hw'_nonneg t ht) (hφ'_pos t ht).le
    have h2 : w t * φ'' t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hw_nonneg t ht) (hφ''_nonpos t ht)
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hg_nonneg : ∀ t ∈ Icc a b, 0 ≤ g t := fun t ht =>
    div_nonneg (hw_nonneg t ht) (hφ'_pos t ht).le
  have hint_bound : |∫ t in a..b, g' t * Real.sin (φ t)| ≤ g b - g a := by
    have hftc : (∫ t in a..b, g' t) = g b - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hg'_int
    calc |∫ t in a..b, g' t * Real.sin (φ t)|
        = ‖∫ t in a..b, g' t * Real.sin (φ t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in a..b, ‖g' t * Real.sin (φ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, g' t := by
          refine intervalIntegral.integral_mono_on hab ?_ hg'_int fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
            exact (hg'_cont.mul (Real.continuous_sin.comp_continuousOn hφ_cont)).norm.integrableOn_Icc
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg'_nonneg t ht)]
            calc g' t * |Real.sin (φ t)| ≤ g' t * 1 :=
                  mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (hg'_nonneg t ht)
              _ = g' t := mul_one _
      _ = g b - g a := hftc
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hterm_b : |g b * Real.sin (φ b)| ≤ g b := by
    rw [abs_mul, abs_of_nonneg (hg_nonneg b hb_mem)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ b)) (hg_nonneg b hb_mem)
  have hterm_a : |g a * Real.sin (φ a)| ≤ g a := by
    rw [abs_mul, abs_of_nonneg (hg_nonneg a ha_mem)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ a)) (hg_nonneg a ha_mem)
  calc |g b * Real.sin (φ b) - g a * Real.sin (φ a) - ∫ t in a..b, g' t * Real.sin (φ t)|
      ≤ |g b * Real.sin (φ b) - g a * Real.sin (φ a)| + |∫ t in a..b, g' t * Real.sin (φ t)| :=
        abs_sub _ _
    _ ≤ |g b * Real.sin (φ b)| + |g a * Real.sin (φ a)| + (g b - g a) := by
        linarith [abs_sub (g b * Real.sin (φ b)) (g a * Real.sin (φ a))]
    _ ≤ g b + g a + (g b - g a) := by linarith
    _ = 2 * w b / φ' b := by dsimp only [g]; ring

private lemma abs_integral_cos_le_of_deriv_monotone
    {a b : ℝ} (hab : a ≤ b) {w w' φ φ' φ'' : ℝ → ℝ}
    (hw_nonneg : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hw_deriv : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hw'_nonneg : ∀ t ∈ Icc a b, 0 ≤ w' t)
    (hw'_cont : ContinuousOn w' (Icc a b))
    (hφ_deriv : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hφ'_pos : ∀ t ∈ Icc a b, 0 < φ' t)
    (hφ'_deriv : ∀ t ∈ Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_nonneg : ∀ t ∈ Icc a b, 0 ≤ φ'' t)
    (hφ''_cont : ContinuousOn φ'' (Icc a b)) :
    |∫ t in a..b, w t * Real.cos (φ t)| ≤ 2 * w b / φ' a := by
  set h : ℝ → ℝ := fun t => (φ' t)⁻¹
  set h' : ℝ → ℝ := fun t => -(φ'' t / φ' t ^ 2)
  set g : ℝ → ℝ := fun t => w t * h t
  set g' : ℝ → ℝ := fun t => w' t * h t + w t * h' t
  have hh_deriv : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t := by
    intro t ht
    exact ((hφ'_deriv t ht).inv (hφ'_pos t ht).ne').congr_deriv (by dsimp only [h']; ring)
  have hg_deriv : ∀ t ∈ uIcc a b, HasDerivAt g (g' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hw_deriv t ht).mul (hh_deriv t ht)
  have hsin_deriv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ t) * φ' t) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (hφ_deriv t ht).sin
  have hw_cont : ContinuousOn w (Icc a b) := fun t ht =>
    (hw_deriv t ht).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Icc a b) := fun t ht =>
    (hφ'_deriv t ht).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Icc a b) := fun t ht =>
    (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Icc a b) :=
    hφ'_cont.inv₀ fun t ht => (hφ'_pos t ht).ne'
  have hh'_cont : ContinuousOn h' (Icc a b) :=
    (hφ''_cont.div (hφ'_cont.pow 2) fun t ht => pow_ne_zero 2 (hφ'_pos t ht).ne').neg
  have hg'_cont : ContinuousOn g' (Icc a b) :=
    (hw'_cont.mul hh_cont).add (hw_cont.mul hh'_cont)
  have hg'_int : IntervalIntegrable g' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hg'_cont.integrableOn_Icc
  have hsin'_int : IntervalIntegrable (fun t => Real.cos (φ t) * φ' t) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact ((Real.continuous_cos.comp_continuousOn hφ_cont).mul hφ'_cont).integrableOn_Icc
  have heq : (∫ t in a..b, w t * Real.cos (φ t)) =
      ∫ t in a..b, g t * (Real.cos (φ t) * φ' t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have hne : φ' t ≠ 0 := (hφ'_pos t ht).ne'
    dsimp only [g, h]
    field_simp
  rw [heq, intervalIntegral.integral_mul_deriv_eq_deriv_mul hg_deriv hsin_deriv hg'_int hsin'_int]
  have hw_mono : MonotoneOn w (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hw_cont
      (fun t ht => (hw_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hw'_nonneg t (interior_subset ht))
  have hh_anti : AntitoneOn h (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hh_cont
      (fun t ht => (hh_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        dsimp only [h']
        exact neg_nonpos.mpr (div_nonneg (hφ''_nonneg t ht') (sq_nonneg _)))
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hg_nonneg : ∀ t ∈ Icc a b, 0 ≤ g t := fun t ht =>
    mul_nonneg (hw_nonneg t ht) (inv_nonneg.mpr (hφ'_pos t ht).le)
  have hint_bound :
      |∫ t in a..b, g' t * Real.sin (φ t)| ≤
        h a * (w b - w a) + w b * (h a - h b) := by
    have hdom1 : IntervalIntegrable (fun t => h a * w' t) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (continuousOn_const.mul hw'_cont).integrableOn_Icc
    have hdom2 : IntervalIntegrable (fun t => w b * (-h' t)) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (continuousOn_const.mul hh'_cont.neg).integrableOn_Icc
    have hdom_int : IntervalIntegrable (fun t => h a * w' t + w b * (-h' t)) volume a b :=
      hdom1.add hdom2
    have hftc_w : (∫ t in a..b, w' t) = w b - w a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hw_deriv t (uIcc_of_le hab ▸ ht))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hw'_cont.integrableOn_Icc)
    have hftc_h : (∫ t in a..b, -h' t) = h a - h b := by
      rw [intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hh_deriv t (uIcc_of_le hab ▸ ht))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hh'_cont.integrableOn_Icc)]
      ring
    calc |∫ t in a..b, g' t * Real.sin (φ t)|
        = ‖∫ t in a..b, g' t * Real.sin (φ t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in a..b, ‖g' t * Real.sin (φ t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ t in a..b, (h a * w' t + w b * (-h' t)) := by
          refine intervalIntegral.integral_mono_on hab ?_ hdom_int fun t ht => ?_
          · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
            exact (hg'_cont.mul (Real.continuous_sin.comp_continuousOn hφ_cont)).norm.integrableOn_Icc
          · rw [Real.norm_eq_abs, abs_mul]
            have h1 : |g' t| * |Real.sin (φ t)| ≤ |g' t| := by
              simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ t)) (abs_nonneg (g' t))
            have hh_le : h t ≤ h a := hh_anti ha_mem ht ht.1
            have hw_le : w t ≤ w b := hw_mono ht hb_mem ht.2
            have hh'_nonpos : h' t ≤ 0 := by
              dsimp only [h']
              exact neg_nonpos.mpr (div_nonneg (hφ''_nonneg t ht) (sq_nonneg _))
            have h2 : |g' t| ≤ h a * w' t + w b * (-h' t) := by
              calc |w' t * h t + w t * h' t|
                  ≤ |w' t * h t| + |w t * h' t| := abs_add_le _ _
                _ = w' t * h t + w t * (-h' t) := by
                    rw [abs_of_nonneg (mul_nonneg (hw'_nonneg t ht) (inv_nonneg.mpr (hφ'_pos t ht).le)),
                      abs_mul, abs_of_nonneg (hw_nonneg t ht), abs_of_nonpos hh'_nonpos]
                _ ≤ w' t * h a + w b * (-h' t) := by
                    gcongr
                    · exact hw'_nonneg t ht
                    · linarith
                _ = h a * w' t + w b * (-h' t) := by ring
            exact h1.trans h2
      _ = h a * (w b - w a) + w b * (h a - h b) := by
          rw [intervalIntegral.integral_add hdom1 hdom2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hftc_w, hftc_h]
  have hterm_b : |g b * Real.sin (φ b)| ≤ g b := by
    rw [abs_mul, abs_of_nonneg (hg_nonneg b hb_mem)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ b)) (hg_nonneg b hb_mem)
  have hterm_a : |g a * Real.sin (φ a)| ≤ g a := by
    rw [abs_mul, abs_of_nonneg (hg_nonneg a ha_mem)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (φ a)) (hg_nonneg a ha_mem)
  calc |g b * Real.sin (φ b) - g a * Real.sin (φ a) - ∫ t in a..b, g' t * Real.sin (φ t)|
      ≤ |g b * Real.sin (φ b) - g a * Real.sin (φ a)| + |∫ t in a..b, g' t * Real.sin (φ t)| :=
        abs_sub _ _
    _ ≤ g b + g a + (h a * (w b - w a) + w b * (h a - h b)) := by
        linarith [abs_sub (g b * Real.sin (φ b)) (g a * Real.sin (φ a))]
    _ = 2 * w b / φ' a := by dsimp only [g, h]; ring

/- ### Section 3: Fresnel integral with explicit cutoff error -/

private lemma norm_intervalIntegral_cexp_neg_mul_sq_le
    {δ A M : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hAM : A ≤ M) :
    ‖∫ u in A..M, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)‖ ≤ 1 / A := by
  set z : ℂ := (δ : ℂ) + Complex.I
  have hz_ne : z ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [z] at this
  have hz_norm : 1 ≤ ‖z‖ := by
    have him : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    simpa [z] using him
  have hexp_norm : ∀ u : ℝ, ‖Complex.exp (-z * (u : ℂ) ^ 2)‖ ≤ 1 := by
    intro u
    rw [Complex.norm_exp]
    have hre : (-z * (u : ℂ) ^ 2).re = -(δ * u ^ 2) := by
      simp [z, sq]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  set F : ℝ → ℂ := fun u => -(Complex.exp (-z * (u : ℂ) ^ 2) / (2 * z * (u : ℂ)))
  set R : ℝ → ℂ := fun u => Complex.exp (-z * (u : ℂ) ^ 2) / (2 * z * (u : ℂ) ^ 2)
  have hF_deriv : ∀ u ∈ uIcc A M,
      HasDerivAt F (Complex.exp (-z * (u : ℂ) ^ 2) + R u) u := by
    intro u hu
    rw [uIcc_of_le hAM] at hu
    have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ) ^ 2))
        (Complex.exp (-z * (u : ℂ) ^ 2) * (-z * (2 * (u : ℂ)))) u := by
      have hd1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => -z * (t : ℂ) ^ 2) (-z * (2 * (u : ℂ))) u := by
        simpa [pow_one, mul_one] using (hd1.pow 2).const_mul (-z)
      exact hd2.cexp
    have hd_den : HasDerivAt (fun t : ℝ => 2 * z * (t : ℂ)) (2 * z) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (2 * z)
    have hd_div := (hd_exp.div hd_den (mul_ne_zero (mul_ne_zero two_ne_zero hz_ne) hu_ne)).neg
    exact hd_div.congr_deriv (by
      dsimp only [R]
      field_simp [hz_ne, hu_ne]
      ring)
  have hcont_exp : ContinuousOn (fun u : ℝ => Complex.exp (-z * (u : ℂ) ^ 2)) (Icc A M) := by
    fun_prop
  have hcont_R : ContinuousOn R (Icc A M) := by
    refine hcont_exp.div ?_ ?_
    · fun_prop
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
      exact mul_ne_zero (mul_ne_zero two_ne_zero hz_ne) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu_pos.ne'))
  have hint_exp : IntervalIntegrable (fun u : ℝ => Complex.exp (-z * (u : ℂ) ^ 2)) volume A M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAM).mpr hcont_exp.integrableOn_Icc
  have hint_R : IntervalIntegrable R volume A M :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hAM).mpr hcont_R.integrableOn_Icc
  have hftc : (∫ u in A..M, (Complex.exp (-z * (u : ℂ) ^ 2) + R u)) = F M - F A :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hint_exp.add hint_R)
  have hsplit : (∫ u in A..M, Complex.exp (-z * (u : ℂ) ^ 2)) =
      (F M - F A) - ∫ u in A..M, R u := by
    rw [intervalIntegral.integral_add hint_exp hint_R] at hftc
    exact eq_sub_of_add_eq hftc
  rw [hsplit]
  have hFM : ‖F M‖ ≤ 1 / (2 * M) := by
    have hM_pos : 0 < M := lt_of_lt_of_le hA hAM
    simp only [F, norm_neg, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hM_pos]
    calc ‖Complex.exp (-z * (M : ℂ) ^ 2)‖ / (2 * ‖z‖ * M)
        ≤ 1 / (2 * 1 * M) := by
          gcongr
          · exact hexp_norm M
      _ = 1 / (2 * M) := by ring
  have hFA : ‖F A‖ ≤ 1 / (2 * A) := by
    simp only [F, norm_neg, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hA]
    calc ‖Complex.exp (-z * (A : ℂ) ^ 2)‖ / (2 * ‖z‖ * A)
        ≤ 1 / (2 * 1 * A) := by
          gcongr
          · exact hexp_norm A
      _ = 1 / (2 * A) := by ring
  have hR_bound : ‖∫ u in A..M, R u‖ ≤ 1 / (2 * A) - 1 / (2 * M) := by
    have hdom_int : IntervalIntegrable (fun u : ℝ => 1 / (2 * u ^ 2)) volume A M := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hAM]
      refine (continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) ?_).integrableOn_Icc
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
      exact ne_of_gt (by positivity : (0 : ℝ) < 2 * u ^ 2)
    have hdom_eval : (∫ u in A..M, (1 : ℝ) / (2 * u ^ 2)) = 1 / (2 * A) - 1 / (2 * M) := by
      have hd : ∀ u ∈ uIcc A M, HasDerivAt (fun t : ℝ => -(1 / (2 * t))) (1 / (2 * u ^ 2)) u := by
        intro u hu
        rw [uIcc_of_le hAM] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
        have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
          simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
        have h2 := ((hasDerivAt_const u (1 : ℝ)).div h1 (ne_of_gt (by positivity : (0 : ℝ) < 2 * u))).neg
        exact h2.congr_deriv (by
          have hu0 : u ≠ 0 := hu_pos.ne'
          field_simp [hu0]
          ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hdom_int]
      ring
    calc ‖∫ u in A..M, R u‖
        ≤ ∫ u in A..M, ‖R u‖ := intervalIntegral.norm_integral_le_integral_norm hAM
      _ ≤ ∫ u in A..M, (1 : ℝ) / (2 * u ^ 2) := by
          refine intervalIntegral.integral_mono_on hAM
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hAM).mpr hcont_R.norm.integrableOn_Icc)
            hdom_int fun u hu => ?_
          have hu_pos : 0 < u := lt_of_lt_of_le hA hu.1
          simp only [R, norm_div, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hu_pos]
          calc ‖Complex.exp (-z * (u : ℂ) ^ 2)‖ / (2 * ‖z‖ * u ^ 2)
              ≤ 1 / (2 * 1 * u ^ 2) := by
                gcongr
                · exact hexp_norm u
            _ = 1 / (2 * u ^ 2) := by ring
      _ = 1 / (2 * A) - 1 / (2 * M) := hdom_eval
  calc ‖(F M - F A) - ∫ u in A..M, R u‖
      ≤ ‖F M - F A‖ + ‖∫ u in A..M, R u‖ := norm_sub_le _ _
    _ ≤ ‖F M‖ + ‖F A‖ + (1 / (2 * A) - 1 / (2 * M)) := by
        linarith [norm_sub_le (F M) (F A)]
    _ ≤ 1 / (2 * M) + 1 / (2 * A) + (1 / (2 * A) - 1 / (2 * M)) := by linarith
    _ = 1 / A := by ring

private lemma norm_setIntegral_cexp_neg_mul_sq_Ioi_le
    {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ‖∫ u in Ioi A, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)‖ ≤ 1 / A := by
  have hint : Integrable (fun u : ℝ => Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq (by simpa using hδ)
  have htend : Tendsto
      (fun M : ℝ => ∫ u in A..M, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2))
      atTop (𝓝 (∫ u in Ioi A, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2))) :=
    intervalIntegral_tendsto_integral_Ioi A hint.integrableOn tendsto_id
  refine le_of_tendsto htend.norm ?_
  filter_upwards [eventually_ge_atTop A] with M hAM
  exact norm_intervalIntegral_cexp_neg_mul_sq_le hδ hA hAM

private lemma norm_intervalIntegral_cexp_neg_mul_sq_sub_le
    {δ A B : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hB : 0 < B) :
    ‖(∫ u in (-A)..B, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)) -
      ((Real.pi : ℂ) / ((δ : ℂ) + Complex.I)) ^ (1 / 2 : ℂ)‖ ≤ 1 / A + 1 / B := by
  set z : ℂ := (δ : ℂ) + Complex.I
  set f : ℝ → ℂ := fun u => Complex.exp (-z * (u : ℂ) ^ 2)
  have hz_re : 0 < z.re := by simpa [z] using hδ
  have hint : Integrable f := integrable_cexp_neg_mul_sq hz_re
  have hfull : (∫ u : ℝ, f u) = ((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) :=
    integral_gaussian_complex hz_re
  have hAB : -A ≤ B := by linarith
  have hsplit1 : (∫ u : ℝ, f u) = (∫ u in Iic (-A), f u) + ∫ u in Ioi (-A), f u := by
    rw [← compl_Iic]
    exact (integral_add_compl measurableSet_Iic hint).symm
  have hsplit2 : (∫ u in Ioi (-A), f u) = (∫ u in Ioc (-A) B, f u) + ∫ u in Ioi B, f u := by
    have hu : Ioi (-A) = Ioc (-A) B ∪ Ioi B := (Ioc_union_Ioi_eq_Ioi hAB).symm
    rw [hu, setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi
      hint.integrableOn hint.integrableOn]
  have hinterval : (∫ u in (-A)..B, f u) = ∫ u in Ioc (-A) B, f u :=
    intervalIntegral.integral_of_le hAB
  have hdiff : (∫ u in (-A)..B, f u) - ((Real.pi : ℂ) / z) ^ (1 / 2 : ℂ) =
      -((∫ u in Iic (-A), f u) + ∫ u in Ioi B, f u) := by
    rw [← hfull, hsplit1, hsplit2, hinterval]
    ring
  rw [hdiff, norm_neg]
  have hleft : ‖∫ u in Iic (-A), f u‖ ≤ 1 / A := by
    have hsymm : (∫ u in Iic (-A), f u) = ∫ u in Ioi A, f u := by
      have h1 : (∫ u in Iic (-A), f u) = ∫ u in Ioi A, f (-u) := by
        simp [integral_comp_neg_Ioi]
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [f]
    rw [hsymm]
    exact norm_setIntegral_cexp_neg_mul_sq_Ioi_le hδ hA
  have hright : ‖∫ u in Ioi B, f u‖ ≤ 1 / B :=
    norm_setIntegral_cexp_neg_mul_sq_Ioi_le hδ hB
  exact (norm_add_le _ _).trans (add_le_add hleft hright)

private lemma cpow_pi_div_I_half :
    ((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : (Real.pi : ℂ) / Complex.I = (Real.pi : ℂ) * Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) := by
    rw [Complex.div_I]
    have hexp : Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) = -Complex.I := by
      rw [← Complex.ofReal_neg, Complex.exp_mul_I]
      simp [Complex.cos_neg, Complex.sin_neg]
    rw [hexp]
    ring
  rw [h1]
  have hpi_c : (Real.pi : ℂ) = Complex.exp (Real.log Real.pi : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hpi]
  have hlog : Complex.log ((Real.pi : ℂ) * Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I)) =
      (Real.log Real.pi : ℂ) + (-(Real.pi / 2 : ℝ) * Complex.I) := by
    rw [hpi_c, ← Complex.exp_add]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, Complex.neg_im, Complex.neg_re]
      linarith
    · simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, Complex.neg_im, Complex.neg_re]
      linarith
  have hne : (Real.pi : ℂ) * Complex.exp (-(Real.pi / 2 : ℝ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne') (Complex.exp_ne_zero _)
  rw [Complex.cpow_def_of_ne_zero hne, hlog]
  have hsqrt : (Real.sqrt Real.pi : ℂ) = Complex.exp (((Real.log Real.pi : ℝ) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpi]
    congr 1
    ring
  rw [hsqrt, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private lemma abs_intervalIntegral_cos_sub_sq_le
    (θ : ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    |(∫ u in (-A)..B, Real.cos (θ - u ^ 2)) - Real.sqrt Real.pi * Real.cos (θ - Real.pi / 4)| ≤
      1 / A + 1 / B := by
  have hAB : -A ≤ B := by linarith
  have hlim_int : Tendsto
      (fun δ : ℝ => ∫ u in (-A)..B, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2))) := by
    have hcont_at : ContinuousAt
        (fun δ : ℝ => ∫ u in (-A)..B, Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)) (0 : ℝ) := by
      have hmeas : ∀ᶠ (δ : ℝ) in 𝓝 (0 : ℝ), AEStronglyMeasurable
          (fun u : ℝ => Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2))
          (volume.restrict (uIoc (-A) B)) :=
        Eventually.of_forall fun δ => (by fun_prop : Continuous _).aestronglyMeasurable
      have hbound : ∀ᶠ (δ : ℝ) in 𝓝 (0 : ℝ), ∀ᵐ (u : ℝ), u ∈ uIoc (-A) B →
          ‖Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)‖ ≤ Real.exp (max A B ^ 2) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with δ hδ
        refine Eventually.of_forall fun u hu => ?_
        rw [uIoc_of_le hAB] at hu
        rw [Complex.norm_exp]
        have hre : (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2).re = -(δ * u ^ 2) := by
          simp [sq]
        rw [hre]
        apply Real.exp_le_exp.mpr
        have hu_sq : u ^ 2 ≤ max A B ^ 2 := by
          have habs : |u| ≤ max A B := by
            rw [abs_le]
            exact ⟨by linarith [le_max_left A B, hu.1], le_trans hu.2 (le_max_right A B)⟩
          nlinarith [abs_nonneg u, sq_abs u]
        nlinarith [sq_nonneg u, hδ.1]
      have hlim_pt : ∀ᵐ (u : ℝ), u ∈ uIoc (-A) B →
          ContinuousAt (fun δ : ℝ => Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)) (0 : ℝ) :=
        Eventually.of_forall fun u _ =>
          (by fun_prop : Continuous fun δ : ℝ =>
            Complex.exp (-((δ : ℂ) + Complex.I) * (u : ℂ) ^ 2)).continuousAt
      have hint_bound : IntervalIntegrable (fun _ : ℝ => Real.exp (max A B ^ 2)) volume (-A) B :=
        intervalIntegrable_const
      exact intervalIntegral.continuousAt_of_dominated_interval hmeas hbound hint_bound hlim_pt
    have h0 : (∫ u in (-A)..B, Complex.exp (-(((0 : ℝ) : ℂ) + Complex.I) * (u : ℂ) ^ 2)) =
        ∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2) := by
      simp
    rw [← h0]
    exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto
      (fun δ : ℝ => ((Real.pi : ℂ) / ((δ : ℂ) + Complex.I)) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ))) := by
    have hslit : ((Real.pi : ℂ) / Complex.I) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      right
      rw [Complex.div_I]
      simp [Real.pi_pos.ne']
    have hcont1 : ContinuousAt (fun δ : ℝ => (Real.pi : ℂ) / ((δ : ℂ) + Complex.I)) (0 : ℝ) := by
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact (Complex.continuous_ofReal.continuousAt).add continuousAt_const
      · simp [Complex.I_ne_zero]
    have hcont_pow : ContinuousAt
        (fun δ : ℝ => ((Real.pi : ℂ) / ((δ : ℂ) + Complex.I)) ^ (1 / 2 : ℂ)) (0 : ℝ) := by
      refine hcont1.cpow continuousAt_const ?_
      simpa using hslit
    have h0 : (((Real.pi : ℂ) / (((0 : ℝ) : ℂ) + Complex.I)) ^ (1 / 2 : ℂ)) =
        ((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ) := by
      simp
    rw [← h0]
    exact hcont_pow.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_lim :
      ‖(∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) -
        ((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ)‖ ≤ 1 / A + 1 / B := by
    refine le_of_tendsto (hlim_int.sub hlim_rhs).norm ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact norm_intervalIntegral_cexp_neg_mul_sq_sub_le hδ hA hB
  rw [cpow_pi_div_I_half] at hnorm_lim
  have hmul_norm :
      ‖Complex.exp ((θ : ℂ) * Complex.I) *
        ((∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) -
          (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I))‖ ≤
        1 / A + 1 / B := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hnorm_lim
  have hre_eq :
      (Complex.exp ((θ : ℂ) * Complex.I) *
        ((∫ u in (-A)..B, Complex.exp (-Complex.I * (u : ℂ) ^ 2)) -
          (Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I))).re =
      (∫ u in (-A)..B, Real.cos (θ - u ^ 2)) - Real.sqrt Real.pi * Real.cos (θ - Real.pi / 4) := by
    rw [mul_sub, ← intervalIntegral.integral_const_mul, Complex.sub_re]
    congr 1
    · have hint_c : IntervalIntegrable
          (fun u : ℝ => Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-Complex.I * (u : ℂ) ^ 2))
          volume (-A) B :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint_c
      dsimp only [Complex.reCLM_apply] at hre_int
      rw [← hre_int]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← Complex.exp_add]
      have hexp_eq : (θ : ℂ) * Complex.I + -Complex.I * (u : ℂ) ^ 2 = ((θ - u ^ 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp_eq, Complex.exp_ofReal_mul_I_re]
    · have h1 : Complex.exp ((θ : ℂ) * Complex.I) *
          ((Real.sqrt Real.pi : ℂ) * Complex.exp (-(Real.pi / 4 : ℝ) * Complex.I)) =
          (Real.sqrt Real.pi : ℂ) * Complex.exp (((θ - Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
        rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
  rw [← hre_eq]
  exact (Complex.abs_re_le_norm _).trans hmul_norm

/- ### Section 4: Exact real-analytic Morse change of variables -/

private lemma analyticAt_dslope_of_analyticAt {f : ℝ → ℝ} {a x : ℝ}
    (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (dslope f a) x := by
  rcases eq_or_ne x a with rfl | hne
  · rcases hf with ⟨p, hp⟩
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have heq : dslope f a =ᶠ[𝓝 x] fun y => (f y - f a) / (y - a) := by
      filter_upwards [isOpen_ne.mem_nhds hne] with y hy
      rw [dslope_of_ne _ hy, slope_def_field]
    have hana : AnalyticAt ℝ (fun y => (f y - f a) / (y - a)) x :=
      (hf.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)
    exact hana.congr heq.symm

private lemma analyticAt_rpow_const_of_pos {f : ℝ → ℝ} {x c : ℝ}
    (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun y => f y ^ c) x := by
  have hana : AnalyticAt ℝ (fun y => Real.exp (c * Real.log (f y))) x :=
    (analyticAt_const.mul (hf.log hpos)).rexp'
  have heq : (fun y => Real.exp (c * Real.log (f y))) =ᶠ[𝓝 x] fun y => f y ^ c := by
    filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hpos)] with y hy
    rw [Real.rpow_def_of_pos hy, mul_comm]
  exact hana.congr heq

private lemma analyticAt_sqrt_of_pos {f : ℝ → ℝ} {x : ℝ}
    (hf : AnalyticAt ℝ f x) (hpos : 0 < f x) :
    AnalyticAt ℝ (fun y => Real.sqrt (f y)) x := by
  have h := analyticAt_rpow_const_of_pos (c := (1 : ℝ) / 2) hf hpos
  exact h.congr (Eventually.of_forall fun y => (Real.sqrt_eq_rpow (f y)).symm)

private noncomputable def morseG (s : ℝ) : ℝ :=
  2 * (1 - s + s * Real.log s)

private noncomputable def morseB (s : ℝ) : ℝ :=
  dslope Real.log 1 s

private noncomputable def morseA (s : ℝ) : ℝ :=
  dslope (dslope morseG 1) 1 s

private noncomputable def morseV (s : ℝ) : ℝ :=
  (s - 1) * Real.sqrt (morseA s)

private noncomputable def morseQ (ε s : ℝ) : ℝ :=
  dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1 s / (2 * morseB s)

private lemma morseG_one : morseG 1 = 0 := by
  simp [morseG]

private lemma hasDerivAt_morseG {s : ℝ} (hs : 0 < s) :
    HasDerivAt morseG (2 * Real.log s) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) s :=
    (hasDerivAt_id s).const_sub (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log s + s * s⁻¹) s :=
    (hasDerivAt_id s).mul (Real.hasDerivAt_log hs.ne')
  have h3 := (h1.add h2).const_mul (2 : ℝ)
  exact h3.congr_deriv (by
    have hs0 : s ≠ 0 := hs.ne'
    field_simp [hs0]
    ring)

private lemma analyticAt_morseG {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ morseG s := by
  unfold morseG
  exact analyticAt_const.mul
    ((analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul (analyticAt_id.log hs)))

private lemma morseG_pos_of_ne_one {s : ℝ} (hs : 0 < s) (hne : s ≠ 1) : 0 < morseG s := by
  have h1 : Real.log s⁻¹ < s⁻¹ - 1 := by
    have hinv : s⁻¹ ≠ 1 := by
      intro h
      exact hne (inv_eq_one.mp h)
    exact Real.log_lt_sub_one_of_pos (inv_pos.mpr hs) hinv
  rw [Real.log_inv] at h1
  have h2 : 0 < 1 - s + s * Real.log s := by
    have hmul := mul_lt_mul_of_pos_left h1 hs
    have hinv_mul : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    nlinarith
  dsimp only [morseG]
  linarith

private lemma morseG_ge_half_sq {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    (s - 1) ^ 2 / 2 ≤ morseG s := by
  set h : ℝ → ℝ := fun t => morseG t - (t - 1) ^ 2 / 2
  set h' : ℝ → ℝ := fun t => 2 * Real.log t - (t - 1)
  have hh_deriv : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt h (h' t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hd1 := hasDerivAt_morseG ht0
    have hd2 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2 / 2) (t - 1) t := by
      have ha : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      exact ((ha.pow 2).div_const 2).congr_deriv (by ring)
    exact hd1.sub hd2
  have hh'_deriv : ∀ t ∈ Icc (1 : ℝ) 2, HasDerivAt h' (2 / t - 1) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hd1 : HasDerivAt (fun u : ℝ => 2 * Real.log u) (2 * t⁻¹) t :=
      (Real.hasDerivAt_log ht0.ne').const_mul 2
    have hd2 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hh'_cont : ContinuousOn h' (Icc 1 2) := fun t ht =>
    (hh'_deriv t ht).continuousAt.continuousWithinAt
  have hh'_mono : MonotoneOn h' (Icc 1 2) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 2) hh'_cont
      (fun t ht => (hh'_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht'.1
        rw [sub_nonneg, le_div_iff₀ ht0]
        linarith [ht'.2])
  have hh'_nonneg : ∀ t ∈ Icc (1 : ℝ) 2, 0 ≤ h' t := by
    intro t ht
    have h1_val : h' 1 = 0 := by simp [h']
    rw [← h1_val]
    exact hh'_mono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hh_cont : ContinuousOn h (Icc 1 2) := fun t ht =>
    (hh_deriv t ht).continuousAt.continuousWithinAt
  have hh_mono : MonotoneOn h (Icc 1 2) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 2) hh_cont
      (fun t ht => (hh_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hh'_nonneg t (interior_subset ht))
  have h1_val : h 1 = 0 := by simp [h, morseG]
  have hge : 0 ≤ h s := by
    rw [← h1_val]
    exact hh_mono ⟨le_rfl, by norm_num⟩ ⟨hs1, hs2⟩ hs1
  dsimp only [h] at hge
  linarith

private lemma morseG_half_gt : (1 : ℝ) / 4 < morseG (1 / 2) := by
  have heq : morseG (1 / 2) = 1 - Real.log 2 := by
    dsimp only [morseG]
    rw [one_div, Real.log_inv]
    ring
  rw [heq]
  have hlog2 := Real.log_two_lt_d9
  linarith

private lemma analyticAt_morseB {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ morseB s :=
  analyticAt_dslope_of_analyticAt (analyticAt_id.log hs)

private lemma sub_one_mul_morseB (s : ℝ) : (s - 1) * morseB s = Real.log s := by
  have h := sub_smul_dslope Real.log 1 s
  simpa [morseB, smul_eq_mul] using h

private lemma morseB_pos {s : ℝ} (hs : 0 < s) : 0 < morseB s := by
  rcases eq_or_ne s 1 with rfl | hne
  · simp only [morseB, dslope_same]
    have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    rw [hd.deriv]
    exact zero_lt_one
  · rw [morseB, dslope_of_ne _ hne, slope_def_field, Real.log_one, sub_zero]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact div_pos_of_neg_of_neg (Real.log_neg hs hlt) (sub_neg.mpr hlt)
    · exact div_pos (Real.log_pos hgt) (sub_pos.mpr hgt)

private lemma analyticAt_morseA {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ morseA s :=
  analyticAt_dslope_of_analyticAt (analyticAt_dslope_of_analyticAt (analyticAt_morseG hs))

private lemma sq_sub_one_mul_morseA (s : ℝ) : (s - 1) ^ 2 * morseA s = morseG s := by
  have h1 : (s - 1) * dslope morseG 1 s = morseG s := by
    have h := sub_smul_dslope morseG 1 s
    rw [smul_eq_mul, morseG_one, sub_zero] at h
    exact h
  have hd1 : dslope morseG 1 1 = 0 := by
    rw [dslope_same, (hasDerivAt_morseG zero_lt_one).deriv, Real.log_one, mul_zero]
  have h2 : (s - 1) * morseA s = dslope morseG 1 s := by
    have h := sub_smul_dslope (dslope morseG 1) 1 s
    rw [smul_eq_mul, hd1, sub_zero] at h
    exact h
  calc (s - 1) ^ 2 * morseA s = (s - 1) * ((s - 1) * morseA s) := by ring
    _ = (s - 1) * dslope morseG 1 s := by rw [h2]
    _ = morseG s := h1

private lemma morseA_one : morseA 1 = 1 := by
  set h : ℝ → ℝ := dslope morseG 1
  have hh_ana : ∀ s : ℝ, 0 < s → AnalyticAt ℝ h s := fun s hs =>
    analyticAt_dslope_of_analyticAt (analyticAt_morseG hs)
  have hmul_eq : ∀ s : ℝ, morseG s = (s - 1) * h s := fun s => by
    simpa [h, smul_eq_mul, morseG_one] using (sub_smul_dslope morseG 1 s).symm
  have hlog_eq : ∀ s : ℝ, 0 < s → 2 * Real.log s = h s + (s - 1) * deriv h s := by
    intro s hs
    have hd1 : HasDerivAt morseG (2 * Real.log s) s := hasDerivAt_morseG hs
    have hd2 : HasDerivAt (fun t => (t - 1) * h t) (1 * h s + (s - 1) * deriv h s) s :=
      ((hasDerivAt_id s).sub_const 1).mul (hh_ana s hs).differentiableAt.hasDerivAt
    have hd2' : HasDerivAt morseG (h s + (s - 1) * deriv h s) s := by
      have : (fun t => (t - 1) * h t) = morseG := funext fun t => (hmul_eq t).symm
      rw [this] at hd2
      simpa using hd2
    exact hd1.unique hd2'
  have hev : (fun s => 2 * Real.log s) =ᶠ[𝓝 (1 : ℝ)] fun s => h s + (s - 1) * deriv h s := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    exact hlog_eq s hs
  have hd_lhs : HasDerivAt (fun s => 2 * Real.log s) 2 1 := by
    simpa using (Real.hasDerivAt_log one_ne_zero).const_mul (2 : ℝ)
  have hd_rhs : HasDerivAt (fun s => h s + (s - 1) * deriv h s) (2 * deriv h 1) 1 := by
    have hdh : HasDerivAt h (deriv h 1) 1 := (hh_ana 1 zero_lt_one).differentiableAt.hasDerivAt
    have hdh' : HasDerivAt (deriv h) (deriv (deriv h) 1) 1 :=
      (hh_ana 1 zero_lt_one).deriv.differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun s => (s - 1) * deriv h s)
        (1 * deriv h 1 + (1 - 1) * deriv (deriv h) 1) 1 :=
      ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul hdh'
    exact (hdh.add hprod).congr_deriv (by ring)
  have h2eq : 2 = 2 * deriv h 1 := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hmA : morseA 1 = deriv h 1 := dslope_same h 1
  linarith

private lemma morseA_pos {s : ℝ} (hs : 0 < s) : 0 < morseA s := by
  rcases eq_or_ne s 1 with rfl | hne
  · rw [morseA_one]; exact zero_lt_one
  · have hmul : (s - 1) ^ 2 * morseA s = morseG s := sq_sub_one_mul_morseA s
    have hsq : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hg : 0 < morseG s := morseG_pos_of_ne_one hs hne
    nlinarith

private lemma analyticAt_morseV {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ morseV s :=
  (analyticAt_id.sub analyticAt_const).mul
    (analyticAt_sqrt_of_pos (analyticAt_morseA hs) (morseA_pos hs))

private lemma morseV_sq {s : ℝ} (hs : 0 < s) : morseV s ^ 2 = morseG s := by
  dsimp only [morseV]
  rw [mul_pow, Real.sq_sqrt (morseA_pos hs).le]
  exact sq_sub_one_mul_morseA s

private lemma deriv_morseV_one : deriv morseV 1 = 1 := by
  have hsqrt_diff : DifferentiableAt ℝ (fun t => Real.sqrt (morseA t)) 1 :=
    (analyticAt_sqrt_of_pos (analyticAt_morseA zero_lt_one) (morseA_pos zero_lt_one)).differentiableAt
  have hd : HasDerivAt morseV (1 * Real.sqrt (morseA 1) + (1 - 1) * deriv (fun t => Real.sqrt (morseA t)) 1) 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).mul hsqrt_diff.hasDerivAt
  rw [hd.deriv, morseA_one]
  simp

private lemma morseV_half_lt : morseV (1 / 2) < -(1 / 2 : ℝ) := by
  have hposA : 0 < Real.sqrt (morseA (1 / 2)) :=
    Real.sqrt_pos.mpr (morseA_pos (by norm_num))
  have hneg : morseV (1 / 2) < 0 := by
    dsimp only [morseV]
    nlinarith
  have hsq : (1 / 4 : ℝ) < morseV (1 / 2) ^ 2 := by
    rw [morseV_sq (by norm_num)]
    exact morseG_half_gt
  nlinarith

private lemma morseV_ge_of_Ioc {s : ℝ} (hs1 : 1 < s) (hs2 : s ≤ 2) :
    (s - 1) / Real.sqrt 2 ≤ morseV s := by
  have hs0 : 0 < s := by linarith
  have hpos : 0 < morseV s := by
    dsimp only [morseV]
    exact mul_pos (sub_pos.mpr hs1) (Real.sqrt_pos.mpr (morseA_pos hs0))
  have hsq : ((s - 1) / Real.sqrt 2) ^ 2 ≤ morseV s ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), morseV_sq hs0]
    exact morseG_ge_half_sq hs1.le hs2
  have hnonneg : 0 ≤ (s - 1) / Real.sqrt 2 := by positivity
  nlinarith

private lemma analyticAt_morseQ {ε s : ℝ} (hs : 0 < s) : AnalyticAt ℝ (morseQ ε) s := by
  have hf : AnalyticAt ℝ (fun u => u ^ (2 * ε) - deriv morseV u) s :=
    (analyticAt_rpow_const_of_pos analyticAt_id hs).sub (analyticAt_morseV hs).deriv
  have hnum : AnalyticAt ℝ (dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1) s :=
    analyticAt_dslope_of_analyticAt hf
  have hden : AnalyticAt ℝ (fun u => 2 * morseB u) s :=
    analyticAt_const.mul (analyticAt_morseB hs)
  exact hnum.div hden (mul_ne_zero two_ne_zero (morseB_pos hs).ne')

private lemma morseQ_mul_two_log {ε s : ℝ} (hs : 0 < s) :
    morseQ ε s * (2 * Real.log s) = s ^ (2 * ε) - deriv morseV s := by
  dsimp only [morseQ]
  rw [← sub_one_mul_morseB s]
  have hB0 : morseB s ≠ 0 := (morseB_pos hs).ne'
  have hsimp :
      dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1 s / (2 * morseB s) *
        (2 * ((s - 1) * morseB s)) =
      (s - 1) * dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1 s := by
    field_simp [hB0]
  rw [hsimp]
  have hds := sub_smul_dslope (fun u => u ^ (2 * ε) - deriv morseV u) 1 s
  rw [smul_eq_mul, Real.one_rpow, deriv_morseV_one, sub_self, sub_zero] at hds
  exact hds

private lemma exists_morseQ_bound (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Icc ((1 : ℝ) / 2) 2, |morseQ ε s| ≤ C ∧ |deriv (morseQ ε) s| ≤ C := by
  have hcontQ : ContinuousOn (morseQ ε) (Icc (1 / 2) 2) := fun s hs =>
    (analyticAt_morseQ (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hcontQ' : ContinuousOn (deriv (morseQ ε)) (Icc (1 / 2) 2) := fun s hs =>
    (analyticAt_morseQ (by linarith [hs.1])).deriv.continuousAt.continuousWithinAt
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontQ
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontQ'
  refine ⟨max 0 (max C1 C2), le_max_left _ _, fun s hs => ?_⟩
  have h1 : |morseQ ε s| ≤ C1 := by simpa [Real.norm_eq_abs] using hC1 s hs
  have h2 : |deriv (morseQ ε) s| ≤ C2 := by simpa [Real.norm_eq_abs] using hC2 s hs
  exact ⟨h1.trans ((le_max_left C1 C2).trans (le_max_right _ _)),
    h2.trans ((le_max_right C1 C2).trans (le_max_right _ _))⟩

/- ### Section 5: Oscillatory integral bounds and stationary-phase evaluation -/

private noncomputable def oscPhase (n : ℕ) (x t : ℝ) : ℝ :=
  t * Real.log (4 * Real.pi ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)

private noncomputable def oscWeight (ε t : ℝ) : ℝ :=
  (t / (2 * Real.pi)) ^ (2 * ε)

private noncomputable def oscInt (ε : ℝ) (n : ℕ) (x T : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..T, oscWeight ε t * Real.cos (oscPhase n x t)

private lemma oscPhase_eq {n : ℕ} {x t : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (ht : 0 < t) :
    oscPhase n x t =
      2 * t * (1 + Real.log (2 * Real.pi * Real.sqrt ((n : ℝ) * x) / t)) := by
  set tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htn_pos : 0 < tn := by positivity
  have htn_sq : tn ^ 2 = 4 * Real.pi ^ 2 * ((n : ℝ) * x) := by
    dsimp only [tn]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) * x)]
    ring
  have harg :
      4 * Real.pi ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2 = (Real.exp 1 * (tn / t)) ^ 2 := by
    rw [mul_pow, div_pow, ← Real.exp_nat_mul, htn_sq]
    norm_num
    ring
  dsimp only [oscPhase]
  rw [harg, Real.log_pow, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  push_cast
  ring

private lemma oscPhase_comp_mul {n : ℕ} {x s : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (hs : 0 < s) :
    oscPhase n x (2 * Real.pi * Real.sqrt ((n : ℝ) * x) * s) =
      2 * (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) -
        (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) * morseG s := by
  set tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htn_pos : 0 < tn := by positivity
  rw [oscPhase_eq hn hx (mul_pos htn_pos hs)]
  have hdiv : tn / (tn * s) = s⁻¹ := by
    field_simp [htn_pos.ne', hs.ne']
  rw [hdiv, Real.log_inv]
  dsimp only [morseG]
  ring

private lemma oscWeight_comp_mul {ε : ℝ} {n : ℕ} {x s : ℝ}
    (hn : 1 ≤ n) (hx : 0 < x) (hs : 0 < s) :
    oscWeight ε (2 * Real.pi * Real.sqrt ((n : ℝ) * x) * s) =
      ((n : ℝ) * x) ^ ε * s ^ (2 * ε) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  dsimp only [oscWeight]
  have harg : 2 * Real.pi * Real.sqrt ((n : ℝ) * x) * s / (2 * Real.pi) =
      Real.sqrt ((n : ℝ) * x) * s := by
    field_simp [hpi]
  rw [harg, Real.mul_rpow (Real.sqrt_nonneg _) hs.le, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) * x)]
  congr 2
  ring

private lemma hasDerivAt_oscPhase {n : ℕ} {x t : ℝ} (hn : 1 ≤ n) (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (oscPhase n x) (2 * Real.log (2 * Real.pi * Real.sqrt ((n : ℝ) * x) / t)) t := by
  set tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have htn_pos : 0 < tn := by positivity
  have hev : oscPhase n x =ᶠ[𝓝 t] fun s => 2 * s * (1 + Real.log tn - Real.log s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [oscPhase_eq hn hx hs, Real.log_div htn_pos.ne' hs.ne']
    ring
  have hd1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hd2 : HasDerivAt (fun s : ℝ => 1 + Real.log tn - Real.log s) (-t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_sub (1 + Real.log tn)
  have hprod := hd1.mul hd2
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Real.log_div htn_pos.ne' ht.ne']
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0]
  ring

private lemma hasDerivAt_oscPhase_deriv {tn t : ℝ} (htn : 0 < tn) (ht : 0 < t) :
    HasDerivAt (fun s => 2 * Real.log (tn / s)) (-(2 / t)) t := by
  have hev : (fun s => 2 * Real.log (tn / s)) =ᶠ[𝓝 t] fun s => 2 * (Real.log tn - Real.log s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [Real.log_div htn.ne' hs.ne']
  have hd : HasDerivAt (fun s => 2 * (Real.log tn - Real.log s)) (2 * (-t⁻¹)) t :=
    ((Real.hasDerivAt_log ht.ne').const_sub (Real.log tn)).const_mul 2
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_oscWeight {ε t : ℝ} (ht : 0 < t) :
    HasDerivAt (oscWeight ε)
      ((2 * ε) * (t / (2 * Real.pi)) ^ (2 * ε - 1) * (1 / (2 * Real.pi))) t := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiv : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
  have hpos : 0 < t / (2 * Real.pi) := div_pos ht hpi
  have hrpow := hdiv.rpow_const (Or.inl hpos.ne') (p := 2 * ε)
  exact hrpow.congr_deriv (by ring)

private lemma floor_sqrt_ge_four {x : ℝ} (hx : 16 ≤ x) : 4 ≤ ⌊Real.sqrt x⌋₊ := by
  rw [Nat.le_floor_iff (Real.sqrt_nonneg x)]
  have h4 : ((4 : ℕ) : ℝ) = Real.sqrt 16 := by norm_num
  rw [h4]
  exact Real.sqrt_le_sqrt hx

private lemma abs_oscInt_le_of_gt {ε x : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x)
    (hn : ⌊Real.sqrt x⌋₊ + 1 ≤ n) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    |oscInt ε n x T| ≤
      2 * (T / (2 * Real.pi)) ^ (2 * ε) / Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := by
  intro N T
  have hx0 : 0 < x := by linarith
  have hN_ge : 4 ≤ N := floor_sqrt_ge_four hx
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hT_gt : 1 ≤ T := by
    dsimp only [T]
    have h1 : (1 : ℝ) ≤ Real.sqrt (((N : ℝ) + 1 / 2) * x) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      nlinarith
    nlinarith [Real.pi_gt_three]
  have hn1 : 1 ≤ n := by omega
  set tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
  have htn_pos : 0 < tn := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  have hT_lt_tn : T < tn := by
    dsimp only [T, tn]
    have hlt : ((N : ℝ) + 1 / 2) * x < (n : ℝ) * x := by
      have hn' : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) hlt) (by positivity)
  have hbound := abs_integral_cos_le_of_deriv_antitone hT_gt
    (w := oscWeight ε)
    (w' := fun t => (2 * ε) * (t / (2 * Real.pi)) ^ (2 * ε - 1) * (1 / (2 * Real.pi)))
    (φ := oscPhase n x)
    (φ' := fun t => 2 * Real.log (tn / t))
    (φ'' := fun t => -(2 / t))
    (fun t ht => Real.rpow_nonneg (div_nonneg (by linarith [ht.1]) (by positivity)) _)
    (fun t ht => hasDerivAt_oscWeight (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : 0 ≤ (t / (2 * Real.pi)) ^ (2 * ε - 1) :=
        Real.rpow_nonneg (div_nonneg ht0.le (by positivity)) _
      positivity)
    (by
      refine ((continuousOn_const.mul ?_).mul continuousOn_const)
      refine (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht => Or.inl ?_
      have ht0 : 0 < t := by linarith [ht.1]
      exact (div_pos ht0 (by positivity)).ne')
    (fun t ht => hasDerivAt_oscPhase hn1 hx0 (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hgt1 : 1 < tn / t := (one_lt_div ht0).mpr (lt_of_le_of_lt ht.2 hT_lt_tn)
      exact mul_pos two_pos (Real.log_pos hgt1))
    (fun t ht => hasDerivAt_oscPhase_deriv htn_pos (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      exact neg_nonpos.mpr (by positivity))
    ((continuousOn_const (c := (2 : ℝ)).div continuousOn_id
      fun (t : ℝ) ht => (by linarith [ht.1] : t ≠ 0)).neg)
  have hlog_eq : 2 * Real.log (tn / T) = Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := by
    have hT0 : 0 < T := by linarith
    have hsq : (tn / T) ^ 2 = (n : ℝ) / ((N : ℝ) + 1 / 2) := by
      dsimp only [tn, T]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hdiv : 2 * Real.pi * Real.sqrt ((n : ℝ) * x) /
          (2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)) =
          Real.sqrt ((n : ℝ) * x) / Real.sqrt (((N : ℝ) + 1 / 2) * x) := by
        field_simp [hpi]
      rw [hdiv, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hx0.ne']
    rw [← hsq, Real.log_pow]
    push_cast
    ring
  simpa only [oscInt, oscWeight, hlog_eq] using hbound

private lemma abs_oscInt_le_far_tail {ε x : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x)
    (hn : 2 * ⌊Real.sqrt x⌋₊ + 1 ≤ n) :
    |oscInt ε n x (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x))| ≤
      (2 / Real.log 2) *
        (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) / (2 * Real.pi)) ^ (2 * ε) := by
  set N : ℕ := ⌊Real.sqrt x⌋₊
  set T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
  have hgt : N + 1 ≤ n := by omega
  have hb := abs_oscInt_le_of_gt hε hx hgt
  dsimp only at hb
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hge2 : (2 : ℝ) ≤ (n : ℝ) / ((N : ℝ) + 1 / 2) := by
    rw [le_div_iff₀ hN_pos]
    have hn' : (2 * N + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) :=
    Real.log_le_log (by norm_num) hge2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hw_nonneg : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
    Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
  calc |oscInt ε n x T|
      ≤ 2 * (T / (2 * Real.pi)) ^ (2 * ε) / Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := hb
    _ ≤ 2 * (T / (2 * Real.pi)) ^ (2 * ε) / Real.log 2 := by gcongr
    _ = (2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε) := by ring

private lemma abs_oscInt_le_near_tail {ε x : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x)
    (hn : ⌊Real.sqrt x⌋₊ + 1 ≤ n) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    |oscInt ε n x T| ≤
      2 * (T / (2 * Real.pi)) ^ (2 * ε) * (n : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) := by
  intro N T
  have hb := abs_oscInt_le_of_gt hε hx hn
  dsimp only at hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 / 2 := by positivity
  have hdiff_pos : 0 < (n : ℝ) - ((N : ℝ) + 1 / 2) := by
    have hn' : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_ge : ((n : ℝ) - ((N : ℝ) + 1 / 2)) / (n : ℝ) ≤
      Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn_pos hN_pos)
    rw [inv_div] at h1
    have h2 : ((n : ℝ) - ((N : ℝ) + 1 / 2)) / (n : ℝ) = 1 - ((N : ℝ) + 1 / 2) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    linarith
  have hw_nonneg : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
    Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
  calc |oscInt ε n x T|
      ≤ 2 * (T / (2 * Real.pi)) ^ (2 * ε) / Real.log ((n : ℝ) / ((N : ℝ) + 1 / 2)) := hb
    _ ≤ 2 * (T / (2 * Real.pi)) ^ (2 * ε) / (((n : ℝ) - ((N : ℝ) + 1 / 2)) / (n : ℝ)) := by
        gcongr
    _ = 2 * (T / (2 * Real.pi)) ^ (2 * ε) * (n : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) := by
        field_simp [hn_pos.ne', hdiff_pos.ne']

private lemma abs_oscInt_left_tail {ε x : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x) (hn1 : 1 ≤ n) :
    let tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
    |∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)| ≤
      2 * ((n : ℝ) * x) ^ ε := by
  intro tn
  have hx0 : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have htn_ge : 2 ≤ tn := by
    dsimp only [tn]
    have hsq : (4 : ℝ) ≤ Real.sqrt ((n : ℝ) * x) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    nlinarith [Real.pi_gt_three]
  have htn_pos : 0 < tn := by linarith
  have hhalf_ge : (1 : ℝ) ≤ tn / 2 := by linarith
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hb := abs_integral_cos_le_of_deriv_antitone hhalf_ge
    (w := oscWeight ε)
    (w' := fun t => (2 * ε) * (t / (2 * Real.pi)) ^ (2 * ε - 1) * (1 / (2 * Real.pi)))
    (φ := oscPhase n x)
    (φ' := fun t => 2 * Real.log (tn / t))
    (φ'' := fun t => -(2 / t))
    (fun t ht => Real.rpow_nonneg (div_nonneg (by linarith [ht.1]) (by positivity)) _)
    (fun t ht => hasDerivAt_oscWeight (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : 0 ≤ (t / (2 * Real.pi)) ^ (2 * ε - 1) :=
        Real.rpow_nonneg (div_nonneg ht0.le (by positivity)) _
      positivity)
    (by
      refine ((continuousOn_const.mul ?_).mul continuousOn_const)
      refine (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht => Or.inl ?_
      have ht0 : 0 < t := by linarith [ht.1]
      exact (div_pos ht0 (by positivity)).ne')
    (fun t ht => hasDerivAt_oscPhase hn1 hx0 (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have hgt1 : 1 < tn / t := (one_lt_div ht0).mpr (by linarith [ht.2])
      exact mul_pos two_pos (Real.log_pos hgt1))
    (fun t ht => hasDerivAt_oscPhase_deriv htn_pos (by linarith [ht.1]))
    (fun t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      exact neg_nonpos.mpr (by positivity))
    ((continuousOn_const (c := (2 : ℝ)).div continuousOn_id
      fun (t : ℝ) ht => (by linarith [ht.1] : t ≠ 0)).neg)
  have hdiv2 : tn / (tn / 2) = 2 := by field_simp [htn_pos.ne']
  have hw_le : oscWeight ε (tn / 2) ≤ ((n : ℝ) * x) ^ ε := by
    have h1 : oscWeight ε (tn / 2) = oscWeight ε (tn * (1 / 2)) := by ring_nf
    rw [h1, oscWeight_comp_mul hn1 hx0 (by norm_num)]
    have hpow : ((1 : ℝ) / 2) ^ (2 * ε) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hnx : 0 ≤ ((n : ℝ) * x) ^ ε := Real.rpow_nonneg (by positivity) _
    nlinarith
  rw [hdiv2] at hb
  calc |∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)|
      ≤ 2 * oscWeight ε (tn / 2) / (2 * Real.log 2) := hb
    _ = oscWeight ε (tn / 2) / Real.log 2 := by ring
    _ ≤ ((n : ℝ) * x) ^ ε / (1 / 2) := by gcongr
    _ = 2 * ((n : ℝ) * x) ^ ε := by ring

private lemma abs_oscInt_right_tail {ε x T : ℝ} {n : ℕ} (hε : 0 < ε) (hx : 16 ≤ x) (hn1 : 1 ≤ n)
    (hT_gt : 2 * Real.pi * Real.sqrt ((n : ℝ) * x) < T) :
    let tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
    let sPlus : ℝ := min 2 (T / tn)
    |∫ t in (tn * sPlus)..T, oscWeight ε t * Real.cos (oscPhase n x t)| ≤
      2 * (T / (2 * Real.pi)) ^ (2 * ε) := by
  intro tn sPlus
  have hx0 : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have htn_pos : 0 < tn := by dsimp only [tn]; positivity
  have hT_pos : 0 < T := lt_trans htn_pos hT_gt
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  by_cases hbn2 : T / tn ≤ 2
  · have hs_eq : sPlus = T / tn := min_eq_right hbn2
    have hT_eq : tn * sPlus = T := by rw [hs_eq]; exact mul_div_cancel₀ T htn_pos.ne'
    rw [hT_eq, intervalIntegral.integral_same, abs_zero]
    have hw_nn : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
      Real.rpow_nonneg (div_nonneg hT_pos.le (by positivity)) _
    linarith
  · push Not at hbn2
    have hs_eq : sPlus = 2 := min_eq_left hbn2.le
    rw [hs_eq]
    have h2tn_le_T : tn * 2 ≤ T := by
      calc tn * 2 ≤ tn * (T / tn) := mul_le_mul_of_nonneg_left hbn2.le htn_pos.le
        _ = T := mul_div_cancel₀ T htn_pos.ne'
    have hneg_eq :
        (∫ t in (tn * 2)..T, oscWeight ε t * Real.cos (oscPhase n x t)) =
          ∫ t in (tn * 2)..T, oscWeight ε t * Real.cos (-oscPhase n x t) :=
      intervalIntegral.integral_congr fun t _ => by rw [Real.cos_neg]
    rw [hneg_eq]
    have hb := abs_integral_cos_le_of_deriv_monotone h2tn_le_T
      (w := oscWeight ε)
      (w' := fun t => (2 * ε) * (t / (2 * Real.pi)) ^ (2 * ε - 1) * (1 / (2 * Real.pi)))
      (φ := fun t => -oscPhase n x t)
      (φ' := fun t => 2 * Real.log (t / tn))
      (φ'' := fun t => 2 / t)
      (fun t ht => Real.rpow_nonneg (div_nonneg (by linarith [ht.1]) (by positivity)) _)
      (fun t ht => hasDerivAt_oscWeight (by linarith [ht.1]))
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have h1 : 0 ≤ (t / (2 * Real.pi)) ^ (2 * ε - 1) :=
          Real.rpow_nonneg (div_nonneg ht0.le (by positivity)) _
        positivity)
      (by
        refine ((continuousOn_const.mul ?_).mul continuousOn_const)
        refine (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht => Or.inl ?_
        have ht0 : 0 < t := by linarith [ht.1]
        exact (div_pos ht0 (by positivity)).ne')
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        exact (hasDerivAt_oscPhase hn1 hx0 ht0).neg.congr_deriv (by
          rw [Real.log_div htn_pos.ne' ht0.ne', Real.log_div ht0.ne' htn_pos.ne']
          ring))
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hgt1 : 1 < t / tn := (one_lt_div htn_pos).mpr (by linarith [ht.1])
        exact mul_pos two_pos (Real.log_pos hgt1))
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hev : (fun s => 2 * Real.log (s / tn)) =ᶠ[𝓝 t]
            fun s => 2 * (Real.log s - Real.log tn) := by
          filter_upwards [Ioi_mem_nhds ht0] with s hs
          rw [Real.log_div hs.ne' htn_pos.ne']
        have hd : HasDerivAt (fun s => 2 * (Real.log s - Real.log tn)) (2 * t⁻¹) t :=
          ((Real.hasDerivAt_log ht0.ne').sub_const (Real.log tn)).const_mul 2
        exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring))
      (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        positivity)
      (continuousOn_const (c := (2 : ℝ)).div continuousOn_id
        fun (t : ℝ) ht => (by linarith [ht.1] : t ≠ 0))
    have hdiv2 : tn * 2 / tn = 2 := by field_simp [htn_pos.ne']
    rw [hdiv2] at hb
    have hw_nn : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
      Real.rpow_nonneg (div_nonneg hT_pos.le (by positivity)) _
    calc |∫ t in (tn * 2)..T, oscWeight ε t * Real.cos (-oscPhase n x t)|
        ≤ 2 * oscWeight ε T / (2 * Real.log 2) := hb
      _ = (T / (2 * Real.pi)) ^ (2 * ε) / Real.log 2 := by dsimp only [oscWeight]; ring
      _ ≤ (T / (2 * Real.pi)) ^ (2 * ε) / (1 / 2) := by gcongr
      _ = 2 * (T / (2 * Real.pi)) ^ (2 * ε) := by ring

private lemma abs_morse_ibp_remainder {ε C tn sPlus : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hC : ∀ s ∈ Icc ((1 : ℝ) / 2) 2, |morseQ ε s| ≤ C ∧ |deriv (morseQ ε) s| ≤ C)
    (htn_pos : 0 < tn) (hs1 : 1 < sPlus) (hs2 : sPlus ≤ 2) :
    |tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
      morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))| ≤
      7 / 2 * C := by
  have hle : (1 : ℝ) / 2 ≤ sPlus := by linarith
  set F : ℝ → ℝ := fun s => -(Real.sin (2 * tn - tn * morseG s) / tn)
  have hF_deriv : ∀ s ∈ uIcc ((1 : ℝ) / 2) sPlus,
      HasDerivAt F (2 * Real.log s * Real.cos (2 * tn - tn * morseG s)) s := by
    intro s hs
    rw [uIcc_of_le hle] at hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hd1 : HasDerivAt (fun u => 2 * tn - tn * morseG u) (-(tn * (2 * Real.log s))) s :=
      ((hasDerivAt_morseG hs0).const_mul tn).const_sub (2 * tn)
    have hd2 := ((hd1.sin).div_const tn).neg
    exact hd2.congr_deriv (by field_simp [htn_pos.ne'])
  have hQ_deriv : ∀ s ∈ uIcc ((1 : ℝ) / 2) sPlus,
      HasDerivAt (morseQ ε) (deriv (morseQ ε) s) s := by
    intro s hs
    rw [uIcc_of_le hle] at hs
    exact (analyticAt_morseQ (by linarith [hs.1])).differentiableAt.hasDerivAt
  have hcontG : ContinuousOn morseG (Icc (1 / 2) sPlus) := fun s hs =>
    (analyticAt_morseG (by linarith [hs.1])).continuousAt.continuousWithinAt
  have hcontQ' : ContinuousOn (deriv (morseQ ε)) (Icc (1 / 2) sPlus) := fun s hs =>
    (analyticAt_morseQ (by linarith [hs.1])).deriv.continuousAt.continuousWithinAt
  have hcontF : ContinuousOn F (Icc (1 / 2) sPlus) :=
    ((Real.continuous_sin.comp_continuousOn
      (continuousOn_const.sub (continuousOn_const.mul hcontG))).div_const tn).neg
  have hcontF' : ContinuousOn (fun s => 2 * Real.log s * Real.cos (2 * tn - tn * morseG s))
      (Icc (1 / 2) sPlus) :=
    (continuousOn_const.mul (continuousOn_id.log fun s hs => (by linarith [hs.1] : s ≠ 0))).mul
      (Real.continuous_cos.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul hcontG)))
  have hQ'_int : IntervalIntegrable (deriv (morseQ ε)) volume (1 / 2) sPlus :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hcontQ'.integrableOn_Icc
  have hF'_int : IntervalIntegrable (fun s => 2 * Real.log s * Real.cos (2 * tn - tn * morseG s))
      volume (1 / 2) sPlus :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hcontF'.integrableOn_Icc
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hQ_deriv hF_deriv hQ'_int hF'_int
  have hF_abs : ∀ s : ℝ, |F s| ≤ 1 / tn := by
    intro s
    dsimp only [F]
    rw [abs_neg, abs_div, abs_of_pos htn_pos]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) htn_pos.le
  have hInt_bound : |∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s| ≤
      3 / 2 * C / tn := by
    calc |∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s|
        = ‖∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in ((1 : ℝ) / 2)..sPlus, ‖deriv (morseQ ε) s * F s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ _ in ((1 : ℝ) / 2)..sPlus, C / tn := by
          refine intervalIntegral.integral_mono_on hle
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
              (hcontQ'.mul hcontF).norm.integrableOn_Icc)
            intervalIntegrable_const fun s hs => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have hs2' : s ∈ Icc ((1 : ℝ) / 2) 2 := ⟨hs.1, le_trans hs.2 hs2⟩
          calc |deriv (morseQ ε) s| * |F s|
              ≤ C * (1 / tn) :=
                mul_le_mul (hC s hs2').2 (hF_abs s) (abs_nonneg _) hC_nonneg
            _ = C / tn := by ring
      _ = (sPlus - 1 / 2) * (C / tn) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (2 - 1 / 2) * (C / tn) := by gcongr
      _ = 3 / 2 * C / tn := by ring
  have hsP_mem : sPlus ∈ Icc ((1 : ℝ) / 2) 2 := ⟨hle, hs2⟩
  have hhalf_mem : ((1 : ℝ) / 2) ∈ Icc ((1 : ℝ) / 2) 2 := ⟨le_rfl, by norm_num⟩
  have hJ2_raw :
      |∫ s in ((1 : ℝ) / 2)..sPlus,
        morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))| ≤
        7 / 2 * C / tn := by
    rw [hibp]
    have h1 : |morseQ ε sPlus * F sPlus| ≤ C / tn := by
      rw [abs_mul]
      calc |morseQ ε sPlus| * |F sPlus| ≤ C * (1 / tn) :=
            mul_le_mul (hC sPlus hsP_mem).1 (hF_abs sPlus) (abs_nonneg _) hC_nonneg
        _ = C / tn := by ring
    have h2 : |morseQ ε (1 / 2) * F (1 / 2)| ≤ C / tn := by
      rw [abs_mul]
      calc |morseQ ε (1 / 2)| * |F (1 / 2)| ≤ C * (1 / tn) :=
            mul_le_mul (hC (1 / 2) hhalf_mem).1 (hF_abs (1 / 2)) (abs_nonneg _) hC_nonneg
        _ = C / tn := by ring
    calc |morseQ ε sPlus * F sPlus - morseQ ε (1 / 2) * F (1 / 2) -
            ∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s|
        ≤ |morseQ ε sPlus * F sPlus - morseQ ε (1 / 2) * F (1 / 2)| +
            |∫ s in ((1 : ℝ) / 2)..sPlus, deriv (morseQ ε) s * F s| := abs_sub _ _
      _ ≤ |morseQ ε sPlus * F sPlus| + |morseQ ε (1 / 2) * F (1 / 2)| + 3 / 2 * C / tn := by
          linarith [abs_sub (morseQ ε sPlus * F sPlus) (morseQ ε (1 / 2) * F (1 / 2))]
      _ ≤ C / tn + C / tn + 3 / 2 * C / tn := by linarith
      _ = 7 / 2 * C / tn := by ring
  rw [abs_mul, abs_of_pos htn_pos]
  calc tn * |∫ s in ((1 : ℝ) / 2)..sPlus,
        morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))|
      ≤ tn * (7 / 2 * C / tn) := mul_le_mul_of_nonneg_left hJ2_raw htn_pos.le
    _ = 7 / 2 * C := by field_simp [htn_pos.ne']

private lemma abs_morse_fresnel_main {tn sPlus : ℝ}
    (htn_pos : 0 < tn) (hs1 : 1 < sPlus) (hs2 : sPlus ≤ 2) :
    |tn * (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
      Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)| ≤
      2 + 2 / (sPlus - 1) := by
  have hle : (1 : ℝ) / 2 ≤ sPlus := by linarith
  have hJ1_eq1 :
      (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) =
        ∫ v in morseV (1 / 2)..morseV sPlus, Real.cos (2 * tn - tn * v ^ 2) := by
    have hcongr :
        (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) =
          ∫ s in ((1 : ℝ) / 2)..sPlus, Real.cos (2 * tn - tn * morseV s ^ 2) * deriv morseV s := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hle] at hs
      rw [morseV_sq (by linarith [hs.1]), mul_comm]
    rw [hcongr]
    refine intervalIntegral.integral_comp_mul_deriv
      (f := morseV) (f' := deriv morseV) (g := fun v => Real.cos (2 * tn - tn * v ^ 2))
      (fun s hs => by
        rw [uIcc_of_le hle] at hs
        exact (analyticAt_morseV (by linarith [hs.1])).differentiableAt.hasDerivAt)
      (fun s hs => by
        rw [uIcc_of_le hle] at hs
        exact (analyticAt_morseV (by linarith [hs.1])).deriv.continuousAt.continuousWithinAt)
      (by fun_prop)
  set A : ℝ := -(Real.sqrt tn * morseV (1 / 2))
  set B : ℝ := Real.sqrt tn * morseV sPlus
  have hsqrt_tn_pos : 0 < Real.sqrt tn := Real.sqrt_pos.mpr htn_pos
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith [morseV_half_lt]
  have hv_sPlus_ge : (sPlus - 1) / Real.sqrt 2 ≤ morseV sPlus := morseV_ge_of_Ioc hs1 hs2
  have hv_sPlus_pos : 0 < morseV sPlus := by
    have : 0 < (sPlus - 1) / Real.sqrt 2 := div_pos (sub_pos.mpr hs1) (Real.sqrt_pos.mpr two_pos)
    linarith
  have hB_pos : 0 < B := mul_pos hsqrt_tn_pos hv_sPlus_pos
  have hJ1_eq2 :
      (∫ v in morseV (1 / 2)..morseV sPlus, Real.cos (2 * tn - tn * v ^ 2)) =
        (Real.sqrt tn)⁻¹ * ∫ u in (-A)..B, Real.cos (2 * tn - u ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u => Real.cos (2 * tn - u ^ 2))
      (a := morseV (1 / 2)) (b := morseV sPlus) (c := Real.sqrt tn) hsqrt_tn_pos.ne'
    have hcongr :
        (∫ v in morseV (1 / 2)..morseV sPlus, Real.cos (2 * tn - tn * v ^ 2)) =
          ∫ v in morseV (1 / 2)..morseV sPlus, Real.cos (2 * tn - (Real.sqrt tn * v) ^ 2) := by
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [mul_pow, Real.sq_sqrt htn_pos.le]
    rw [hcongr, hcomp, smul_eq_mul]
    have hnegA : Real.sqrt tn * morseV (1 / 2) = -A := by dsimp only [A]; ring
    rw [hnegA]
  have htn_inv : tn * (Real.sqrt tn)⁻¹ = Real.sqrt tn := by
    calc tn * (Real.sqrt tn)⁻¹ = (Real.sqrt tn * Real.sqrt tn) * (Real.sqrt tn)⁻¹ := by
          rw [Real.mul_self_sqrt htn_pos.le]
      _ = Real.sqrt tn := mul_inv_cancel_right₀ hsqrt_tn_pos.ne' (Real.sqrt tn)
  have hJ1_mul :
      tn * (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
        Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4) =
      Real.sqrt tn *
        ((∫ u in (-A)..B, Real.cos (2 * tn - u ^ 2)) -
          Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)) := by
    rw [hJ1_eq1, hJ1_eq2, ← mul_assoc, htn_inv]
    ring
  rw [hJ1_mul, abs_mul, abs_of_pos hsqrt_tn_pos]
  have hfresnel := abs_intervalIntegral_cos_sub_sq_le (2 * tn) hA_pos hB_pos
  have hinvA : Real.sqrt tn * (1 / A) ≤ 2 := by
    have h1 : Real.sqrt tn * (1 / A) = 1 / (-morseV (1 / 2)) := by
      dsimp only [A]
      field_simp [hsqrt_tn_pos.ne', (show -morseV (1 / 2) ≠ 0 by linarith [morseV_half_lt])]
    rw [h1, div_le_iff₀ (by linarith [morseV_half_lt])]
    linarith [morseV_half_lt]
  have hinvB : Real.sqrt tn * (1 / B) ≤ 2 / (sPlus - 1) := by
    have h1 : Real.sqrt tn * (1 / B) = 1 / morseV sPlus := by
      dsimp only [B]
      field_simp [hsqrt_tn_pos.ne', hv_sPlus_pos.ne']
    rw [h1]
    have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    calc 1 / morseV sPlus
        ≤ 1 / ((sPlus - 1) / Real.sqrt 2) :=
          one_div_le_one_div_of_le (div_pos (sub_pos.mpr hs1) (Real.sqrt_pos.mpr two_pos)) hv_sPlus_ge
      _ = Real.sqrt 2 / (sPlus - 1) := one_div_div (sPlus - 1) (Real.sqrt 2)
      _ ≤ 2 / (sPlus - 1) := by gcongr
  calc Real.sqrt tn *
        |(∫ u in (-A)..B, Real.cos (2 * tn - u ^ 2)) -
          Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)|
      ≤ Real.sqrt tn * (1 / A + 1 / B) := mul_le_mul_of_nonneg_left hfresnel hsqrt_tn_pos.le
    _ = Real.sqrt tn * (1 / A) + Real.sqrt tn * (1 / B) := mul_add _ _ _
    _ ≤ 2 + 2 / (sPlus - 1) := add_le_add hinvA hinvB

private lemma abs_oscInt_sub_main_le {ε C x : ℝ} {n : ℕ}
    (hε : 0 < ε) (hC_nonneg : 0 ≤ C)
    (hC : ∀ s ∈ Icc ((1 : ℝ) / 2) 2, |morseQ ε s| ≤ C ∧ |deriv (morseQ ε) s| ≤ C)
    (hx : 16 ≤ x) (hn1 : 1 ≤ n) (hnN : n ≤ ⌊Real.sqrt x⌋₊) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    let tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
    |oscInt ε n x T -
      ((n : ℝ) * x) ^ ε * Real.sqrt tn * Real.sqrt Real.pi *
        Real.cos (2 * tn - Real.pi / 4)| ≤
      (6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε +
        2 * (T / (2 * Real.pi)) ^ (2 * ε) +
        6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
  intro N T tn
  have hx0 : 0 < x := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have htn_ge : 2 ≤ tn := by
    dsimp only [tn]
    have hsq : (4 : ℝ) ≤ Real.sqrt ((n : ℝ) * x) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith
    nlinarith [Real.pi_gt_three]
  have htn_pos : 0 < tn := by linarith
  have hhalf_ge : (1 : ℝ) ≤ tn / 2 := by linarith
  set bn : ℝ := T / tn
  have hbn_sq : bn ^ 2 = ((N : ℝ) + 1 / 2) / (n : ℝ) := by
    dsimp only [bn, T, tn]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hdiv : 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x) /
        (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) =
        Real.sqrt (((N : ℝ) + 1 / 2) * x) / Real.sqrt ((n : ℝ) * x) := by
      field_simp [hpi]
    rw [hdiv, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [hx0.ne']
  have hbn_gt1 : 1 < bn := by
    have hbn_pos : 0 < bn := by dsimp only [bn, T]; positivity
    have hgt : 1 < bn ^ 2 := by
      rw [hbn_sq, one_lt_div hn_pos]
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      linarith
    nlinarith
  have hT_gt : tn < T := (one_lt_div htn_pos).mp hbn_gt1
  set sPlus : ℝ := min 2 bn
  have hsPlus_gt1 : 1 < sPlus := lt_min one_lt_two hbn_gt1
  have hsPlus_le2 : sPlus ≤ 2 := min_le_left 2 bn
  have htn_sPlus_le_T : tn * sPlus ≤ T := by
    calc tn * sPlus ≤ tn * bn := mul_le_mul_of_nonneg_left (min_le_right 2 bn) htn_pos.le
      _ = T := mul_div_cancel₀ T htn_pos.ne'
  have hhalf_le_sPlus : tn / 2 ≤ tn * sPlus := by nlinarith
  have hcont_full : ContinuousOn (fun t => oscWeight ε t * Real.cos (oscPhase n x t)) (Icc 1 T) := by
    refine ContinuousOn.mul ?_ ?_
    · refine (continuousOn_id.div_const (2 * Real.pi)).rpow_const fun t ht => Or.inl ?_
      have ht0 : 0 < t := by linarith [ht.1]
      exact (div_pos ht0 (by positivity)).ne'
    · refine Real.continuous_cos.comp_continuousOn ?_
      intro t ht
      exact (hasDerivAt_oscPhase hn1 hx0 (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hint_1 : IntervalIntegrable (fun t => oscWeight ε t * Real.cos (oscPhase n x t)) volume 1 (tn / 2) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hhalf_ge).mpr
      (hcont_full.mono (Icc_subset_Icc le_rfl (le_trans hhalf_le_sPlus htn_sPlus_le_T))).integrableOn_Icc
  have hint_2 : IntervalIntegrable (fun t => oscWeight ε t * Real.cos (oscPhase n x t)) volume (tn / 2) (tn * sPlus) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hhalf_le_sPlus).mpr
      (hcont_full.mono (Icc_subset_Icc hhalf_ge htn_sPlus_le_T)).integrableOn_Icc
  have hint_3 : IntervalIntegrable (fun t => oscWeight ε t * Real.cos (oscPhase n x t)) volume (tn * sPlus) T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htn_sPlus_le_T).mpr
      (hcont_full.mono (Icc_subset_Icc (le_trans hhalf_ge hhalf_le_sPlus) le_rfl)).integrableOn_Icc
  have hsplit :
      oscInt ε n x T =
        (∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)) +
        (∫ t in (tn / 2)..(tn * sPlus), oscWeight ε t * Real.cos (oscPhase n x t)) +
        (∫ t in (tn * sPlus)..T, oscWeight ε t * Real.cos (oscPhase n x t)) := by
    dsimp only [oscInt]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_1.trans hint_2) hint_3,
      ← intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
  have hI1 := abs_oscInt_left_tail hε hx hn1
  have hI3 := abs_oscInt_right_tail hε hx hn1 hT_gt
  dsimp only at hI1 hI3
  have hle : (1 : ℝ) / 2 ≤ sPlus := by linarith
  have hI2_scale :
      (∫ t in (tn / 2)..(tn * sPlus), oscWeight ε t * Real.cos (oscPhase n x t)) =
        ((n : ℝ) * x) ^ ε * tn *
          ∫ s in ((1 : ℝ) / 2)..sPlus, s ^ (2 * ε) * Real.cos (2 * tn - tn * morseG s) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t => oscWeight ε t * Real.cos (oscPhase n x t))
      (a := (1 : ℝ) / 2) (b := sPlus) (c := tn) htn_pos.ne'
    have hmul_eq :
        (∫ t in (tn / 2)..(tn * sPlus), oscWeight ε t * Real.cos (oscPhase n x t)) =
          tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
            oscWeight ε (tn * s) * Real.cos (oscPhase n x (tn * s)) := by
      have ha : tn * ((1 : ℝ) / 2) = tn / 2 := by ring
      rw [ha] at hcomp
      rw [hcomp, smul_eq_mul, mul_inv_cancel_left₀ htn_pos.ne']
    rw [hmul_eq]
    have hcongr :
        (∫ s in ((1 : ℝ) / 2)..sPlus, oscWeight ε (tn * s) * Real.cos (oscPhase n x (tn * s))) =
          ((n : ℝ) * x) ^ ε *
            ∫ s in ((1 : ℝ) / 2)..sPlus, s ^ (2 * ε) * Real.cos (2 * tn - tn * morseG s) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hle] at hs
      have hs0 : 0 < s := by linarith [hs.1]
      rw [oscWeight_comp_mul hn1 hx0 hs0, oscPhase_comp_mul hn1 hx0 hs0]
      ring
    rw [hcongr]
    ring
  have hI2_decomp :
      (∫ s in ((1 : ℝ) / 2)..sPlus, s ^ (2 * ε) * Real.cos (2 * tn - tn * morseG s)) =
        (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) +
        (∫ s in ((1 : ℝ) / 2)..sPlus,
          morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))) := by
    have hcontG : ContinuousOn morseG (Icc (1 / 2) sPlus) := fun s hs =>
      (analyticAt_morseG (by linarith [hs.1])).continuousAt.continuousWithinAt
    have hcontCos : ContinuousOn (fun s => Real.cos (2 * tn - tn * morseG s)) (Icc (1 / 2) sPlus) :=
      Real.continuous_cos.comp_continuousOn (continuousOn_const.sub (continuousOn_const.mul hcontG))
    have hcontV' : ContinuousOn (deriv morseV) (Icc (1 / 2) sPlus) := fun s hs =>
      (analyticAt_morseV (by linarith [hs.1])).deriv.continuousAt.continuousWithinAt
    have hcontQ : ContinuousOn (morseQ ε) (Icc (1 / 2) sPlus) := fun s hs =>
      (analyticAt_morseQ (by linarith [hs.1])).continuousAt.continuousWithinAt
    have hcontLog : ContinuousOn (fun s => 2 * Real.log s) (Icc (1 / 2) sPlus) :=
      continuousOn_const.mul (continuousOn_id.log fun s hs => (by linarith [hs.1] : s ≠ 0))
    have hi1 : IntervalIntegrable (fun s => deriv morseV s * Real.cos (2 * tn - tn * morseG s))
        volume (1 / 2) sPlus :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr (hcontV'.mul hcontCos).integrableOn_Icc
    have hi2 : IntervalIntegrable
        (fun s => morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s)))
        volume (1 / 2) sPlus :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
        (hcontQ.mul (hcontLog.mul hcontCos)).integrableOn_Icc
    rw [← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hle] at hs
    have hs0 : 0 < s := by linarith [hs.1]
    have hq := morseQ_mul_two_log (ε := ε) (s := s) hs0
    have hsum_eq : s ^ (2 * ε) = deriv morseV s + morseQ ε s * (2 * Real.log s) := by linarith
    rw [hsum_eq]
    ring
  have hnx_nn : 0 ≤ ((n : ℝ) * x) ^ ε := Real.rpow_nonneg (by positivity) _
  have hJ2_raw := abs_morse_ibp_remainder hC_nonneg hC htn_pos hsPlus_gt1 hsPlus_le2
  have hJ1_raw := abs_morse_fresnel_main htn_pos hsPlus_gt1 hsPlus_le2
  have hinv_sPlus : 2 / (sPlus - 1) ≤ 2 + 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
    have hdiff_pos : 0 < ((N : ℝ) + 1 / 2) - (n : ℝ) := by
      have hnN' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
      linarith
    by_cases hbn2 : 2 ≤ bn
    · have hs_eq : sPlus = 2 := min_eq_left hbn2
      rw [hs_eq]
      have hpos_term : 0 ≤ 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by positivity
      linarith
    · push Not at hbn2
      have hs_eq : sPlus = bn := min_eq_right hbn2.le
      rw [hs_eq]
      have hbn_sub : (((N : ℝ) + 1 / 2) - (n : ℝ)) / (3 * (n : ℝ)) ≤ bn - 1 := by
        have hfac : (bn - 1) * (bn + 1) = (((N : ℝ) + 1 / 2) - (n : ℝ)) / (n : ℝ) := by
          have : (bn - 1) * (bn + 1) = bn ^ 2 - 1 := by ring
          rw [this, hbn_sq]
          field_simp [hn_pos.ne']
        have hbn1_pos : 0 < bn - 1 := sub_pos.mpr hbn_gt1
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (n : ℝ))]
        have hmul : (((N : ℝ) + 1 / 2) - (n : ℝ)) = (bn - 1) * (bn + 1) * (n : ℝ) := by
          rw [hfac]; field_simp [hn_pos.ne']
        nlinarith
      have hstep2 : 2 / (bn - 1) ≤ 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
        calc 2 / (bn - 1)
            ≤ 2 / ((((N : ℝ) + 1 / 2) - (n : ℝ)) / (3 * (n : ℝ))) := by gcongr
          _ = 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
              field_simp [hn_pos.ne', hdiff_pos.ne']
              ring
      linarith
  have hJ1_bound :
      |((n : ℝ) * x) ^ ε * (tn *
          (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
        Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4))| ≤
        4 * ((n : ℝ) * x) ^ ε +
          6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
    rw [abs_mul, abs_of_nonneg hnx_nn]
    calc ((n : ℝ) * x) ^ ε *
          |tn * (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
            Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)|
        ≤ ((n : ℝ) * x) ^ ε * (2 + (2 + 6 * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hnx_nn
      _ = 4 * ((n : ℝ) * x) ^ ε +
            6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by ring
  have hJ2_bound :
      |((n : ℝ) * x) ^ ε * (tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
        morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s)))| ≤
        (7 / 2 * C) * ((n : ℝ) * x) ^ ε := by
    rw [abs_mul, abs_of_nonneg hnx_nn]
    calc ((n : ℝ) * x) ^ ε *
          |tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
            morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))|
        ≤ ((n : ℝ) * x) ^ ε * (7 / 2 * C) := mul_le_mul_of_nonneg_left hJ2_raw hnx_nn
      _ = (7 / 2 * C) * ((n : ℝ) * x) ^ ε := by ring
  have htotal_eq :
      oscInt ε n x T -
          ((n : ℝ) * x) ^ ε * Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4) =
        (∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)) +
        ((n : ℝ) * x) ^ ε * (tn *
            (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
          Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)) +
        ((n : ℝ) * x) ^ ε * (tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
          morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))) +
        (∫ t in (tn * sPlus)..T, oscWeight ε t * Real.cos (oscPhase n x t)) := by
    rw [hsplit, hI2_scale, hI2_decomp]
    ring
  rw [htotal_eq]
  have htri1 := abs_add_le
    ((∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)) +
      ((n : ℝ) * x) ^ ε * (tn *
          (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
        Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)) +
      ((n : ℝ) * x) ^ ε * (tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
        morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))))
    (∫ t in (tn * sPlus)..T, oscWeight ε t * Real.cos (oscPhase n x t))
  have htri2 := abs_add_le
    ((∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t)) +
      ((n : ℝ) * x) ^ ε * (tn *
          (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
        Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)))
    (((n : ℝ) * x) ^ ε * (tn * ∫ s in ((1 : ℝ) / 2)..sPlus,
      morseQ ε s * (2 * Real.log s * Real.cos (2 * tn - tn * morseG s))))
  have htri3 := abs_add_le
    (∫ t in (1 : ℝ)..(tn / 2), oscWeight ε t * Real.cos (oscPhase n x t))
    (((n : ℝ) * x) ^ ε * (tn *
        (∫ s in ((1 : ℝ) / 2)..sPlus, deriv morseV s * Real.cos (2 * tn - tn * morseG s)) -
      Real.sqrt tn * Real.sqrt Real.pi * Real.cos (2 * tn - Real.pi / 4)))
  linarith

/- ### Section 6: Assembly and proof of `H3` -/

private lemma main_term_rewrite {ε x : ℝ} {n : ℕ} (hx : 0 < x) (hn : 1 ≤ n) :
    let tn : ℝ := 2 * Real.pi * Real.sqrt ((n : ℝ) * x)
    (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
      (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
        (((n : ℝ) * x) ^ ε * Real.sqrt tn * Real.sqrt Real.pi *
          Real.cos (2 * tn - Real.pi / 4))) =
    (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
      (((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
        Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4)) := by
  intro tn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h2tn : 2 * tn = 4 * Real.pi * Real.sqrt ((n : ℝ) * x) := by dsimp only [tn]; ring
  rw [h2tn]
  have hfourth : Real.sqrt (Real.sqrt ((n : ℝ) * x)) =
      (n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ (n : ℝ) * x),
      Real.mul_rpow hn_pos.le hx.le]
    norm_num
  have hsqrt_prod :
      Real.sqrt tn * Real.sqrt Real.pi =
        Real.sqrt 2 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by
    dsimp only [tn]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hfourth]
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc Real.sqrt 2 * Real.sqrt Real.pi * ((n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4)) * Real.sqrt Real.pi
        = Real.sqrt 2 * (Real.sqrt Real.pi * Real.sqrt Real.pi) *
            (n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by ring
      _ = Real.sqrt 2 * Real.pi * (n : ℝ) ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) := by rw [hpi_sq]
  have hn_split : (n : ℝ) ^ (1 + ε) =
      (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have h2_eq : 2 * Real.pi ^ 2 = Real.sqrt 2 * Real.sqrt 2 * Real.pi ^ 2 := by
    rw [Real.mul_self_sqrt (by norm_num)]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hx_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx ε).ne'
  have hn34_ne : (n : ℝ) ^ ((3 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hn14_ne : (n : ℝ) ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hnε_ne : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  rw [mul_assoc (((n : ℝ) * x) ^ ε) (Real.sqrt tn) (Real.sqrt Real.pi),
    hsqrt_prod, Real.mul_rpow hn_pos.le hx.le, hn_split, h2_eq]
  field_simp [hpi_ne, hsqrt2_ne, hx_ne, hn34_ne, hn14_ne, hnε_ne]

private lemma weight_T_le {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hx : 16 ≤ x) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    (T / (2 * Real.pi)) ^ (2 * ε) ≤ 2 * x ^ (3 / 2 * ε) := by
  intro N T
  have hx0 : 0 < x := by linarith
  have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hdiv : T / (2 * Real.pi) = Real.sqrt (((N : ℝ) + 1 / 2) * x) := by
    dsimp only [T]
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hpi]
  rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ ((N : ℝ) + 1 / 2) * x)]
  have hexp : (1 : ℝ) / 2 * (2 * ε) = ε := by ring
  rw [hexp]
  have hbound_base : ((N : ℝ) + 1 / 2) * x ≤ 2 * x ^ ((3 : ℝ) / 2) := by
    have hsqrt_ge : 4 ≤ Real.sqrt x := by
      have h4 : (4 : ℝ) = Real.sqrt 16 := by norm_num
      rw [h4]
      exact Real.sqrt_le_sqrt hx
    have hNhalf : (N : ℝ) + 1 / 2 ≤ 2 * Real.sqrt x := by linarith
    have hx32 : x ^ ((3 : ℝ) / 2) = Real.sqrt x * x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hx0.ne']
      congr 1
      norm_num
    rw [hx32]
    nlinarith
  calc (((N : ℝ) + 1 / 2) * x) ^ ε
      ≤ (2 * x ^ ((3 : ℝ) / 2)) ^ ε := Real.rpow_le_rpow (by positivity) hbound_base hε.le
    _ = (2 : ℝ) ^ ε * (x ^ ((3 : ℝ) / 2)) ^ ε := Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx0.le _)
    _ ≤ 2 * x ^ (3 / 2 * ε) := by
        rw [← Real.rpow_mul hx0.le]
        have h2ε : (2 : ℝ) ^ ε ≤ 2 := by
          calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        gcongr

private lemma part1_bound {ε C x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hC_nonneg : 0 ≤ C)
    (hC : ∀ s ∈ Icc ((1 : ℝ) / 2) 2, |morseQ ε s| ≤ C ∧ |deriv (morseQ ε) s| ≤ C)
    (hx : 16 ≤ x) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    let S : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
    |(1 / (2 * Real.pi ^ 2 * x ^ ε)) *
      ∑ n ∈ Finset.Icc 1 N,
        (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T -
         ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          (((n : ℝ) * x) ^ ε * Real.sqrt (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) *
            Real.sqrt Real.pi *
            Real.cos (2 * (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) - Real.pi / 4)))| ≤
      (((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * S +
        (2 / Real.pi ^ 2) * S +
        (12 / Real.pi ^ 2) * (3 + 1 / ε)) * x ^ ((1 : ℝ) / 4 + ε) := by
  intro N T S
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hN1 : 1 ≤ N := le_trans (by norm_num) (floor_sqrt_ge_four hx)
  have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsqrt_N_le : Real.sqrt (N : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt hN_le_sqrt
      _ = x ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
          norm_num
  have hS_summ : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) :=
    summable_divisors_div_rpow hε
  have hS_le : ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) ≤ S :=
    hS_summ.sum_le_tsum (Finset.Icc 1 N) fun n _ =>
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpref_pos : 0 < 1 / (2 * Real.pi ^ 2 * x ^ ε) := by
    have : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    positivity
  have hT_weight : (T / (2 * Real.pi)) ^ (2 * ε) ≤ 2 * x ^ (3 / 2 * ε) :=
    weight_T_le hε hε8 hx
  rw [abs_mul, abs_of_pos hpref_pos]
  have hsum_abs :
      |∑ n ∈ Finset.Icc 1 N,
        (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T -
         ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          (((n : ℝ) * x) ^ ε * Real.sqrt (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) *
            Real.sqrt Real.pi *
            Real.cos (2 * (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) - Real.pi / 4)))| ≤
      ∑ n ∈ Finset.Icc 1 N,
        ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
          ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε +
            2 * (T / (2 * Real.pi)) ^ (2 * ε) +
            6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
    rw [← mul_sub, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    exact mul_le_mul_of_nonneg_left
      (abs_oscInt_sub_main_le hε hC_nonneg hC hx hn1 hnN)
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hterm1 :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε) ≤
        ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * S * x ^ ((1 : ℝ) / 4 + ε) := by
    have hrewrite :
        (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
          ∑ n ∈ Finset.Icc 1 N,
            ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε) ≤
        ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * x ^ (ε / 2) *
          ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hnε_le : (n : ℝ) ^ ε ≤ x ^ (ε / 2) := by
        have h1 : (n : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast hnN) hN_le_sqrt
        calc (n : ℝ) ^ ε ≤ (Real.sqrt x) ^ ε := Real.rpow_le_rpow hn_pos.le h1 hε.le
          _ = x ^ (ε / 2) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]; congr 1; ring
      rw [Real.mul_rpow hn_pos.le hx0.le]
      have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
      have hcancel :
          (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
            (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
              ((6 + 7 / 2 * C) * ((n : ℝ) ^ ε * x ^ ε))) =
          ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * (n : ℝ) ^ ε *
            ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
        field_simp [hxε_ne]
      rw [hcancel]
      have h1 : 0 ≤ (6 + 7 / 2 * C) / (2 * Real.pi ^ 2) := div_nonneg (by linarith) (by positivity)
      have h2 : 0 ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) :=
        div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      gcongr
    have hpow_le : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc _ ≤ ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * x ^ (ε / 2) * S := by
            refine hrewrite.trans ?_
            have h1 : 0 ≤ (6 + 7 / 2 * C) / (2 * Real.pi ^ 2) * x ^ (ε / 2) :=
              mul_nonneg (div_nonneg (by linarith) (by positivity)) (Real.rpow_nonneg hx0.le _)
            exact mul_le_mul_of_nonneg_left hS_le h1
      _ ≤ ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * x ^ ((1 : ℝ) / 4 + ε) * S := by
            have h1 : 0 ≤ (6 + 7 / 2 * C) / (2 * Real.pi ^ 2) := div_nonneg (by linarith) (by positivity)
            gcongr
      _ = ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * S * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hterm2 :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (2 * (T / (2 * Real.pi)) ^ (2 * ε)) ≤
        (2 / Real.pi ^ 2) * S * x ^ ((1 : ℝ) / 4 + ε) := by
    rw [← Finset.sum_mul]
    have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpow_cancel : (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (2 * (2 * x ^ (3 / 2 * ε))) =
        (2 / Real.pi ^ 2) * x ^ (ε / 2) := by
      have h32 : x ^ (3 / 2 * ε) = x ^ ε * x ^ (ε / 2) := by
        rw [← Real.rpow_add hx0]; congr 1; ring
      rw [h32]
      have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
      field_simp [hxε_ne]
    have hpow_le : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
          ((∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
            (2 * (T / (2 * Real.pi)) ^ (2 * ε)))
        ≤ (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (S * (2 * (2 * x ^ (3 / 2 * ε)))) := by gcongr
      _ = (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (2 * (2 * x ^ (3 / 2 * ε))) * S := by ring
      _ = (2 / Real.pi ^ 2) * x ^ (ε / 2) * S := by rw [hpow_cancel]
      _ ≤ (2 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4 + ε) * S := by gcongr
      _ = (2 / Real.pi ^ 2) * S * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hterm3 :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
            (6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) ≤
        (12 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
    have hsum_le :
        (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
          ∑ n ∈ Finset.Icc 1 N,
            ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
              (6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) ≤
        (6 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
          ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hdiff_pos : 0 < ((N : ℝ) + 1 / 2) - (n : ℝ) := by
        have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
        linarith
      have hcancel :
          (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
            (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
              (6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)))) =
          (3 / Real.pi ^ 2) * (n.divisors.card : ℝ) *
            ((1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) := by
        rw [Real.mul_rpow hn_pos.le hx0.le, Real.rpow_add hn_pos, Real.rpow_one]
        have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
        have hnε_ne : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hn_pos ε).ne'
        field_simp [hxε_ne, hnε_ne, hn_pos.ne', hdiff_pos.ne']
        ring
      rw [hcancel]
      have hd_le : (n.divisors.card : ℝ) ≤ 2 * x ^ ((1 : ℝ) / 4) := by
        calc (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := divisors_card_le_two_sqrt n hn1
          _ ≤ 2 * Real.sqrt (N : ℝ) := by gcongr
          _ ≤ 2 * x ^ ((1 : ℝ) / 4) := by linarith
      calc (3 / Real.pi ^ 2) * (n.divisors.card : ℝ) * ((1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)))
          ≤ (3 / Real.pi ^ 2) * (2 * x ^ ((1 : ℝ) / 4)) * ((1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) := by
            gcongr
        _ = (6 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) * ((1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) := by ring
    have hharm : ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) ≤
        3 + Real.log (N : ℝ) := by
      have hbij :
          ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)) =
            ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
        refine Finset.sum_nbij (fun n => N - n) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
          omega
        · intro n1 hn1 n2 hn2 heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hn1 hn2
          omega
        · intro k hk
          simp only [Finset.mem_coe, Finset.mem_range] at hk
          refine ⟨N - k, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
          · dsimp only; omega
        · intro n hn
          have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
          rw [Nat.cast_sub hnN]
          congr 1
          ring
      rw [hbij]
      exact sum_inv_add_half_le N hN1
    have hlog_N_le : Real.log (N : ℝ) ≤ x ^ ε / ε := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      have hN_le_x : (N : ℝ) ≤ x := by
        calc (N : ℝ) ≤ Real.sqrt x := hN_le_sqrt
          _ ≤ x := by rw [Real.sqrt_le_left hx0.le]; nlinarith
      exact (Real.log_le_log hN_pos hN_le_x).trans (log_le_rpow_div hx1 hε)
    have hlog_bound : 3 + Real.log (N : ℝ) ≤ (3 + 1 / ε) * x ^ ε := by
      have hxε_ge1 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1 hε.le
      calc 3 + Real.log (N : ℝ) ≤ 3 + x ^ ε / ε := by linarith
        _ ≤ 3 * x ^ ε + (1 / ε) * x ^ ε := by
            have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
            linarith
        _ = (3 + 1 / ε) * x ^ ε := by ring
    have h14_add : x ^ ((1 : ℝ) / 4) * x ^ ε = x ^ ((1 : ℝ) / 4 + ε) :=
      (Real.rpow_add hx0 _ _).symm
    calc _ ≤ (6 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) * ((3 + 1 / ε) * x ^ ε) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left (hharm.trans hlog_bound)
              (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)))
      _ = (6 / Real.pi ^ 2) * (3 + 1 / ε) * (x ^ ((1 : ℝ) / 4) * x ^ ε) := by ring
      _ = (6 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by rw [h14_add]
      _ ≤ (12 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
            have hnn : 0 ≤ (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) :=
              mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)
            have h612 : 6 / Real.pi ^ 2 ≤ 12 / Real.pi ^ 2 := by gcongr; norm_num
            calc (6 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε)
                = (6 / Real.pi ^ 2) * ((3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε)) := by ring
              _ ≤ (12 / Real.pi ^ 2) * ((3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε)) :=
                  mul_le_mul_of_nonneg_right h612 hnn
              _ = (12 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by ring
  have hsplit3 :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
            ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε +
              2 * (T / (2 * Real.pi)) ^ (2 * ε) +
              6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ))) =
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * ((6 + 7 / 2 * C) * ((n : ℝ) * x) ^ ε)) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (2 * (T / (2 * Real.pi)) ^ (2 * ε))) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
            (6 * ((n : ℝ) * x) ^ ε * (n : ℝ) / (((N : ℝ) + 1 / 2) - (n : ℝ)))) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    ring
  calc (1 / (2 * Real.pi ^ 2 * x ^ ε)) * _
      ≤ (1 / (2 * Real.pi ^ 2 * x ^ ε)) * _ := mul_le_mul_of_nonneg_left hsum_abs hpref_pos.le
    _ = _ := hsplit3
    _ ≤ _ := by linarith

private lemma part2_bound {ε x : ℝ} (hε : 0 < ε) (hx : 16 ≤ x) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    |(1 / (2 * Real.pi ^ 2 * x ^ ε)) *
      ∑ n ∈ Finset.Icc (N + 1) (2 * N),
        ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T| ≤
      (3 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by
  intro N T
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hN1 : 1 ≤ N := le_trans (by norm_num) (floor_sqrt_ge_four hx)
  have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsqrt_N_le : Real.sqrt (N : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
    calc Real.sqrt (N : ℝ) ≤ Real.sqrt (Real.sqrt x) := Real.sqrt_le_sqrt hN_le_sqrt
      _ = x ^ ((1 : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
          norm_num
  have hpref_pos : 0 < 1 / (2 * Real.pi ^ 2 * x ^ ε) := by
    have : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    positivity
  rw [abs_mul, abs_of_pos hpref_pos]
  have hT_pow : (T / (2 * Real.pi)) ^ (2 * ε) = ((N : ℝ) + 1 / 2) ^ ε * x ^ ε := by
    have hdiv : T / (2 * Real.pi) = Real.sqrt (((N : ℝ) + 1 / 2) * x) := by
      dsimp only [T]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
    rw [hdiv, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ ((N : ℝ) + 1 / 2) * x)]
    have hexp : (1 : ℝ) / 2 * (2 * ε) = ε := by ring
    rw [hexp, Real.mul_rpow (by positivity) hx0.le]
  have hsum_le :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        |∑ n ∈ Finset.Icc (N + 1) (2 * N),
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T| ≤
        (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
          ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) := by
    calc _ ≤ (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
              ∑ n ∈ Finset.Icc (N + 1) (2 * N),
                |((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hpref_pos.le
      _ = ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
              |((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * oscInt ε n x T| :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N),
            (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
              ((1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn_lo : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_hi : n ≤ 2 * N := (Finset.mem_Icc.mp hn).2
          have hn1 : 1 ≤ n := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          have hdiff_pos : 0 < (n : ℝ) - ((N : ℝ) + 1 / 2) := by
            have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_lo
            linarith
          have hnear := abs_oscInt_le_near_tail hε hx hn_lo
          dsimp only at hnear
          have hratio : ((N : ℝ) + 1 / 2) ^ ε ≤ (n : ℝ) ^ ε :=
            Real.rpow_le_rpow (by positivity) (by
              have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn_lo
              linarith) hε.le
          have hd_le : (n.divisors.card : ℝ) ≤ 3 * x ^ ((1 : ℝ) / 4) := by
            have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
              have h : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
              linarith
            calc (n.divisors.card : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := divisors_card_le_two_sqrt n hn1
              _ ≤ 2 * Real.sqrt (2 * (N : ℝ)) := by gcongr; exact_mod_cast hn_hi
              _ = (2 * Real.sqrt 2) * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (by norm_num)]; ring
              _ ≤ 3 * x ^ ((1 : ℝ) / 4) := by nlinarith [Real.sqrt_nonneg (N : ℝ), hsqrt_N_le]
          rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
          calc (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
                (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * |oscInt ε n x T|)
              ≤ (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
                  (((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
                    (2 * (T / (2 * Real.pi)) ^ (2 * ε) * (n : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)))) := by
                gcongr
            _ = (1 / Real.pi ^ 2) * (((N : ℝ) + 1 / 2) ^ ε / (n : ℝ) ^ ε) *
                  (n.divisors.card : ℝ) * ((1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2))) := by
                rw [hT_pow, Real.rpow_add hn_pos, Real.rpow_one]
                have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
                have hnε_ne : (n : ℝ) ^ ε ≠ 0 := (Real.rpow_pos_of_pos hn_pos ε).ne'
                field_simp [hxε_ne, hnε_ne, hn_pos.ne', hdiff_pos.ne']
            _ ≤ (1 / Real.pi ^ 2) * 1 *
                  (3 * x ^ ((1 : ℝ) / 4)) * ((1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2))) := by
                have hdiv_le : ((N : ℝ) + 1 / 2) ^ ε / (n : ℝ) ^ ε ≤ 1 :=
                  (div_le_one (Real.rpow_pos_of_pos hn_pos ε)).mpr hratio
                gcongr
            _ = (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
                  ((1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2))) := by ring
      _ = (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) *
            ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) :=
          (Finset.mul_sum _ _ _).symm
  have hharm2 :
      ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) ≤
        3 + Real.log (N : ℝ) := by
    have hbij :
        ∑ n ∈ Finset.Icc (N + 1) (2 * N), (1 : ℝ) / ((n : ℝ) - ((N : ℝ) + 1 / 2)) =
          ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1 / 2) := by
      refine Finset.sum_nbij (fun n => n - (N + 1)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
        omega
      · intro n1 hn1 n2 hn2 heq
        dsimp only at heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn1 hn2
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨k + (N + 1), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_Icc]; omega
        · dsimp only; omega
      · intro n hn
        have hlo : N + 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [Nat.cast_sub hlo, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
    rw [hbij]
    exact sum_inv_add_half_le N hN1
  have hlog_N_le : Real.log (N : ℝ) ≤ x ^ ε / ε := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hN_le_x : (N : ℝ) ≤ x := by
      calc (N : ℝ) ≤ Real.sqrt x := hN_le_sqrt
        _ ≤ x := by rw [Real.sqrt_le_left hx0.le]; nlinarith
    exact (Real.log_le_log hN_pos hN_le_x).trans (log_le_rpow_div hx1 hε)
  have hlog_bound : 3 + Real.log (N : ℝ) ≤ (3 + 1 / ε) * x ^ ε := by
    have hxε_ge1 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1 hε.le
    calc 3 + Real.log (N : ℝ) ≤ 3 + x ^ ε / ε := by linarith
      _ ≤ 3 * x ^ ε + (1 / ε) * x ^ ε := by
          have : x ^ ε / ε = (1 / ε) * x ^ ε := by ring
          linarith
      _ = (3 + 1 / ε) * x ^ ε := by ring
  have h14_add : x ^ ((1 : ℝ) / 4) * x ^ ε = x ^ ((1 : ℝ) / 4 + ε) :=
    (Real.rpow_add hx0 _ _).symm
  calc _ ≤ (3 / Real.pi ^ 2) * x ^ ((1 : ℝ) / 4) * ((3 + 1 / ε) * x ^ ε) :=
          hsum_le.trans (mul_le_mul_of_nonneg_left (hharm2.trans hlog_bound)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hx0.le _)))
    _ = (3 / Real.pi ^ 2) * (3 + 1 / ε) * (x ^ ((1 : ℝ) / 4) * x ^ ε) := by ring
    _ = (3 / Real.pi ^ 2) * (3 + 1 / ε) * x ^ ((1 : ℝ) / 4 + ε) := by rw [h14_add]

private lemma abs_tsum_mul_le_of_bound {g h : ℕ → ℝ} {M : ℝ}
    (hg_nn : ∀ k, 0 ≤ g k) (hg_summ : Summable g)
    (hh_bound : ∀ k, |h k| ≤ M) :
    |∑' k, g k * h k| ≤ M * ∑' k, g k := by
  have hterm : ∀ k, ‖g k * h k‖ ≤ M * g k := fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nn k), mul_comm]
    exact mul_le_mul_of_nonneg_right (hh_bound k) (hg_nn k)
  have hsumm : Summable (fun k => g k * h k) :=
    Summable.of_norm_bounded (hg_summ.mul_left M) hterm
  calc |∑' k, g k * h k| = ‖∑' k, g k * h k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖g k * h k‖ := norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' k, M * g k := hsumm.norm.tsum_le_tsum hterm (hg_summ.mul_left M)
    _ = M * ∑' k, g k := tsum_mul_left

private lemma tsum_nat_add_le_tsum {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) (m : ℕ) :
    (∑' k, g (k + m)) ≤ ∑' n, g n := by
  have h1 := hg.sum_add_tsum_nat_add m
  have h2 : 0 ≤ ∑ n ∈ Finset.range m, g n := Finset.sum_nonneg fun n _ => hg_nn n
  exact (le_add_of_nonneg_left h2).trans h1.le

private lemma part3_tsum_le {ε x : ℝ} (hε : 0 < ε) (hx : 16 ≤ x) :
    |∑' k : ℕ,
        (((k + (2 * ⌊Real.sqrt x⌋₊ + 1)).divisors.card : ℝ) /
          ((k + (2 * ⌊Real.sqrt x⌋₊ + 1) : ℕ) : ℝ) ^ (1 + ε)) *
          oscInt ε (k + (2 * ⌊Real.sqrt x⌋₊ + 1)) x
            (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x))| ≤
      ((2 / Real.log 2) *
        (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) / (2 * Real.pi)) ^ (2 * ε)) *
        (∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
  have hS_summ : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) :=
    summable_divisors_div_rpow hε
  have hS_nn : ∀ n : ℕ, 0 ≤ (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) := fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hS_shift : Summable (fun k : ℕ =>
      ((k + (2 * ⌊Real.sqrt x⌋₊ + 1)).divisors.card : ℝ) /
        ((k + (2 * ⌊Real.sqrt x⌋₊ + 1) : ℕ) : ℝ) ^ (1 + ε)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε))
      (2 * ⌊Real.sqrt x⌋₊ + 1)).mpr hS_summ
  have hshift_le_S :
      (∑' k : ℕ, ((k + (2 * ⌊Real.sqrt x⌋₊ + 1)).divisors.card : ℝ) /
          ((k + (2 * ⌊Real.sqrt x⌋₊ + 1) : ℕ) : ℝ) ^ (1 + ε)) ≤
        ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) :=
    tsum_nat_add_le_tsum hS_nn hS_summ (2 * ⌊Real.sqrt x⌋₊ + 1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hT_nn : 0 ≤ 2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) :=
    mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Real.sqrt_nonneg _)
  have hw_nn : 0 ≤ (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) /
      (2 * Real.pi)) ^ (2 * ε) :=
    Real.rpow_nonneg (div_nonneg hT_nn (mul_nonneg zero_le_two Real.pi_pos.le)) _
  have hc_nn : 0 ≤ (2 / Real.log 2) *
      (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) /
        (2 * Real.pi)) ^ (2 * ε) :=
    mul_nonneg (div_nonneg zero_le_two hlog2.le) hw_nn
  have hmain := abs_tsum_mul_le_of_bound
    (g := fun k : ℕ => ((k + (2 * ⌊Real.sqrt x⌋₊ + 1)).divisors.card : ℝ) /
      ((k + (2 * ⌊Real.sqrt x⌋₊ + 1) : ℕ) : ℝ) ^ (1 + ε))
    (h := fun k : ℕ => oscInt ε (k + (2 * ⌊Real.sqrt x⌋₊ + 1)) x
      (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)))
    (M := (2 / Real.log 2) *
      (2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x) /
        (2 * Real.pi)) ^ (2 * ε))
    (fun k => hS_nn (k + (2 * ⌊Real.sqrt x⌋₊ + 1)))
    hS_shift
    (fun k => abs_oscInt_le_far_tail hε hx (Nat.le_add_left (2 * ⌊Real.sqrt x⌋₊ + 1) k))
  exact hmain.trans (mul_le_mul_of_nonneg_left hshift_le_S hc_nn)

private lemma part3_bound {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) (hx : 16 ≤ x) :
    let N : ℕ := ⌊Real.sqrt x⌋₊
    let T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
    let S : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
    |(1 / (2 * Real.pi ^ 2 * x ^ ε)) *
      ∑' k : ℕ,
        (((k + (2 * N + 1)).divisors.card : ℝ) / ((k + (2 * N + 1) : ℕ) : ℝ) ^ (1 + ε)) *
          oscInt ε (k + (2 * N + 1)) x T| ≤
      (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ ((1 : ℝ) / 4 + ε) := by
  intro N T S
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hpref_pos : 0 < 1 / (2 * Real.pi ^ 2 * x ^ ε) := by
    have : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    positivity
  have hT_weight : (T / (2 * Real.pi)) ^ (2 * ε) ≤ 2 * x ^ (3 / 2 * ε) :=
    weight_T_le hε hε8 hx
  have htsum_abs :
      |∑' k : ℕ,
          (((k + (2 * N + 1)).divisors.card : ℝ) / ((k + (2 * N + 1) : ℕ) : ℝ) ^ (1 + ε)) *
            oscInt ε (k + (2 * N + 1)) x T| ≤
        ((2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε)) * S :=
    part3_tsum_le hε hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS_nn : 0 ≤ S := tsum_nonneg fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hpow_cancel :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * ((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) =
        (2 / (Real.pi ^ 2 * Real.log 2)) * x ^ (ε / 2) := by
    have h32 : x ^ (3 / 2 * ε) = x ^ ε * x ^ (ε / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    rw [h32]
    have hxε_ne : x ^ ε ≠ 0 := (Real.rpow_pos_of_pos hx0 ε).ne'
    have hlog2_ne : Real.log 2 ≠ 0 := hlog2.ne'
    field_simp [hxε_ne, hlog2_ne]
  have hpow_le : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [abs_mul, abs_of_pos hpref_pos]
  have h1 := mul_le_mul_of_nonneg_left htsum_abs hpref_pos.le
  have h2 : (1 / (2 * Real.pi ^ 2 * x ^ ε)) *
        (((2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε)) * S) ≤
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) * S) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hT_weight (div_nonneg zero_le_two hlog2.le)) hS_nn)
      hpref_pos.le
  have h3 : (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) * S) =
      (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ (ε / 2) := by
    calc (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) * S)
        = (1 / (2 * Real.pi ^ 2 * x ^ ε)) * ((2 / Real.log 2) * (2 * x ^ (3 / 2 * ε))) * S := by ring
      _ = (2 / (Real.pi ^ 2 * Real.log 2)) * x ^ (ε / 2) * S := by rw [hpow_cancel]
      _ = (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ (ε / 2) := by ring
  have h4 : (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ (ε / 2) ≤
      (2 / (Real.pi ^ 2 * Real.log 2)) * S * x ^ ((1 : ℝ) / 4 + ε) :=
    mul_le_mul_of_nonneg_left hpow_le
      (mul_nonneg (div_nonneg zero_le_two (mul_nonneg (sq_nonneg _) hlog2.le)) hS_nn)
  exact ((h1.trans h2).trans_eq h3).trans h4

end DirichletDivisorH3

lemma step_H3 :
    OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H3 := by
  intro ε hε hε8
  rw [Asymptotics.isBigO_iff]
  obtain ⟨C, hC_nonneg, hC⟩ := DirichletDivisorH3.exists_morseQ_bound ε
  set S : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
  have hS_summ : Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) :=
    DirichletDivisorH3.summable_divisors_div_rpow hε
  set K : ℝ :=
    ((6 + 7 / 2 * C) / (2 * Real.pi ^ 2)) * S +
    (2 / Real.pi ^ 2) * S +
    (12 / Real.pi ^ 2) * (3 + 1 / ε) +
    (3 / Real.pi ^ 2) * (3 + 1 / ε) +
    (2 / (Real.pi ^ 2 * Real.log 2)) * S
  refine ⟨K, eventually_atTop.mpr ⟨16, fun x hx => ?_⟩⟩
  have hx0 : 0 < x := by linarith
  set N : ℕ := ⌊Real.sqrt x⌋₊
  set T : ℝ := 2 * Real.pi * Real.sqrt (((N : ℝ) + 1 / 2) * x)
  have hN1 : 1 ≤ N := le_trans (by norm_num) (DirichletDivisorH3.floor_sqrt_ge_four hx)
  set a : ℕ → ℝ := fun n =>
    ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * DirichletDivisorH3.oscInt ε n x T
  have ha_summ : Summable a := by
    have hbound_a : ∀ n : ℕ, ‖a n‖ ≤
        ((2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε) +
          ∑ m ∈ Finset.range (2 * N + 1), |DirichletDivisorH3.oscInt ε m x T|) *
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_
        (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      by_cases hn : 2 * N + 1 ≤ n
      · have hfar := DirichletDivisorH3.abs_oscInt_le_far_tail hε hx hn
        have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (2 * N + 1), |DirichletDivisorH3.oscInt ε m x T| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      · push Not at hn
        have hmem : n ∈ Finset.range (2 * N + 1) := Finset.mem_range.mpr hn
        have hle_sum : |DirichletDivisorH3.oscInt ε n x T| ≤
            ∑ m ∈ Finset.range (2 * N + 1), |DirichletDivisorH3.oscInt ε m x T| :=
          Finset.single_le_sum (f := fun m => |DirichletDivisorH3.oscInt ε m x T|)
            (fun _ _ => abs_nonneg _) hmem
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have hw_nn : 0 ≤ (T / (2 * Real.pi)) ^ (2 * ε) :=
          Real.rpow_nonneg (div_nonneg (by positivity) (by positivity)) _
        have hfar_nn : 0 ≤ (2 / Real.log 2) * (T / (2 * Real.pi)) ^ (2 * ε) := by positivity
        linarith
    exact Summable.of_norm_bounded (hS_summ.mul_left _) hbound_a
  have htsum_split : (∑' n : ℕ, a n) =
      (∑ n ∈ Finset.Icc 1 N, a n) +
      (∑ n ∈ Finset.Icc (N + 1) (2 * N), a n) +
      (∑' k : ℕ, a (k + (2 * N + 1))) := by
    rw [← ha_summ.sum_add_tsum_nat_add (2 * N + 1)]
    congr 1
    have ha0 : a 0 = 0 := by simp [a]
    have hrange : Finset.range (2 * N + 1) =
        insert 0 (Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hrange, Finset.sum_insert (by simp), ha0, zero_add, Finset.sum_union hdisj]
  set m : ℕ → ℝ := fun n =>
    ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
      (((n : ℝ) * x) ^ ε * Real.sqrt (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) *
        Real.sqrt Real.pi * Real.cos (2 * (2 * Real.pi * Real.sqrt ((n : ℝ) * x)) - Real.pi / 4))
  have hmain_eq :
      (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
            Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4) =
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * ∑ n ∈ Finset.Icc 1 N, m n := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact (DirichletDivisorH3.main_term_rewrite hx0 (Finset.mem_Icc.mp hn).1).symm
  have hdiff_eq :
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑' n : ℕ, a n) -
        (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
          ∑ n ∈ Finset.Icc 1 N,
            ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
              Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4) =
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc 1 N, (a n - m n)) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc (N + 1) (2 * N), a n) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑' k : ℕ, a (k + (2 * N + 1))) := by
    rw [hmain_eq, htsum_split, Finset.sum_sub_distrib]
    ring
  have hp1 := DirichletDivisorH3.part1_bound hε hε8 hC_nonneg hC hx
  have hp2 := DirichletDivisorH3.part2_bound hε hx
  have hp3 := DirichletDivisorH3.part3_bound hε hε8 hx
  dsimp only at hp1 hp2 hp3
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
  change |(1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑' n : ℕ, a n) -
      (x ^ ((1 : ℝ) / 4) / (Real.pi * Real.sqrt 2)) *
        ∑ n ∈ Finset.Icc 1 N,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4)) *
            Real.cos (4 * Real.pi * Real.sqrt ((n : ℝ) * x) - Real.pi / 4)| ≤
    K * x ^ ((1 : ℝ) / 4 + ε)
  rw [hdiff_eq]
  have htri1 := abs_add_le
    ((1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc 1 N, (a n - m n)) +
      (1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc (N + 1) (2 * N), a n))
    ((1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑' k : ℕ, a (k + (2 * N + 1))))
  have htri2 := abs_add_le
    ((1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc 1 N, (a n - m n)))
    ((1 / (2 * Real.pi ^ 2 * x ^ ε)) * (∑ n ∈ Finset.Icc (N + 1) (2 * N), a n))
  dsimp only [K]
  linarith
end Child3

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1.H1 :=
  OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.main step_H1 step_H2 step_H3
