import OMAStatements.S_mo_273938
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proof of MO 273938: Distribution of `Xᴴ A X` (Weighted Complex Wishart)

Proves all four parts of `OMA.S_mo_273938.main`:
1. Exact MGF (eigenvalue product and determinant forms) via unitary invariance of the i.i.d.
   circularly symmetric complex Gaussian matrix and 1D Gaussian MGF factorization.
2. Exact central complex Wishart specialization when `A² = c • A` (`c > 0`).
3. Exact mean `𝔼[Xᴴ A X] = (tr(A) / M) I_N` and expected squared Frobenius norm
   `𝔼[Re tr((Xᴴ A X)²)] = (N (Re tr A)² + N² Re tr(A²)) / M²`.
4. Exact Wishart dichotomy: whenever `A` has two distinct positive eigenvalues, no Wishart
   scalar MGF `(1 - σ t)^(-r)` (`σ, r > 0`) can match `∏_k (1 - λ_k t / M)⁻¹` near `0`,
   proved by comparing derivatives of order 1, 2, 3 of the log-MGF at `0` and the sum-of-squares
   identity `2 (S₁ S₃ - S₂²) = ∑_{k,l} a_k a_l (a_k - a_l)² > 0`.
-/

namespace OMA.P_mo_273938

open MeasureTheory ProbabilityTheory Matrix Filter Topology OMA.S_mo_273938
open scoped ComplexOrder NNReal

/-! ### Section 1: 1D Standard Gaussian Integrals and Moments -/

section Gaussian1D

private lemma mgf_sq_gaussianReal {a : ℝ} (ha : a < 1) :
    ∫ t : ℝ, Real.exp ((a / 2) * t ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 - a))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
  have hexp : ∀ t : ℝ,
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) * Real.exp ((a / 2) * t ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - a) / 2) * t ^ 2) := by
    intro t
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hexp, integral_const_mul, integral_gaussian ((1 - a) / 2)]
  have h1a : 0 < 1 - a := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / ((1 - a) / 2) = (2 * Real.pi) * (1 - a)⁻¹ := by field_simp
  conv_lhs =>
    rhs
    rw [hdiv, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_inv]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_mul]

private lemma exp_neg_half_sq_bounds (x : ℝ) :
    (1 + x ^ 2 / 4) ≤ Real.exp (x ^ 2 / 4) ∧
    (1 + x ^ 2 / 8) ^ 2 ≤ Real.exp (x ^ 2 / 4) := by
  constructor
  · linarith [Real.add_one_le_exp (x ^ 2 / 4)]
  · have h : 1 + x ^ 2 / 8 ≤ Real.exp (x ^ 2 / 8) := by linarith [Real.add_one_le_exp (x ^ 2 / 8)]
    have hnonneg : 0 ≤ 1 + x ^ 2 / 8 := by positivity
    calc (1 + x ^ 2 / 8) ^ 2 ≤ (Real.exp (x ^ 2 / 8)) ^ 2 := pow_le_pow_left₀ hnonneg h 2
      _ = Real.exp (x ^ 2 / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma integrable_pow_mul_exp_neg_half_sq (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-x ^ 2 / 2)) volume := by
  have hint : Integrable (fun x : ℝ => (64 : ℝ) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 64
  refine hint.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  have hsplit : Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 4 : ℝ) * x ^ 2) * (Real.exp (x ^ 2 / 4))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1; ring
  rw [hsplit, ← mul_assoc]
  have hbd : |x| ^ k * (Real.exp (x ^ 2 / 4))⁻¹ ≤ 64 := by
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    have h1 := (exp_neg_half_sq_bounds x).1
    have h2 := (exp_neg_half_sq_bounds x).2
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    have hpow4 : |x| ^ 4 ≤ 64 * Real.exp (x ^ 2 / 4) := by
      have : |x| ^ 4 = (x ^ 2) ^ 2 := by rw [← hsq]; ring
      rw [this]
      nlinarith [sq_nonneg x]
    have hpow0 : |x| ^ 0 ≤ 64 * Real.exp (x ^ 2 / 4) := by
      simp only [pow_zero]; linarith [Real.exp_pos (x ^ 2 / 4), h1, sq_nonneg x]
    have hpow2 : |x| ^ 2 ≤ 64 * Real.exp (x ^ 2 / 4) := by
      rw [hsq]; nlinarith [sq_nonneg x]
    have hpow1 : |x| ^ 1 ≤ 64 * Real.exp (x ^ 2 / 4) := by
      have : |x| ≤ 1 + |x| ^ 2 := by nlinarith [abs_nonneg x]
      simp only [pow_one]
      have h2' : |x| ^ 2 ≤ 4 * Real.exp (x ^ 2 / 4) := by rw [hsq]; linarith
      linarith [Real.exp_pos (x ^ 2 / 4)]
    have hpow3 : |x| ^ 3 ≤ 64 * Real.exp (x ^ 2 / 4) := by
      have h3' : |x| ^ 3 ≤ 1 + |x| ^ 4 := by
        by_cases hx : |x| ≤ 1
        · have hle1 : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
          linarith [pow_nonneg (abs_nonneg x) 4]
        · push Not at hx
          have hle4 : |x| ^ 3 ≤ |x| ^ 4 := by
            have := mul_le_mul_of_nonneg_left hx.le (pow_nonneg (abs_nonneg x) 3)
            linarith [show |x| ^ 3 * |x| = |x| ^ 4 by ring]
          linarith
      have h4'' : |x| ^ 4 ≤ 64 * Real.exp (x ^ 2 / 4) - 64 := by
        have : |x| ^ 4 = (x ^ 2) ^ 2 := by rw [← hsq]; ring
        rw [this]
        nlinarith [sq_nonneg x]
      linarith
    interval_cases k <;> assumption
  have hpos : 0 ≤ Real.exp (-(1 / 4 : ℝ) * x ^ 2) := (Real.exp_pos _).le
  calc |x| ^ k * Real.exp (-(1 / 4 : ℝ) * x ^ 2) * (Real.exp (x ^ 2 / 4))⁻¹
      = (|x| ^ k * (Real.exp (x ^ 2 / 4))⁻¹) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
    _ ≤ 64 * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := mul_le_mul_of_nonneg_right hbd hpos

private lemma integrable_pow_gaussianReal (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have heq : (fun x : ℝ => x ^ k * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-x ^ 2 / 2)) := by
    ext x
    have hpdf : (gaussianPDF 0 1 x).toReal = gaussianPDFReal 0 1 x :=
      ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)
    rw [hpdf]
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    ring
  rw [heq]
  exact (integrable_pow_mul_exp_neg_half_sq k hk).const_mul _

private lemma tendsto_neg_pow_exp_zero (k : ℕ) (hk : k ≤ 3) :
    Tendsto (fun x : ℝ => -x ^ k * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ => -x ^ k * Real.exp (-x ^ 2 / 2)) atBot (𝓝 0) := by
  have hbound : ∀ x : ℝ, 1 ≤ |x| → ‖-x ^ k * Real.exp (-x ^ 2 / 2)‖ ≤ 16 / |x| := by
    intro x hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hexp : x ^ 4 / 16 ≤ Real.exp (x ^ 2 / 2) := by
      have h1 : 1 + x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := (exp_neg_half_sq_bounds x).1
      have h2 : (1 + x ^ 2 / 4) ^ 2 ≤ Real.exp (x ^ 2 / 2) := by
        calc (1 + x ^ 2 / 4) ^ 2 ≤ (Real.exp (x ^ 2 / 4)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = Real.exp (x ^ 2 / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      nlinarith [sq_nonneg x]
    have hpow : |x| ^ k * |x| ≤ x ^ 4 := by
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      have h4 : |x| ^ 4 = x ^ 4 := by
        calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [hsq]
          _ = x ^ 4 := by ring
      rw [← h4]
      have hle : |x| ^ (k + 1) ≤ |x| ^ 4 := pow_le_pow_right₀ hx (by omega)
      simpa [pow_succ] using hle
    have hne : Real.exp (-x ^ 2 / 2) = (Real.exp (x ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hne, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
      le_div_iff₀ (by linarith : 0 < |x|)]
    calc |x| ^ k * |x| ≤ x ^ 4 := hpow
      _ ≤ 16 * Real.exp (x ^ 2 / 2) := by linarith
  constructor
  · refine squeeze_zero_norm' (a := fun x : ℝ => 16 / x) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have h1 : 1 ≤ |x| := by rw [abs_of_nonneg (by linarith)]; exact hx
      simpa [abs_of_nonneg (by linarith : 0 ≤ x)] using hbound x h1
    · exact tendsto_const_nhds.div_atTop tendsto_id
  · refine squeeze_zero_norm' (a := fun x : ℝ => 16 / (-x)) ?_ ?_
    · filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
      have h1 : 1 ≤ |x| := by rw [abs_of_neg (by linarith)]; linarith
      simpa [abs_of_neg (by linarith : x < 0)] using hbound x h1
    · exact tendsto_const_nhds.div_atTop tendsto_neg_atBot_atTop

private lemma gaussianReal_moment_zero :
    ∫ _ : ℝ, (1 : ℝ) ∂gaussianReal 0 1 = 1 := by
  simp

private lemma gaussianReal_moment_one :
    ∫ t : ℝ, t ∂gaussianReal 0 1 = 0 :=
  integral_id_gaussianReal

private lemma gaussianReal_moment_two :
    ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
  have h1 : ∫ x : ℝ, (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2) = 0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -t * Real.exp (-t ^ 2 / 2))
        ((x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact ((hp.neg).div_const (2 : ℝ)).congr_deriv (by ring)
      exact (h1.mul h2.exp).congr_deriv (by ring)
    have hint : Integrable (fun x : ℝ => (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) volume := by
      have hsub : (fun x : ℝ => (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)) =
          fun x => x ^ 2 * Real.exp (-x ^ 2 / 2) - x ^ 0 * Real.exp (-x ^ 2 / 2) := by
        ext x; ring
      rw [hsub]
      exact (integrable_pow_mul_exp_neg_half_sq 2 (by omega)).sub
        (integrable_pow_mul_exp_neg_half_sq 0 (by omega))
    have ht := tendsto_neg_pow_exp_zero 1 (by omega)
    simp only [pow_one] at ht
    simpa using integral_of_hasDerivAt_of_tendsto hd hint ht.2 ht.1
  have h2 : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2) = ∫ x : ℝ, Real.exp (-x ^ 2 / 2) := by
    have hsub : ∫ x : ℝ, (x ^ 2 * Real.exp (-x ^ 2 / 2) - Real.exp (-x ^ 2 / 2)) = 0 := by
      simpa [sub_mul] using h1
    rw [integral_sub (integrable_pow_mul_exp_neg_half_sq 2 (by omega))
      (by simpa using integrable_pow_mul_exp_neg_half_sq 0 (by omega))] at hsub
    linarith
  have h3 : (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Real.exp (-x ^ 2 / 2) = 1 := by
    have h := integral_gaussianPDFReal_eq_one 0 one_ne_zero
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, integral_const_mul] at h
    exact h
  have hrew : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ 2) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-x ^ 2 / 2)) := by
    ext x; ring
  rw [hrew, integral_const_mul, h2, h3]

private lemma gaussianReal_moment_four :
    ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one]
  have h1 : ∫ x : ℝ, (x ^ 4 - 3 * x ^ 2) * Real.exp (-x ^ 2 / 2) = 0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -t ^ 3 * Real.exp (-t ^ 2 / 2))
        ((x ^ 4 - 3 * x ^ 2) * Real.exp (-x ^ 2 / 2)) x := by
      intro x
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 3) (-3 * x ^ 2) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
          simpa using hasDerivAt_pow 3 x
        exact hp.neg.congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact ((hp.neg).div_const (2 : ℝ)).congr_deriv (by ring)
      exact (h1.mul h2.exp).congr_deriv (by ring)
    have hint : Integrable (fun x : ℝ => (x ^ 4 - 3 * x ^ 2) * Real.exp (-x ^ 2 / 2)) volume := by
      have hsub : (fun x : ℝ => (x ^ 4 - 3 * x ^ 2) * Real.exp (-x ^ 2 / 2)) =
          fun x => x ^ 4 * Real.exp (-x ^ 2 / 2) - 3 * (x ^ 2 * Real.exp (-x ^ 2 / 2)) := by
        ext x; ring
      rw [hsub]
      exact (integrable_pow_mul_exp_neg_half_sq 4 (by omega)).sub
        ((integrable_pow_mul_exp_neg_half_sq 2 (by omega)).const_mul 3)
    have ht := tendsto_neg_pow_exp_zero 3 (by omega)
    simpa using integral_of_hasDerivAt_of_tendsto hd hint ht.2 ht.1
  have h2 : ∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2 / 2) =
      3 * ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2) := by
    have hsub : ∫ x : ℝ, (x ^ 4 * Real.exp (-x ^ 2 / 2) - 3 * (x ^ 2 * Real.exp (-x ^ 2 / 2))) = 0 := by
      have heq : (fun x : ℝ => (x ^ 4 - 3 * x ^ 2) * Real.exp (-x ^ 2 / 2)) =
          fun x => x ^ 4 * Real.exp (-x ^ 2 / 2) - 3 * (x ^ 2 * Real.exp (-x ^ 2 / 2)) := by
        ext x; ring
      rwa [heq] at h1
    rw [integral_sub (integrable_pow_mul_exp_neg_half_sq 4 (by omega))
      ((integrable_pow_mul_exp_neg_half_sq 2 (by omega)).const_mul 3), integral_const_mul] at hsub
    linarith
  have h3 : (Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 2) = 1 := by
    have h := gaussianReal_moment_two
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at h
    simp only [gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one, mul_one] at h
    have hrew : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ 2) =
        fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 2 * Real.exp (-x ^ 2 / 2)) := by
      ext x; ring
    rw [hrew, integral_const_mul] at h
    exact h
  have hrew : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) * x ^ 4) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 4 * Real.exp (-x ^ 2 / 2)) := by
    ext x; ring
  rw [hrew, integral_const_mul, h2]
  linarith

end Gaussian1D

/-! ### Section 2: Real Orthogonal Invariance of Product Standard Gaussians -/

section OrthogonalInvariance

private lemma pi_gaussianReal_eq_withDensity {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      volume.withDensity (fun x : ι → ℝ => ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hnonneg : ∀ x : ι → ℝ, 0 ≤ ∏ i : ι, gaussianPDFReal 0 1 (x i) :=
    fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)
  have hint : Integrable (fun x : ι → ℝ => ∏ i : ι, gaussianPDFReal 0 1 (x i)) volume :=
    Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 1
  rw [← ofReal_integral_eq_lintegral_ofReal hint.restrict (ae_of_all _ hnonneg)]
  rw [← integral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (fun x : ι → ℝ => (Set.univ.pi s).indicator
      (fun y => ∏ i : ι, gaussianPDFReal 0 1 (y i)) x) =
      fun x : ι → ℝ => ∏ i : ι, (s i).indicator (gaussianPDFReal 0 1) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, integral_fintype_prod_volume_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun t =>
    Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg 0 1 _) t]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i), gaussianReal_apply_eq_integral 0 one_ne_zero (s i)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma abs_det_eq_one_of_orthogonal (Φ : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hΦ : ∀ x : ι → ℝ, ∑ i : ι, (Φ x i) ^ 2 = ∑ i : ι, (x i) ^ 2) :
    |LinearMap.det (Φ.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| = 1 := by
  have hpol : ∀ x y : ι → ℝ, ∑ i : ι, Φ x i * Φ y i = ∑ i : ι, x i * y i := by
    intro x y
    have hxy := hΦ (x + y)
    have hx := hΦ x
    have hy := hΦ y
    have h1 : ∑ i : ι, (Φ (x + y) i) ^ 2 =
        (∑ i : ι, (Φ x i) ^ 2) + 2 * (∑ i : ι, Φ x i * Φ y i) + ∑ i : ι, (Φ y i) ^ 2 := by
      simp only [map_add, Pi.add_apply]
      have : ∀ i, (Φ x i + Φ y i) ^ 2 = (Φ x i) ^ 2 + 2 * (Φ x i * Φ y i) + (Φ y i) ^ 2 := by
        intro i; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ i : ι, ((x + y) i) ^ 2 =
        (∑ i : ι, (x i) ^ 2) + 2 * (∑ i : ι, x i * y i) + ∑ i : ι, (y i) ^ 2 := by
      simp only [Pi.add_apply]
      have : ∀ i, (x i + y i) ^ 2 = (x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2 := by
        intro i; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  set Q : Matrix ι ι ℝ := LinearMap.toMatrix' (Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  have hQ : Qᵀ * Q = 1 := by
    ext j k
    rw [Matrix.mul_apply]
    have hjk := hpol (Pi.single j 1) (Pi.single k 1)
    have hcol : ∀ (m i : ι), Q i m = Φ (Pi.single m 1) i := by
      intro m i
      simp [Q, LinearMap.toMatrix'_apply]
    simp_rw [Matrix.transpose_apply, hcol]
    rw [hjk]
    by_cases h : j = k
    · subst h
      simp [Pi.single_apply]
    · simp only [Matrix.one_apply, h, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hij : i = j
      · subst hij; simp [Ne.symm h]
      · simp [hij]
  have hdet_sq : (LinearMap.det (Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))) ^ 2 = 1 := by
    rw [← LinearMap.det_toMatrix']
    calc Q.det ^ 2 = Qᵀ.det * Q.det := by rw [Matrix.det_transpose]; ring
      _ = (Qᵀ * Q).det := (Matrix.det_mul Qᵀ Q).symm
      _ = (1 : Matrix ι ι ℝ).det := by rw [hQ]
      _ = 1 := Matrix.det_one
  have habs_phi : |LinearMap.det (Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| = 1 := by
    have : |LinearMap.det (Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))| ^ 2 = 1 := by
      rw [sq_abs]; exact hdet_sq
    nlinarith [abs_nonneg (LinearMap.det (Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)))]
  have hinv : LinearMap.det (Φ.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) *
      LinearMap.det (Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = 1 := by
    rw [← LinearMap.det_comp]
    have : (Φ.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)).comp (Φ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = LinearMap.id := by
      ext x; simp
    rw [this, LinearMap.det_id]
  have habs_mul := congrArg abs hinv
  rw [abs_mul, habs_phi, mul_one, abs_one] at habs_mul
  exact habs_mul

private lemma measurePreserving_of_orthogonal (Φ : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ))
    (hΦ : ∀ x : ι → ℝ, ∑ i : ι, (Φ x i) ^ 2 = ∑ i : ι, (x i) ^ 2) :
    MeasurePreserving Φ (Measure.pi (fun _ : ι => gaussianReal 0 1))
      (Measure.pi (fun _ : ι => gaussianReal 0 1)) := by
  let e : (ι → ℝ) ≃ₜ (ι → ℝ) := Φ.toContinuousLinearEquiv.toHomeomorph
  have he_coe : (e : (ι → ℝ) → (ι → ℝ)) = Φ := rfl
  have hmeas : Measurable Φ := by rw [← he_coe]; exact e.continuous.measurable
  have hvol : MeasurePreserving Φ volume volume := by
    refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearEquiv,
      abs_det_eq_one_of_orthogonal Φ hΦ, ENNReal.ofReal_one, one_mul]
  let ρ : (ι → ℝ) → ENNReal := fun x => ENNReal.ofReal (∏ i : ι, gaussianPDFReal 0 1 (x i))
  have hρ_inv : ∀ x : ι → ℝ, ρ (Φ x) = ρ x := by
    intro x
    simp only [ρ]
    congr 1
    have hprod : ∀ y : ι → ℝ, ∏ i : ι, gaussianPDFReal 0 1 (y i) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(∑ i : ι, (y i) ^ 2) / 2) := by
      intro y
      simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
      congr 2
      rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [hprod, hprod, hΦ x]
  rw [pi_gaussianReal_eq_withDensity]
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hemb : MeasurableEmbedding Φ := by
    rw [← he_coe]; exact e.toMeasurableEquiv.measurableEmbedding
  have hcomp := hvol.setLIntegral_comp_preimage_emb hemb ρ s
  simpa only [hρ_inv] using hcomp

end OrthogonalInvariance

/-! ### Section 3: Unitary Invariance of `complexGaussMat` -/

section UnitaryInvariance

variable {M N : ℕ}

private def toComplexMat (M N : ℕ) :
    ((Fin M × Fin N × Bool) → ℝ) ≃ₗ[ℝ] Matrix (Fin M) (Fin N) ℂ where
  toFun ω := Matrix.of fun i j => (ω (i, j, false) : ℂ) + Complex.I * (ω (i, j, true) : ℂ)
  invFun Z p := if p.2.2 then (Z p.1 p.2.1).im else (Z p.1 p.2.1).re
  map_add' ω₁ ω₂ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' c ω := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_mul, RingHom.id_apply]
    ring
  left_inv ω := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  right_inv Z := by
    ext i j
    simp only [Matrix.of_apply, Bool.false_eq_true, ↓reduceIte]
    rw [mul_comm Complex.I]
    exact Complex.re_add_im (Z i j)

private lemma complexGaussMat_eq_smul (ω : (Fin M × Fin N × Bool) → ℝ) :
    complexGaussMat M N ω =
      ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) • toComplexMat M N ω := by
  ext i j
  simp [complexGaussMat, toComplexMat]

private noncomputable def unitaryEquiv
    (U : unitaryGroup (Fin M) ℂ) (V : unitaryGroup (Fin N) ℂ) :
    ((Fin M × Fin N × Bool) → ℝ) ≃ₗ[ℝ] ((Fin M × Fin N × Bool) → ℝ) where
  toFun ω := (toComplexMat M N).symm ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * toComplexMat M N ω *
    (V : Matrix (Fin N) (Fin N) ℂ))
  invFun ω := (toComplexMat M N).symm ((U : Matrix (Fin M) (Fin M) ℂ) * toComplexMat M N ω *
    (V : Matrix (Fin N) (Fin N) ℂ)ᴴ)
  map_add' ω₁ ω₂ := by
    simp only [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c ω := by
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv ω := by
    have hU : (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp U.2
    have hV : (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp V.2
    simp only [LinearEquiv.apply_symm_apply]
    have h : (U : Matrix (Fin M) (Fin M) ℂ) * ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ *
        toComplexMat M N ω * (V : Matrix (Fin N) (Fin N) ℂ)) *
        (V : Matrix (Fin N) (Fin N) ℂ)ᴴ = toComplexMat M N ω := by
      calc (U : Matrix (Fin M) (Fin M) ℂ) * ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ *
            toComplexMat M N ω * (V : Matrix (Fin N) (Fin N) ℂ)) *
            (V : Matrix (Fin N) (Fin N) ℂ)ᴴ
          = ((U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) *
            toComplexMat M N ω *
            ((V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = toComplexMat M N ω := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    rw [h, LinearEquiv.symm_apply_apply]
  right_inv ω := by
    have hU : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp U.2
    have hV : (V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp V.2
    simp only [LinearEquiv.apply_symm_apply]
    have h : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * ((U : Matrix (Fin M) (Fin M) ℂ) *
        toComplexMat M N ω * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
        (V : Matrix (Fin N) (Fin N) ℂ) = toComplexMat M N ω := by
      calc (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * ((U : Matrix (Fin M) (Fin M) ℂ) *
            toComplexMat M N ω * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ) *
            (V : Matrix (Fin N) (Fin N) ℂ)
          = ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ)) *
            toComplexMat M N ω *
            ((V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (V : Matrix (Fin N) (Fin N) ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = toComplexMat M N ω := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    rw [h, LinearEquiv.symm_apply_apply]

private lemma complexGaussMat_unitaryEquiv
    (U : unitaryGroup (Fin M) ℂ) (V : unitaryGroup (Fin N) ℂ)
    (ω : (Fin M × Fin N × Bool) → ℝ) :
    complexGaussMat M N (unitaryEquiv U V ω) =
      (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * complexGaussMat M N ω *
        (V : Matrix (Fin N) (Fin N) ℂ) := by
  rw [complexGaussMat_eq_smul, complexGaussMat_eq_smul]
  simp only [unitaryEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, Matrix.mul_smul, Matrix.smul_mul]

private lemma sum_sq_fromComplex (Z : Matrix (Fin M) (Fin N) ℂ) :
    ∑ p : Fin M × Fin N × Bool, ((toComplexMat M N).symm Z p) ^ 2 = (Zᴴ * Z).trace.re := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [toComplexMat, LinearEquiv.coe_symm_mk, ↓reduceIte, Bool.false_eq_true,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma unitaryEquiv_orthogonal
    (U : unitaryGroup (Fin M) ℂ) (V : unitaryGroup (Fin N) ℂ)
    (ω : (Fin M × Fin N × Bool) → ℝ) :
    ∑ p : Fin M × Fin N × Bool, (unitaryEquiv U V ω p) ^ 2 =
      ∑ p : Fin M × Fin N × Bool, (ω p) ^ 2 := by
  have hU : (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp U.2
  have hV : (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp V.2
  set Z := toComplexMat M N ω
  have h1 : ∑ p : Fin M × Fin N × Bool, (ω p) ^ 2 = (Zᴴ * Z).trace.re := by
    have hω : ω = (toComplexMat M N).symm Z := (LinearEquiv.symm_apply_apply _ _).symm
    conv_lhs => rw [hω]
    exact sum_sq_fromComplex Z
  have h2 : ∑ p : Fin M × Fin N × Bool, (unitaryEquiv U V ω p) ^ 2 =
      (((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * Z * (V : Matrix (Fin N) (Fin N) ℂ))ᴴ *
        ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * Z * (V : Matrix (Fin N) (Fin N) ℂ))).trace.re :=
    sum_sq_fromComplex _
  rw [h1, h2]
  congr 1
  calc (((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * Z * (V : Matrix (Fin N) (Fin N) ℂ))ᴴ *
        ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * Z * (V : Matrix (Fin N) (Fin N) ℂ))).trace
      = ((V : Matrix (Fin N) (Fin N) ℂ)ᴴ * Zᴴ *
          ((U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) * Z *
          (V : Matrix (Fin N) (Fin N) ℂ)).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = ((V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (Zᴴ * Z) * (V : Matrix (Fin N) (Fin N) ℂ)).trace := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ((V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (Zᴴ * Z)).trace := by
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (Zᴴ * Z).trace := by rw [hV, Matrix.one_mul]

private lemma measurePreserving_unitaryEquiv
    (U : unitaryGroup (Fin M) ℂ) (V : unitaryGroup (Fin N) ℂ) :
    MeasurePreserving (unitaryEquiv U V) (stdRealGaussian M N) (stdRealGaussian M N) :=
  measurePreserving_of_orthogonal (unitaryEquiv U V) (unitaryEquiv_orthogonal U V)

private lemma integral_comp_unitaryEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : unitaryGroup (Fin M) ℂ) (V : unitaryGroup (Fin N) ℂ)
    (g : ((Fin M × Fin N × Bool) → ℝ) → E) :
    ∫ ω, g (unitaryEquiv U V ω) ∂stdRealGaussian M N = ∫ ω, g ω ∂stdRealGaussian M N := by
  let e : ((Fin M × Fin N × Bool) → ℝ) ≃ᵐ ((Fin M × Fin N × Bool) → ℝ) :=
    (unitaryEquiv U V).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  exact (measurePreserving_unitaryEquiv U V).integral_comp' (f := e) g

end UnitaryInvariance

/-! ### Section 4: Part 1 (Exact MGF) and Part 2 (Scaled Projection / Wishart) -/

section Part1_and_Part2

private lemma spectral_quadForm_trace {M N : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.IsHermitian)
    (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian)
    (ω : (Fin M × Fin N × Bool) → ℝ) :
    (T * quadForm A ω).trace =
      (diagonal (RCLike.ofReal ∘ hT.eigenvalues) *
        quadForm (diagonal (RCLike.ofReal ∘ hA.eigenvalues))
          (unitaryEquiv hA.eigenvectorUnitary hT.eigenvectorUnitary ω)).trace := by
  set U := hA.eigenvectorUnitary
  set V := hT.eigenvectorUnitary
  set DA : Matrix (Fin M) (Fin M) ℂ := diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  set DT : Matrix (Fin N) (Fin N) ℂ := diagonal (RCLike.ofReal ∘ hT.eigenvalues)
  have hAspec : A = (U : Matrix (Fin M) (Fin M) ℂ) * DA * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
    simpa [U, DA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.spectral_theorem
  have hTspec : T = (V : Matrix (Fin N) (Fin N) ℂ) * DT * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    simpa [V, DT, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hT.spectral_theorem
  simp only [quadForm, complexGaussMat_unitaryEquiv]
  rw [hAspec, hTspec]
  have h1 : (V : Matrix (Fin N) (Fin N) ℂ) * DT * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      ((complexGaussMat M N ω)ᴴ *
        ((U : Matrix (Fin M) (Fin M) ℂ) * DA * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) *
        complexGaussMat M N ω) =
      (V : Matrix (Fin N) (Fin N) ℂ) *
        (DT * ((V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (complexGaussMat M N ω)ᴴ *
          (U : Matrix (Fin M) (Fin M) ℂ)) * DA *
          ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * complexGaussMat M N ω)) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma diag_trace_re {M N : ℕ} (hM : 0 < M)
    (lam : Fin M → ℝ) (tau : Fin N → ℝ) (ω : (Fin M × Fin N × Bool) → ℝ) :
    (diagonal (RCLike.ofReal ∘ tau) *
      quadForm (diagonal (RCLike.ofReal ∘ lam)) ω).trace.re =
      ∑ p : Fin M × Fin N × Bool, (lam p.1 * tau p.2.1 / (2 * (M : ℝ))) * (ω p) ^ 2 := by
  have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have h1 : (diagonal (RCLike.ofReal ∘ tau) *
      quadForm (diagonal (RCLike.ofReal ∘ lam)) ω).trace =
      ∑ j : Fin N, ∑ k : Fin M,
        (tau j : ℂ) * (star (complexGaussMat M N ω k j) * (lam k : ℂ) * complexGaussMat M N ω k j) := by
    simp only [quadForm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    simp only [Finset.mul_sum]
  rw [h1, Complex.re_sum]
  simp_rw [Complex.re_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  have hX : complexGaussMat M N ω k j =
      ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) *
        ((ω (k, j, false) : ℂ) + Complex.I * (ω (k, j, true) : ℂ)) := rfl
  rw [hX]
  simp only [RCLike.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, mul_zero,
    zero_mul, sub_zero, add_zero, zero_add, one_mul, neg_one_mul, neg_zero]
  have hsq : (1 / Real.sqrt (2 * (M : ℝ))) * (1 / Real.sqrt (2 * (M : ℝ))) = 1 / (2 * (M : ℝ)) := by
    rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt hMpos.le]
  calc tau j * (1 / Real.sqrt (2 * (M : ℝ)) * ω (k, j, false) * lam k *
          (1 / Real.sqrt (2 * (M : ℝ)) * ω (k, j, false)) -
        1 / Real.sqrt (2 * (M : ℝ)) * -ω (k, j, true) * lam k *
          (1 / Real.sqrt (2 * (M : ℝ)) * ω (k, j, true)))
      = lam k * tau j *
          ((1 / Real.sqrt (2 * (M : ℝ))) * (1 / Real.sqrt (2 * (M : ℝ)))) *
          (ω (k, j, true) ^ 2 + ω (k, j, false) ^ 2) := by ring
    _ = lam k * tau j * (1 / (2 * (M : ℝ))) * (ω (k, j, true) ^ 2 + ω (k, j, false) ^ 2) := by
        rw [hsq]
    _ = lam k * tau j / (2 * (M : ℝ)) * ω (k, j, true) ^ 2 +
        lam k * tau j / (2 * (M : ℝ)) * ω (k, j, false) ^ 2 := by ring

private lemma det_one_sub_smul_hermitian {N : ℕ}
    (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian) (α : ℝ) :
    ((1 - (α : ℂ) • T).det).re = ∏ j : Fin N, (1 - α * hT.eigenvalues j) := by
  set V := hT.eigenvectorUnitary
  set DT : Matrix (Fin N) (Fin N) ℂ := diagonal (RCLike.ofReal ∘ hT.eigenvalues)
  have hTspec : T = (V : Matrix (Fin N) (Fin N) ℂ) * DT * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    simpa [V, DT, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hT.spectral_theorem
  have hV : (V : Matrix (Fin N) (Fin N) ℂ) * (V : Matrix (Fin N) (Fin N) ℂ)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp V.2
  have hV' : (V : Matrix (Fin N) (Fin N) ℂ)ᴴ * (V : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp V.2
  have hfactor : 1 - (α : ℂ) • T =
      (V : Matrix (Fin N) (Fin N) ℂ) *
        diagonal (fun j : Fin N => ((1 - α * hT.eigenvalues j : ℝ) : ℂ)) *
        (V : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    conv_lhs => rw [hTspec]
    have hdiag : (1 : Matrix (Fin N) (Fin N) ℂ) - (α : ℂ) • DT =
        diagonal (fun j : Fin N => ((1 - α * hT.eigenvalues j : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [DT]
      · simp [DT, hij]
    rw [← hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [hfactor, Matrix.det_mul, Matrix.det_mul, mul_comm _ (Matrix.det _), ← mul_assoc,
    ← Matrix.det_mul, hV', Matrix.det_one, one_mul, Matrix.det_diagonal, ← Complex.ofReal_prod,
    Complex.ofReal_re]

private theorem part1 (M N : ℕ) (hM : 0 < M) (_hN : 0 < N)
    (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef)
    (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian)
    (hlt : ∀ (k : Fin M) (j : Fin N),
      hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ) < 1) :
    (∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
      ∏ k : Fin M, ∏ j : Fin N,
        (1 - hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ))⁻¹) ∧
    (∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
      (∏ k : Fin M,
        ((1 - ((hA.isHermitian.eigenvalues k / (M : ℝ) : ℝ) : ℂ) • T).det).re)⁻¹) := by
  have h1 : ∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
      ∏ k : Fin M, ∏ j : Fin N,
        (1 - hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ))⁻¹ := by
    let g : ((Fin M × Fin N × Bool) → ℝ) → ℝ := fun ω =>
      Real.exp ((diagonal (RCLike.ofReal ∘ hT.eigenvalues) *
        quadForm (diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues)) ω).trace.re)
    have hspec : (fun ω => Real.exp ((T * quadForm A ω).trace.re)) =
        fun ω => g (unitaryEquiv hA.isHermitian.eigenvectorUnitary hT.eigenvectorUnitary ω) := by
      ext ω
      dsimp only [g]
      rw [spectral_quadForm_trace A hA.isHermitian T hT ω]
    rw [hspec, integral_comp_unitaryEquiv]
    dsimp only [g]
    simp_rw [diag_trace_re hM, Real.exp_sum]
    rw [stdRealGaussian, integral_fintype_prod_eq_prod
      (f := fun (p : Fin M × Fin N × Bool) (t : ℝ) =>
        Real.exp (hA.isHermitian.eigenvalues p.1 * hT.eigenvalues p.2.1 /
          (2 * (M : ℝ)) * t ^ 2))]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.prod_bool]
    have h1a : hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ) < 1 := hlt k j
    have hhalf : hA.isHermitian.eigenvalues k * hT.eigenvalues j / (2 * (M : ℝ)) =
        (hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ)) / 2 := by ring
    simp_rw [hhalf]
    rw [mgf_sq_gaussianReal h1a, ← mul_inv, Real.mul_self_sqrt (by linarith)]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp_rw [det_one_sub_smul_hermitian T hT]
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 1; ring

private theorem part2 (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef) (c : ℝ)
    (_hc : 0 < c) (hproj : A * A = (c : ℂ) • A)
    (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian)
    (hlt : ∀ j : Fin N, c * hT.eigenvalues j / (M : ℝ) < 1) :
    ∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
      (∏ j : Fin N, (1 - c * hT.eigenvalues j / (M : ℝ))⁻¹) ^
        (Finset.univ.filter (fun k : Fin M => hA.isHermitian.eigenvalues k ≠ 0)).card := by
  set lam := hA.isHermitian.eigenvalues
  have heig : ∀ k : Fin M, lam k = 0 ∨ lam k = c := by
    set U := hA.isHermitian.eigenvectorUnitary
    set DA : Matrix (Fin M) (Fin M) ℂ := diagonal (RCLike.ofReal ∘ lam)
    have hAspec : A = (U : Matrix (Fin M) (Fin M) ℂ) * DA * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
      simpa [U, DA, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hA.isHermitian.spectral_theorem
    have hU : (U : Matrix (Fin M) (Fin M) ℂ) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ = 1 :=
      mem_unitaryGroup_iff.mp U.2
    have hU' : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 :=
      mem_unitaryGroup_iff'.mp U.2
    have hDsq : DA * DA = (c : ℂ) • DA := by
      have h1 : (U : Matrix (Fin M) (Fin M) ℂ) * (DA * DA) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ =
          (U : Matrix (Fin M) (Fin M) ℂ) * ((c : ℂ) • DA) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
        calc (U : Matrix (Fin M) (Fin M) ℂ) * (DA * DA) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ
            = ((U : Matrix (Fin M) (Fin M) ℂ) * DA * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) *
              ((U : Matrix (Fin M) (Fin M) ℂ) * DA * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (U : Matrix (Fin M) (Fin M) ℂ)ᴴ,
                  hU', Matrix.one_mul]
          _ = A * A := by rw [← hAspec]
          _ = (c : ℂ) • A := hproj
          _ = (U : Matrix (Fin M) (Fin M) ℂ) * ((c : ℂ) • DA) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
                rw [hAspec, Matrix.mul_smul, Matrix.smul_mul]
      calc DA * DA
          = ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ)) * (DA * DA) *
            ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ)) := by
              rw [hU', Matrix.one_mul, Matrix.mul_one]
        _ = (U : Matrix (Fin M) (Fin M) ℂ)ᴴ *
            ((U : Matrix (Fin M) (Fin M) ℂ) * (DA * DA) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) *
            (U : Matrix (Fin M) (Fin M) ℂ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin M) (Fin M) ℂ)ᴴ *
            ((U : Matrix (Fin M) (Fin M) ℂ) * ((c : ℂ) • DA) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ) *
            (U : Matrix (Fin M) (Fin M) ℂ) := by rw [h1]
        _ = ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ)) * ((c : ℂ) • DA) *
            ((U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ)) := by
              simp only [Matrix.mul_assoc]
        _ = (c : ℂ) • DA := by rw [hU', Matrix.one_mul, Matrix.mul_one]
    intro k
    have hk := congrFun (congrFun hDsq k) k
    simp only [DA, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      smul_eq_mul, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal] at hk
    have hk_re := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hk_re
    have hfac : lam k * (lam k - c) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | hc0
    · left; exact h0
    · right; linarith
  have hlt_all : ∀ (k : Fin M) (j : Fin N), lam k * hT.eigenvalues j / (M : ℝ) < 1 := by
    intro k j
    rcases heig k with h0 | hc0
    · rw [h0]; simp
    · rw [hc0]; exact hlt j
  rw [(part1 M N hM hN A hA T hT hlt_all).1]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin M => lam k ≠ 0)]
  have hprod_nz :
      ∏ k ∈ Finset.univ.filter (fun k : Fin M => lam k ≠ 0),
        ∏ j : Fin N, (1 - lam k * hT.eigenvalues j / (M : ℝ))⁻¹ =
      (∏ j : Fin N, (1 - c * hT.eigenvalues j / (M : ℝ))⁻¹) ^
        (Finset.univ.filter (fun k : Fin M => lam k ≠ 0)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hne : lam k ≠ 0 := (Finset.mem_filter.mp hk).2
    have hkc : lam k = c := (heig k).resolve_left hne
    simp only [hkc]
  have hprod_z :
      ∏ k ∈ Finset.univ.filter (fun k : Fin M => ¬ lam k ≠ 0),
        ∏ j : Fin N, (1 - lam k * hT.eigenvalues j / (M : ℝ))⁻¹ = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hk0 : lam k = 0 := not_not.mp (Finset.mem_filter.mp hk).2
    simp [hk0]
  rw [hprod_nz, hprod_z, mul_one]

end Part1_and_Part2

/-! ### Section 5: Part 3 (Exact Mean and Second Moment) -/

section Part3_Moments

private lemma integrable_fun_add {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private lemma integrable_fun_sub {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f g : α → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma integrable_coord_mul (p q : ι) :
    Integrable (fun ω : ι → ℝ => ω p * ω q) (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have heq : (fun ω : ι → ℝ => ω p * ω q) =
      fun ω => ∏ r : ι, (if r = p then ω r else 1) * (if r = q then ω r else 1) := by
    ext ω
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  rw [heq]
  refine Integrable.fintype_prod
    (f := fun r t => (if r = p then t else 1) * (if r = q then t else 1))
    (μ := fun _ => gaussianReal 0 1) fun r => ?_
  let f : ℝ → ℝ := fun t => (if r = p then t else 1) * (if r = q then t else 1)
  change Integrable f (gaussianReal 0 1)
  have hf : f = fun t => t ^ ((if r = p then 1 else 0) + (if r = q then 1 else 0)) := by
    ext t
    dsimp only [f]
    split_ifs <;> ring
  rw [hf]
  exact integrable_pow_gaussianReal _ (by split_ifs <;> omega)

private lemma integral_coord_mul (p q : ι) :
    ∫ ω : ι → ℝ, ω p * ω q ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      if p = q then 1 else 0 := by
  have heq : (fun ω : ι → ℝ => ω p * ω q) =
      fun ω => ∏ r : ι, (if r = p then ω r else 1) * (if r = q then ω r else 1) := by
    ext ω
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  rw [heq, integral_fintype_prod_eq_prod
    (f := fun r t => (if r = p then t else 1) * (if r = q then t else 1))]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun r _ => ?_
    by_cases hr : r = p
    · subst hr
      simp only [↓reduceIte]
      simpa [sq] using gaussianReal_moment_two
    · simp [hr]
  · simp only [hpq, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    simp [hpq]

private lemma integrable_coord_quad (p₁ p₂ p₃ p₄ : ι) :
    Integrable (fun ω : ι → ℝ => ω p₁ * ω p₂ * ω p₃ * ω p₄)
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have heq : (fun ω : ι → ℝ => ω p₁ * ω p₂ * ω p₃ * ω p₄) =
      fun ω => ∏ r : ι, ((if r = p₁ then ω r else 1) * (if r = p₂ then ω r else 1) *
        (if r = p₃ then ω r else 1) * (if r = p₄ then ω r else 1)) := by
    ext ω
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [heq]
  refine Integrable.fintype_prod
    (f := fun r t => (if r = p₁ then t else 1) * (if r = p₂ then t else 1) *
      (if r = p₃ then t else 1) * (if r = p₄ then t else 1))
    (μ := fun _ => gaussianReal 0 1) fun r => ?_
  let f : ℝ → ℝ := fun t => (if r = p₁ then t else 1) * (if r = p₂ then t else 1) *
    (if r = p₃ then t else 1) * (if r = p₄ then t else 1)
  change Integrable f (gaussianReal 0 1)
  have hf : f = fun t => t ^ ((if r = p₁ then 1 else 0) + (if r = p₂ then 1 else 0) +
      (if r = p₃ then 1 else 0) + (if r = p₄ then 1 else 0)) := by
    ext t
    dsimp only [f]
    split_ifs <;> ring
  have hk : (if r = p₁ then 1 else 0) + (if r = p₂ then 1 else 0) +
      (if r = p₃ then 1 else 0) + (if r = p₄ then 1 else 0) ≤ 4 := by
    split_ifs <;> omega
  rw [hf]
  exact integrable_pow_gaussianReal _ hk

private lemma integral_coord_quad_zero_of_unique (p₁ p₂ p₃ p₄ : ι)
    (h2 : p₁ ≠ p₂) (h3 : p₁ ≠ p₃) (h4 : p₁ ≠ p₄) :
    ∫ ω : ι → ℝ, ω p₁ * ω p₂ * ω p₃ * ω p₄ ∂(Measure.pi fun _ : ι => gaussianReal 0 1) = 0 := by
  have heq : (fun ω : ι → ℝ => ω p₁ * ω p₂ * ω p₃ * ω p₄) =
      fun ω => ∏ r : ι, ((if r = p₁ then ω r else 1) * (if r = p₂ then ω r else 1) *
        (if r = p₃ then ω r else 1) * (if r = p₄ then ω r else 1)) := by
    ext ω
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [heq, integral_fintype_prod_eq_prod
    (f := fun r t => (if r = p₁ then t else 1) * (if r = p₂ then t else 1) *
      (if r = p₃ then t else 1) * (if r = p₄ then t else 1))]
  refine Finset.prod_eq_zero (Finset.mem_univ p₁) ?_
  simp [h2, h3, h4]

private lemma integral_coord_sq_mul_sq (p q : ι) :
    ∫ ω : ι → ℝ, (ω p) ^ 2 * (ω q) ^ 2 ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      if p = q then 3 else 1 := by
  have heq : (fun ω : ι → ℝ => (ω p) ^ 2 * (ω q) ^ 2) =
      fun ω => ∏ r : ι, (if r = p then (ω r) ^ 2 else 1) * (if r = q then (ω r) ^ 2 else 1) := by
    ext ω
    rw [Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  rw [heq, integral_fintype_prod_eq_prod
    (f := fun r t => (if r = p then t ^ 2 else 1) * (if r = q then t ^ 2 else 1))]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    have hprod : ∏ r : ι, ∫ t : ℝ, (if r = p then t ^ 2 else 1) * (if r = p then t ^ 2 else 1)
          ∂gaussianReal 0 1 =
        ∏ r : ι, (if r = p then (3 : ℝ) else 1) := by
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hr : r = p
      · subst hr
        simp only [↓reduceIte]
        have h4 : (fun t : ℝ => t ^ 2 * t ^ 2) = fun t => t ^ 4 := by ext t; ring
        rw [h4, gaussianReal_moment_four]
      · simp [hr]
    rw [hprod]
    simp
  · simp only [hpq, ↓reduceIte]
    refine Finset.prod_eq_one fun r _ => ?_
    by_cases hrp : r = p
    · subst hrp
      simp [hpq, gaussianReal_moment_two]
    · by_cases hrq : r = q
      · subst hrq
        simp [hrp, gaussianReal_moment_two]
      · simp [hrp, hrq]

private lemma integral_complexGaussMat_entry_mul {M N : ℕ} (hM : 0 < M)
    (i j : Fin M) (r s : Fin N) :
    Integrable (fun ω => star (complexGaussMat M N ω i r) * complexGaussMat M N ω j s)
      (stdRealGaussian M N) ∧
    ∫ ω, star (complexGaussMat M N ω i r) * complexGaussMat M N ω j s ∂stdRealGaussian M N =
      if i = j ∧ r = s then (1 : ℂ) / (M : ℂ) else 0 := by
  have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsq : ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) =
      ((1 / (2 * (M : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt hMpos.le]
  have hexpand : ∀ ω, star (complexGaussMat M N ω i r) * complexGaussMat M N ω j s =
      ((1 / (2 * (M : ℝ)) : ℝ) : ℂ) *
        ((((ω (i, r, false) * ω (j, s, false) : ℝ) : ℂ) +
          ((ω (i, r, true) * ω (j, s, true) : ℝ) : ℂ)) +
         Complex.I * (((ω (i, r, false) * ω (j, s, true) : ℝ) : ℂ) -
          ((ω (i, r, true) * ω (j, s, false) : ℝ) : ℂ))) := by
    intro ω
    have h1 : complexGaussMat M N ω i r =
        ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) *
          ((ω (i, r, false) : ℂ) + Complex.I * (ω (i, r, true) : ℂ)) := rfl
    have h2 : complexGaussMat M N ω j s =
        ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) *
          ((ω (j, s, false) : ℂ) + Complex.I * (ω (j, s, true) : ℂ)) := rfl
    rw [h1, h2]
    simp only [RCLike.star_def, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_mul]
    have : (((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) *
          ((ω (i, r, false) : ℂ) + -Complex.I * (ω (i, r, true) : ℂ))) *
        (((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) *
          ((ω (j, s, false) : ℂ) + Complex.I * (ω (j, s, true) : ℂ))) =
        (((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) * ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ)) *
          ((((ω (i, r, false) : ℂ) * (ω (j, s, false) : ℂ)) +
            ((ω (i, r, true) : ℂ) * (ω (j, s, true) : ℂ))) +
           Complex.I * (((ω (i, r, false) : ℂ) * (ω (j, s, true) : ℂ)) -
            ((ω (i, r, true) : ℂ) * (ω (j, s, false) : ℂ)))) := by
      linear_combination -(↑(1 / √(2 * ↑M)) ^ 2 * ↑(ω (i, r, true)) * ↑(ω (j, s, true))) *
        Complex.I_sq
    rw [this, hsq]
  have hint_c : ∀ p q : Fin M × Fin N × Bool,
      Integrable (fun ω => ((ω p * ω q : ℝ) : ℂ)) (stdRealGaussian M N) := fun p q =>
    Complex.ofRealCLM.integrable_comp (integrable_coord_mul p q)
  have hint_all : Integrable (fun ω => star (complexGaussMat M N ω i r) * complexGaussMat M N ω j s)
      (stdRealGaussian M N) := by
    simp_rw [hexpand]
    exact (integrable_fun_add (integrable_fun_add (hint_c _ _) (hint_c _ _))
      ((integrable_fun_sub (hint_c _ _) (hint_c _ _)).const_mul Complex.I)).const_mul _
  refine ⟨hint_all, ?_⟩
  simp_rw [hexpand]
  rw [integral_const_mul,
    integral_add (integrable_fun_add (hint_c _ _) (hint_c _ _))
      ((integrable_fun_sub (hint_c _ _) (hint_c _ _)).const_mul _),
    integral_add (hint_c _ _) (hint_c _ _), integral_const_mul,
    integral_sub (hint_c _ _) (hint_c _ _)]
  have hcoe : ∀ p q : Fin M × Fin N × Bool,
      ∫ ω, ((ω p * ω q : ℝ) : ℂ) ∂stdRealGaussian M N =
        ((if p = q then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    intro p q
    have h1 := Complex.ofRealCLM.integral_comp_comm (integrable_coord_mul p q)
    simpa [stdRealGaussian, integral_coord_mul] using h1
  rw [hcoe, hcoe, hcoe, hcoe]
  have hft : (i, r, false) ≠ (j, s, true) := by simp
  have htf : (i, r, true) ≠ (j, s, false) := by simp
  simp only [hft, htf, ↓reduceIte, Complex.ofReal_zero, sub_self, mul_zero, add_zero]
  by_cases h : i = j ∧ r = s
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte, Complex.ofReal_one]
    push_cast
    field_simp [hMne]
    ring
  · have h1 : (i, r, false) ≠ (j, s, false) := fun heq => h ⟨congrArg Prod.fst heq,
      congrArg (fun p => p.2.1) heq⟩
    have h2 : (i, r, true) ≠ (j, s, true) := fun heq => h ⟨congrArg Prod.fst heq,
      congrArg (fun p => p.2.1) heq⟩
    simp [h, h1, h2]

private lemma part3_mean {M N : ℕ} (hM : 0 < M)
    (A : Matrix (Fin M) (Fin M) ℂ) (r s : Fin N) :
    ∫ ω, quadForm A ω r s ∂stdRealGaussian M N =
      if r = s then A.trace / (M : ℂ) else 0 := by
  have hexpand : ∀ ω, quadForm A ω r s =
      ∑ i : Fin M, ∑ j : Fin M,
        A i j * (star (complexGaussMat M N ω i r) * complexGaussMat M N ω j s) := by
    intro ω
    simp only [quadForm, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integral_complexGaussMat_entry_mul hM i j r s).1.const_mul (A i j)]
  have hinner : ∀ i : Fin M,
      ∫ ω, ∑ j : Fin M, A i j * (star (complexGaussMat M N ω i r) * complexGaussMat M N ω j s)
        ∂stdRealGaussian M N =
      if r = s then A i i * ((1 : ℂ) / (M : ℂ)) else 0 := by
    intro i
    rw [integral_finsetSum _ fun j _ =>
      (integral_complexGaussMat_entry_mul hM i j r s).1.const_mul (A i j)]
    simp_rw [integral_const_mul, (integral_complexGaussMat_entry_mul hM i _ r s).2]
    by_cases hrs : r = s
    · subst hrs
      simp only [and_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ]
    · simp [hrs]
  simp_rw [hinner]
  by_cases hrs : r = s
  · subst hrs
    simp only [↓reduceIte, mul_one_div, ← Finset.sum_div]
    rfl
  · simp [hrs]

private lemma integral_Z4_re {M N : ℕ} (k l : Fin M) (r s : Fin N) :
    Integrable (fun ω : (Fin M × Fin N × Bool) → ℝ =>
      (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
        ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
        star ((ω (l, s, false) : ℂ) + Complex.I * (ω (l, s, true) : ℂ)) *
        ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ))).re)
      (stdRealGaussian M N) ∧
    ∫ ω : (Fin M × Fin N × Bool) → ℝ,
      (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
        ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
        star ((ω (l, s, false) : ℂ) + Complex.I * (ω (l, s, true) : ℂ)) *
        ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ))).re
      ∂stdRealGaussian M N =
      if k = l then (if r = s then 8 else 4) else (if r = s then 4 else 0) := by
  have hexpand : ∀ ω : (Fin M × Fin N × Bool) → ℝ,
      (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
        ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
        star ((ω (l, s, false) : ℂ) + Complex.I * (ω (l, s, true) : ℂ)) *
        ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ))).re =
      (((ω (k, r, false) * ω (k, s, false) * ω (l, s, false) * ω (l, r, false) +
         ω (k, r, false) * ω (k, s, false) * ω (l, s, true) * ω (l, r, true)) +
        (ω (k, r, true) * ω (k, s, true) * ω (l, s, false) * ω (l, r, false) +
         ω (k, r, true) * ω (k, s, true) * ω (l, s, true) * ω (l, r, true))) +
       ((ω (k, r, false) * ω (k, s, true) * ω (l, s, true) * ω (l, r, false) -
         ω (k, r, false) * ω (k, s, true) * ω (l, s, false) * ω (l, r, true)) +
        (ω (k, r, true) * ω (k, s, false) * ω (l, s, false) * ω (l, r, true) -
         ω (k, r, true) * ω (k, s, false) * ω (l, s, true) * ω (l, r, false)))) := by
    intro ω
    simp only [RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  have hq : ∀ p₁ p₂ p₃ p₄ : Fin M × Fin N × Bool,
      Integrable (fun ω => ω p₁ * ω p₂ * ω p₃ * ω p₄) (stdRealGaussian M N) :=
    fun p₁ p₂ p₃ p₄ => integrable_coord_quad p₁ p₂ p₃ p₄
  have hsq_int : ∀ p q : Fin M × Fin N × Bool,
      Integrable (fun ω => ω p ^ 2 * ω q ^ 2) (stdRealGaussian M N) := fun p q => by
    have h := hq p p q q
    have heq : (fun ω : (Fin M × Fin N × Bool) → ℝ => ω p ^ 2 * ω q ^ 2) =
        fun ω => ω p * ω p * ω q * ω q := by ext ω; ring
    rwa [heq]
  have hint : Integrable (fun ω : (Fin M × Fin N × Bool) → ℝ =>
      (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
        ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
        star ((ω (l, s, false) : ℂ) + Complex.I * (ω (l, s, true) : ℂ)) *
        ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ))).re)
      (stdRealGaussian M N) := by
    simp_rw [hexpand]
    exact integrable_fun_add
      (integrable_fun_add (integrable_fun_add (hq _ _ _ _) (hq _ _ _ _))
        (integrable_fun_add (hq _ _ _ _) (hq _ _ _ _)))
      (integrable_fun_add (integrable_fun_sub (hq _ _ _ _) (hq _ _ _ _))
        (integrable_fun_sub (hq _ _ _ _) (hq _ _ _ _)))
  refine ⟨hint, ?_⟩
  by_cases hkl : k = l
  · subst hkl
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      have hsimp : ∀ ω : (Fin M × Fin N × Bool) → ℝ,
          (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ))).re =
          (ω (k, r, false) ^ 2 * ω (k, r, false) ^ 2 +
           ω (k, r, true) ^ 2 * ω (k, r, true) ^ 2) +
          2 * (ω (k, r, false) ^ 2 * ω (k, r, true) ^ 2) := by
        intro ω; rw [hexpand ω]; ring
      simp_rw [hsimp]
      rw [integral_add (integrable_fun_add (hsq_int _ _) (hsq_int _ _)) ((hsq_int _ _).const_mul 2),
        integral_add (hsq_int _ _) (hsq_int _ _), integral_const_mul]
      rw [stdRealGaussian, integral_coord_sq_mul_sq, integral_coord_sq_mul_sq,
        integral_coord_sq_mul_sq]
      simp
      norm_num
    · simp only [hrs, ↓reduceIte]
      have hsimp : ∀ ω : (Fin M × Fin N × Bool) → ℝ,
          (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
            star ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
            ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ))).re =
          (ω (k, r, false) ^ 2 * ω (k, s, false) ^ 2 +
           ω (k, r, false) ^ 2 * ω (k, s, true) ^ 2) +
          (ω (k, r, true) ^ 2 * ω (k, s, false) ^ 2 +
           ω (k, r, true) ^ 2 * ω (k, s, true) ^ 2) := by
        intro ω; rw [hexpand ω]; ring
      simp_rw [hsimp]
      rw [integral_add (integrable_fun_add (hsq_int _ _) (hsq_int _ _))
          (integrable_fun_add (hsq_int _ _) (hsq_int _ _)),
        integral_add (hsq_int _ _) (hsq_int _ _), integral_add (hsq_int _ _) (hsq_int _ _)]
      rw [stdRealGaussian, integral_coord_sq_mul_sq, integral_coord_sq_mul_sq,
        integral_coord_sq_mul_sq, integral_coord_sq_mul_sq]
      simp [hrs]
      norm_num
  · by_cases hrs : r = s
    · subst hrs
      simp only [hkl, ↓reduceIte]
      have hsimp : ∀ ω : (Fin M × Fin N × Bool) → ℝ,
          (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            star ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ)) *
            ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ))).re =
          (ω (k, r, false) ^ 2 * ω (l, r, false) ^ 2 +
           ω (k, r, false) ^ 2 * ω (l, r, true) ^ 2) +
          (ω (k, r, true) ^ 2 * ω (l, r, false) ^ 2 +
           ω (k, r, true) ^ 2 * ω (l, r, true) ^ 2) := by
        intro ω; rw [hexpand ω]; ring
      simp_rw [hsimp]
      rw [integral_add (integrable_fun_add (hsq_int _ _) (hsq_int _ _))
          (integrable_fun_add (hsq_int _ _) (hsq_int _ _)),
        integral_add (hsq_int _ _) (hsq_int _ _), integral_add (hsq_int _ _) (hsq_int _ _)]
      rw [stdRealGaussian, integral_coord_sq_mul_sq, integral_coord_sq_mul_sq,
        integral_coord_sq_mul_sq, integral_coord_sq_mul_sq]
      simp [hkl]
      norm_num
    · simp only [hkl, hrs, ↓reduceIte]
      simp_rw [hexpand]
      rw [integral_add
        (integrable_fun_add (integrable_fun_add (hq _ _ _ _) (hq _ _ _ _))
          (integrable_fun_add (hq _ _ _ _) (hq _ _ _ _)))
        (integrable_fun_add (integrable_fun_sub (hq _ _ _ _) (hq _ _ _ _))
          (integrable_fun_sub (hq _ _ _ _) (hq _ _ _ _))),
        integral_add (integrable_fun_add (hq _ _ _ _) (hq _ _ _ _))
          (integrable_fun_add (hq _ _ _ _) (hq _ _ _ _)),
        integral_add (hq _ _ _ _) (hq _ _ _ _),
        integral_add (hq _ _ _ _) (hq _ _ _ _),
        integral_add (integrable_fun_sub (hq _ _ _ _) (hq _ _ _ _))
          (integrable_fun_sub (hq _ _ _ _) (hq _ _ _ _)),
        integral_sub (hq _ _ _ _) (hq _ _ _ _),
        integral_sub (hq _ _ _ _) (hq _ _ _ _)]
      have hz : ∀ (b₁ b₂ b₃ b₄ : Bool),
          ∫ ω : (Fin M × Fin N × Bool) → ℝ,
            ω (k, r, b₁) * ω (k, s, b₂) * ω (l, s, b₃) * ω (l, r, b₄) ∂stdRealGaussian M N = 0 := by
        intro b₁ b₂ b₃ b₄
        exact integral_coord_quad_zero_of_unique _ _ _ _
          (by simp [hrs]) (by simp [hkl]) (by simp [hkl])
      simp only [hz, add_zero, sub_zero]

private lemma part3_second_moment {M N : ℕ} (hM : 0 < M)
    (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef) :
    ∫ ω, ((quadForm A ω * quadForm A ω).trace.re) ∂stdRealGaussian M N =
      ((N : ℝ) * (A.trace.re) ^ 2 + (N : ℝ) ^ 2 * ((A * A).trace.re)) / ((M : ℝ) ^ 2) := by
  set lam := hA.isHermitian.eigenvalues
  set U := hA.isHermitian.eigenvectorUnitary
  set DA : Matrix (Fin M) (Fin M) ℂ := diagonal (RCLike.ofReal ∘ lam)
  have hAspec : A = (U : Matrix (Fin M) (Fin M) ℂ) * DA * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
    simpa [U, DA, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.isHermitian.spectral_theorem
  have hU' : (U : Matrix (Fin M) (Fin M) ℂ)ᴴ * (U : Matrix (Fin M) (Fin M) ℂ) = 1 :=
    mem_unitaryGroup_iff'.mp U.2
  have hquad_eq : ∀ ω : (Fin M × Fin N × Bool) → ℝ,
      quadForm A ω = quadForm DA (unitaryEquiv U (1 : unitaryGroup (Fin N) ℂ) ω) := by
    intro ω
    have h1 : ((1 : unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = 1 := rfl
    simp only [quadForm, complexGaussMat_unitaryEquiv, h1, Matrix.mul_one]
    rw [hAspec]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hred : ∫ ω, ((quadForm A ω * quadForm A ω).trace.re) ∂stdRealGaussian M N =
      ∫ ω, ((quadForm DA ω * quadForm DA ω).trace.re) ∂stdRealGaussian M N := by
    simp_rw [hquad_eq]
    exact integral_comp_unitaryEquiv U (1 : unitaryGroup (Fin N) ℂ)
      (fun ω => (quadForm DA ω * quadForm DA ω).trace.re)
  rw [hred]
  have hMpos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hexpand : ∀ ω, (quadForm DA ω * quadForm DA ω).trace.re =
      ∑ r : Fin N, ∑ s : Fin N, ∑ k : Fin M, ∑ l : Fin M,
        (lam k * lam l / (4 * (M : ℝ) ^ 2)) *
          (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
            star ((ω (l, s, false) : ℂ) + Complex.I * (ω (l, s, true) : ℂ)) *
            ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ))).re := by
    intro ω
    simp only [quadForm, DA, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    simp only [mul_ite, mul_zero, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
    simp only [Finset.sum_mul, Finset.mul_sum, Complex.re_sum, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hX : ∀ (i : Fin M) (j : Fin N), complexGaussMat M N ω i j =
        ((1 / Real.sqrt (2 * (M : ℝ)) : ℝ) : ℂ) *
          ((ω (i, j, false) : ℂ) + Complex.I * (ω (i, j, true) : ℂ)) := fun _ _ => rfl
    rw [hX k r, hX k s, hX l s, hX l r]
    simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
    set c : ℝ := 1 / Real.sqrt (2 * (M : ℝ))
    have hc4 : c * c * c * c = 1 / (4 * (M : ℝ) ^ 2) := by
      have hc2 : c * c = 1 / (2 * (M : ℝ)) := by
        dsimp only [c]
        rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt hMpos.le]
      calc c * c * c * c = (c * c) * (c * c) := by ring
        _ = (1 / (2 * (M : ℝ))) * (1 / (2 * (M : ℝ))) := by rw [hc2]
        _ = 1 / (4 * (M : ℝ) ^ 2) := by ring
    set a1 : ℂ := (ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)
    set a2 : ℂ := (ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)
    set a3 : ℂ := (ω (l, s, false) : ℂ) + Complex.I * (ω (l, s, true) : ℂ)
    set a4 : ℂ := (ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ)
    have hsc : ((lam k * lam l / (4 * (M : ℝ) ^ 2) : ℝ) : ℂ) =
        (lam k : ℂ) * (lam l : ℂ) * ((c : ℂ) * (c : ℂ) * (c : ℂ) * (c : ℂ)) := by
      have hreal : lam k * lam l / (4 * (M : ℝ) ^ 2) = lam k * lam l * (c * c * c * c) := by
        rw [hc4]; ring
      rw [hreal]
      push_cast; ring
    have hfac : ((c : ℂ) * (starRingEnd ℂ) a4 * (lam l : ℂ) * ((c : ℂ) * a3)) *
        ((c : ℂ) * (starRingEnd ℂ) a2 * (lam k : ℂ) * ((c : ℂ) * a1)) =
        (((lam k * lam l / (4 * (M : ℝ) ^ 2) : ℝ) : ℂ)) *
          (starRingEnd ℂ) ((starRingEnd ℂ) a1 * a2 * (starRingEnd ℂ) a3 * a4) := by
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [hsc]; ring
    rw [hfac, Complex.re_ofReal_mul, Complex.conj_re]
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (integral_Z4_re k l r s).1.const_mul _]
  have hsum_eval : ∀ r s : Fin N,
      ∫ ω, ∑ k : Fin M, ∑ l : Fin M,
        (lam k * lam l / (4 * (M : ℝ) ^ 2)) *
          (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
            star ((ω (l, s, false) : ℂ) + Complex.I * (ω (l, s, true) : ℂ)) *
            ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ))).re
        ∂stdRealGaussian M N =
      ∑ k : Fin M, ∑ l : Fin M,
        (lam k * lam l / (4 * (M : ℝ) ^ 2)) *
          (if k = l then (if r = s then 8 else 4) else (if r = s then 4 else 0)) := by
    intro r s
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      (integral_Z4_re k l r s).1.const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (integral_Z4_re k l r s).1.const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, (integral_Z4_re k l r s).2]
  have hinner_r : ∀ r : Fin N,
      ∫ ω, ∑ s : Fin N, ∑ k : Fin M, ∑ l : Fin M,
        (lam k * lam l / (4 * (M : ℝ) ^ 2)) *
          (star ((ω (k, r, false) : ℂ) + Complex.I * (ω (k, r, true) : ℂ)) *
            ((ω (k, s, false) : ℂ) + Complex.I * (ω (k, s, true) : ℂ)) *
            star ((ω (l, s, false) : ℂ) + Complex.I * (ω (l, s, true) : ℂ)) *
            ((ω (l, r, false) : ℂ) + Complex.I * (ω (l, r, true) : ℂ))).re
        ∂stdRealGaussian M N =
      ∑ s : Fin N, ∑ k : Fin M, ∑ l : Fin M,
        (lam k * lam l / (4 * (M : ℝ) ^ 2)) *
          (if k = l then (if r = s then 8 else 4) else (if r = s then 4 else 0)) := by
    intro r
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => (integral_Z4_re k l r s).1.const_mul _]
    exact Finset.sum_congr rfl fun s _ => hsum_eval r s
  simp_rw [hinner_r]
  have hsplit : ∀ (r s : Fin N) (k l : Fin M),
      (lam k * lam l / (4 * (M : ℝ) ^ 2)) *
        (if k = l then (if r = s then 8 else 4) else (if r = s then 4 else 0)) =
      (if r = s then lam k * lam l / (M : ℝ) ^ 2 else 0) +
      (if k = l then lam k * lam l / (M : ℝ) ^ 2 else 0) := by
    intro r s k l
    by_cases hkl : k = l <;> by_cases hrs : r = s <;> simp [hkl, hrs] <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hterm1 : (∑ r : Fin N, ∑ s : Fin N, ∑ k : Fin M, ∑ l : Fin M,
      if r = s then lam k * lam l / (M : ℝ) ^ 2 else 0) =
      (N : ℝ) * (∑ k : Fin M, lam k) ^ 2 / (M : ℝ) ^ 2 := by
    have hs : ∀ r : Fin N, (∑ s : Fin N, ∑ k : Fin M, ∑ l : Fin M,
        if r = s then lam k * lam l / (M : ℝ) ^ 2 else 0) =
        (∑ k : Fin M, lam k) ^ 2 / (M : ℝ) ^ 2 := by
      intro r
      have h1 : ∀ s : Fin N, (∑ k : Fin M, ∑ l : Fin M,
          if r = s then lam k * lam l / (M : ℝ) ^ 2 else 0) =
          if r = s then ∑ k : Fin M, ∑ l : Fin M, lam k * lam l / (M : ℝ) ^ 2 else 0 := by
        intro s; split_ifs <;> simp
      simp_rw [h1]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_div,
        ← Finset.mul_sum, ← Finset.sum_mul, sq]
    simp_rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hterm2 : (∑ _r : Fin N, ∑ _s : Fin N, ∑ k : Fin M, ∑ l : Fin M,
      if k = l then lam k * lam l / (M : ℝ) ^ 2 else 0) =
      (N : ℝ) ^ 2 * (∑ k : Fin M, lam k ^ 2) / (M : ℝ) ^ 2 := by
    have hk : (∑ k : Fin M, ∑ l : Fin M,
        if k = l then lam k * lam l / (M : ℝ) ^ 2 else 0) =
        (∑ k : Fin M, lam k ^ 2) / (M : ℝ) ^ 2 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← sq, Finset.sum_div]
    simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hterm1, hterm2]
  have htrA : A.trace.re = ∑ k : Fin M, lam k := by
    rw [hAspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    simp [DA, Matrix.trace]
  have htrA2 : (A * A).trace.re = ∑ k : Fin M, lam k ^ 2 := by
    have hA2 : A * A = (U : Matrix (Fin M) (Fin M) ℂ) * (DA * DA) * (U : Matrix (Fin M) (Fin M) ℂ)ᴴ := by
      rw [hAspec]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix (Fin M) (Fin M) ℂ)ᴴ, hU', Matrix.one_mul]
    rw [hA2, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    simp [DA, Matrix.trace, Matrix.diagonal_mul_diagonal, sq]
  rw [htrA, htrA2]
  ring

end Part3_Moments

/-! ### Section 6: Part 4 (Exact Wishart Dichotomy) -/

section Part4_Dichotomy

private lemma hasDerivAt_neg_log_one_sub (a t : ℝ) (hpos : 0 < 1 - a * t) :
    HasDerivAt (fun s : ℝ => -Real.log (1 - a * s)) (a * (1 - a * t)⁻¹) t := by
  have hlin : HasDerivAt (fun s : ℝ => 1 - a * s) (-a) t := by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    simpa using h1.const_sub 1
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 - a * s)) (-a / (1 - a * t)) t :=
    hlin.log hpos.ne'
  exact hlog.neg.congr_deriv (by field_simp [hpos.ne'])

private lemma hasDerivAt_inv_one_sub (a t : ℝ) (hpos : 0 < 1 - a * t) :
    HasDerivAt (fun s : ℝ => a * (1 - a * s)⁻¹) (a ^ 2 * ((1 - a * t) ^ 2)⁻¹) t := by
  have hlin : HasDerivAt (fun s : ℝ => 1 - a * s) (-a) t := by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    simpa using h1.const_sub 1
  have hinv := (hlin.inv hpos.ne').const_mul a
  exact hinv.congr_deriv (by field_simp [hpos.ne'])

private lemma hasDerivAt_inv_sq_one_sub (a t : ℝ) (hpos : 0 < 1 - a * t) :
    HasDerivAt (fun s : ℝ => a ^ 2 * ((1 - a * s) ^ 2)⁻¹)
      (2 * a ^ 3 * ((1 - a * t) ^ 3)⁻¹) t := by
  have hlin : HasDerivAt (fun s : ℝ => 1 - a * s) (-a) t := by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by simpa using (hasDerivAt_id t).const_mul a
    simpa using h1.const_sub 1
  have hsq : HasDerivAt (fun s : ℝ => (1 - a * s) ^ 2) (2 * (1 - a * t) * (-a)) t := by
    have hp := hlin.fun_pow 2
    exact hp.congr_deriv (by ring)
  have hinv := (hsq.inv (pow_ne_zero 2 hpos.ne')).const_mul (a ^ 2)
  exact hinv.congr_deriv (by field_simp [hpos.ne'])

private theorem part4 (M : ℕ) (hM : 0 < M)
    (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef)
    (hdist : ∃ k₁ k₂ : Fin M,
      0 < hA.isHermitian.eigenvalues k₁ ∧
      0 < hA.isHermitian.eigenvalues k₂ ∧
      hA.isHermitian.eigenvalues k₁ ≠ hA.isHermitian.eigenvalues k₂) :
    ¬ ∃ (σ r δ : ℝ), 0 < σ ∧ 0 < r ∧ 0 < δ ∧
      ∀ t : ℝ, |t| < δ →
        (∏ k : Fin M, (1 - hA.isHermitian.eigenvalues k * t / (M : ℝ))⁻¹) =
          (1 - σ * t) ^ (-r) := by
  rintro ⟨σ, r, δ, hσ, hr, hδ, heq⟩
  set a : Fin M → ℝ := fun k => hA.isHermitian.eigenvalues k / (M : ℝ)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ha_nonneg : ∀ k : Fin M, 0 ≤ a k := fun k =>
    div_nonneg (hA.eigenvalues_nonneg k) hMpos.le
  set B : ℝ := σ + ∑ k : Fin M, a k
  have hB : 0 < B := by
    have hsum : 0 ≤ ∑ k : Fin M, a k := Finset.sum_nonneg fun k _ => ha_nonneg k
    linarith
  set δ' : ℝ := min δ (1 / (2 * B))
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hpos_σ : ∀ t : ℝ, |t| < δ' → 0 < 1 - σ * t := by
    intro t ht
    have h1 : |t| < 1 / (2 * B) := lt_of_lt_of_le ht (min_le_right _ _)
    have h2 : σ * t ≤ σ * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) hσ.le
    have h3 : σ * |t| < σ * (1 / (2 * B)) := mul_lt_mul_of_pos_left h1 hσ
    have h4 : σ ≤ B := by
      have : 0 ≤ ∑ k : Fin M, a k := Finset.sum_nonneg fun k _ => ha_nonneg k
      linarith
    have h5 : σ * (1 / (2 * B)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hpos_a : ∀ (k : Fin M) (t : ℝ), |t| < δ' → 0 < 1 - a k * t := by
    intro k t ht
    have h1 : |t| < 1 / (2 * B) := lt_of_lt_of_le ht (min_le_right _ _)
    have h2 : a k * t ≤ a k * |t| := mul_le_mul_of_nonneg_left (le_abs_self t) (ha_nonneg k)
    have h3 : a k ≤ B := by
      have hk : a k ≤ ∑ j : Fin M, a j :=
        Finset.single_le_sum (fun j _ => ha_nonneg j) (Finset.mem_univ k)
      linarith
    have h4 : a k * |t| ≤ B * |t| := mul_le_mul_of_nonneg_right h3 (abs_nonneg t)
    have h5 : B * |t| < 1 / 2 := by
      have := mul_lt_mul_of_pos_left h1 hB
      have hBne : B ≠ 0 := hB.ne'
      have hsimp : B * (1 / (2 * B)) = 1 / 2 := by field_simp [hBne]
      linarith
    linarith
  have hmem : {t : ℝ | |t| < δ'} ∈ 𝓝 (0 : ℝ) := by
    have : Metric.ball (0 : ℝ) δ' ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ'
    simpa [Metric.ball, Real.dist_eq] using this
  let F : ℝ → ℝ := fun t => ∑ k : Fin M, -Real.log (1 - a k * t)
  let G : ℝ → ℝ := fun t => r * (-Real.log (1 - σ * t))
  have hFG : F =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [hmem] with t ht
    have htδ : |t| < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have hlog := congrArg Real.log (heq t htδ)
    have hprod_ne : ∀ k ∈ (Finset.univ : Finset (Fin M)),
        (1 - hA.isHermitian.eigenvalues k * t / (M : ℝ))⁻¹ ≠ 0 := by
      intro k _
      have h1 : 1 - hA.isHermitian.eigenvalues k * t / (M : ℝ) = 1 - a k * t := by
        simp only [a]; ring
      rw [h1]
      exact inv_ne_zero (hpos_a k t ht).ne'
    rw [Real.log_prod hprod_ne, Real.log_rpow (hpos_σ t ht)] at hlog
    have hlhs : ∑ k : Fin M, Real.log (1 - hA.isHermitian.eigenvalues k * t / (M : ℝ))⁻¹ = F t := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.log_inv]
      congr 2; simp only [a]; ring
    rw [hlhs] at hlog
    dsimp only [G]
    linarith
  -- 1st derivatives
  let F1 : ℝ → ℝ := fun t => ∑ k : Fin M, a k * (1 - a k * t)⁻¹
  let G1 : ℝ → ℝ := fun t => r * (σ * (1 - σ * t)⁻¹)
  have hF1 : deriv F =ᶠ[𝓝 (0 : ℝ)] F1 := by
    filter_upwards [hmem] with t ht
    have hd : HasDerivAt F (F1 t) t :=
      HasDerivAt.fun_sum fun k _ => hasDerivAt_neg_log_one_sub (a k) t (hpos_a k t ht)
    exact hd.deriv
  have hG1 : deriv G =ᶠ[𝓝 (0 : ℝ)] G1 := by
    filter_upwards [hmem] with t ht
    have hd : HasDerivAt G (G1 t) t :=
      (hasDerivAt_neg_log_one_sub σ t (hpos_σ t ht)).const_mul r
    exact hd.deriv
  have h1eq : F1 =ᶠ[𝓝 (0 : ℝ)] G1 := hF1.symm.trans (hFG.deriv.trans hG1)
  -- 2nd derivatives
  let F2 : ℝ → ℝ := fun t => ∑ k : Fin M, a k ^ 2 * ((1 - a k * t) ^ 2)⁻¹
  let G2 : ℝ → ℝ := fun t => r * (σ ^ 2 * ((1 - σ * t) ^ 2)⁻¹)
  have hF2 : deriv F1 =ᶠ[𝓝 (0 : ℝ)] F2 := by
    filter_upwards [hmem] with t ht
    have hd : HasDerivAt F1 (F2 t) t :=
      HasDerivAt.fun_sum fun k _ => hasDerivAt_inv_one_sub (a k) t (hpos_a k t ht)
    exact hd.deriv
  have hG2 : deriv G1 =ᶠ[𝓝 (0 : ℝ)] G2 := by
    filter_upwards [hmem] with t ht
    have hd : HasDerivAt G1 (G2 t) t :=
      (hasDerivAt_inv_one_sub σ t (hpos_σ t ht)).const_mul r
    exact hd.deriv
  have h2eq : F2 =ᶠ[𝓝 (0 : ℝ)] G2 := hF2.symm.trans (h1eq.deriv.trans hG2)
  -- 3rd derivatives at 0
  have hF3 : HasDerivAt F2 (∑ k : Fin M, 2 * a k ^ 3 * ((1 - a k * 0) ^ 3)⁻¹) 0 :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_inv_sq_one_sub (a k) 0 (by simp)
  have hG3 : HasDerivAt G2 (r * (2 * σ ^ 3 * ((1 - σ * 0) ^ 3)⁻¹)) 0 :=
    (hasDerivAt_inv_sq_one_sub σ 0 (by simp)).const_mul r
  have hS1 : ∑ k : Fin M, a k = r * σ := by
    have h0 := h1eq.eq_of_nhds
    simpa [F1, G1] using h0
  have hS2 : ∑ k : Fin M, a k ^ 2 = r * σ ^ 2 := by
    have h0 := h2eq.eq_of_nhds
    simpa [F2, G2] using h0
  have hS3 : ∑ k : Fin M, a k ^ 3 = r * σ ^ 3 := by
    have h0 := h2eq.deriv.eq_of_nhds
    rw [hF3.deriv, hG3.deriv] at h0
    simp only [mul_zero, sub_zero, one_pow, inv_one, mul_one, ← Finset.mul_sum] at h0
    linarith
  have hzero : 2 * ((∑ k : Fin M, a k) * (∑ k : Fin M, a k ^ 3) - (∑ k : Fin M, a k ^ 2) ^ 2) = 0 := by
    rw [hS1, hS2, hS3]; ring
  have hssq : ∑ k : Fin M, ∑ l : Fin M, a k * a l * (a k - a l) ^ 2 =
      2 * ((∑ k : Fin M, a k) * (∑ k : Fin M, a k ^ 3) - (∑ k : Fin M, a k ^ 2) ^ 2) := by
    have hexp : ∀ k l : Fin M, a k * a l * (a k - a l) ^ 2 =
        a k ^ 3 * a l - 2 * (a k ^ 2 * a l ^ 2) + a k * a l ^ 3 := fun k l => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  obtain ⟨k₁, k₂, hk₁, hk₂, hne⟩ := hdist
  have ha₁ : 0 < a k₁ := div_pos hk₁ hMpos
  have ha₂ : 0 < a k₂ := div_pos hk₂ hMpos
  have hane : a k₁ ≠ a k₂ := fun h => hne ((div_left_inj' hMpos.ne').mp h)
  have hterm_pos : 0 < a k₁ * a k₂ * (a k₁ - a k₂) ^ 2 := by
    have hsq : 0 < (a k₁ - a k₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hane)
    positivity
  have hterm_le : a k₁ * a k₂ * (a k₁ - a k₂) ^ 2 ≤
      ∑ k : Fin M, ∑ l : Fin M, a k * a l * (a k - a l) ^ 2 := by
    have hinner : a k₁ * a k₂ * (a k₁ - a k₂) ^ 2 ≤
        ∑ l : Fin M, a k₁ * a l * (a k₁ - a l) ^ 2 :=
      Finset.single_le_sum (f := fun l => a k₁ * a l * (a k₁ - a l) ^ 2)
        (fun l _ => mul_nonneg (mul_nonneg (ha_nonneg k₁) (ha_nonneg l)) (sq_nonneg _))
        (Finset.mem_univ k₂)
    have houter : ∑ l : Fin M, a k₁ * a l * (a k₁ - a l) ^ 2 ≤
        ∑ k : Fin M, ∑ l : Fin M, a k * a l * (a k - a l) ^ 2 :=
      Finset.single_le_sum (f := fun k => ∑ l : Fin M, a k * a l * (a k - a l) ^ 2)
        (fun k _ => Finset.sum_nonneg fun l _ =>
          mul_nonneg (mul_nonneg (ha_nonneg k) (ha_nonneg l)) (sq_nonneg _))
        (Finset.mem_univ k₁)
    exact hinner.trans houter
  linarith

end Part4_Dichotomy

theorem solution_main :
    (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef)
        (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian),
        (∀ (k : Fin M) (j : Fin N),
          hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ) < 1) →
        (∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          ∏ k : Fin M, ∏ j : Fin N,
            (1 - hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ))⁻¹) ∧
        (∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          (∏ k : Fin M,
            ((1 - ((hA.isHermitian.eigenvalues k / (M : ℝ) : ℝ) : ℂ) • T).det).re)⁻¹)) ∧
    (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef) (c : ℝ),
        0 < c → A * A = (c : ℂ) • A →
        ∀ (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian),
          (∀ j : Fin N, c * hT.eigenvalues j / (M : ℝ) < 1) →
          ∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
            (∏ j : Fin N, (1 - c * hT.eigenvalues j / (M : ℝ))⁻¹) ^
              (Finset.univ.filter (fun k : Fin M => hA.isHermitian.eigenvalues k ≠ 0)).card) ∧
    (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ), A.PosSemidef →
        (∀ r s : Fin N,
          ∫ ω, quadForm A ω r s ∂stdRealGaussian M N =
            if r = s then A.trace / (M : ℂ) else 0) ∧
        (∫ ω, ((quadForm A ω * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          ((N : ℝ) * (A.trace.re) ^ 2 + (N : ℝ) ^ 2 * ((A * A).trace.re)) / ((M : ℝ) ^ 2))) ∧
    (∀ (M : ℕ), 0 < M →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef),
        (∃ k₁ k₂ : Fin M,
          0 < hA.isHermitian.eigenvalues k₁ ∧
          0 < hA.isHermitian.eigenvalues k₂ ∧
          hA.isHermitian.eigenvalues k₁ ≠ hA.isHermitian.eigenvalues k₂) →
        ¬ ∃ (σ r δ : ℝ), 0 < σ ∧ 0 < r ∧ 0 < δ ∧
          ∀ t : ℝ, |t| < δ →
            (∏ k : Fin M, (1 - hA.isHermitian.eigenvalues k * t / (M : ℝ))⁻¹) =
              (1 - σ * t) ^ (-r)) :=
  ⟨part1, part2, fun _ _ hM _ A hA => ⟨part3_mean hM A, part3_second_moment hM A hA⟩, part4⟩

end OMA.P_mo_273938

theorem OMA.solution : type_of% @OMA.S_mo_273938.main := OMA.P_mo_273938.solution_main
