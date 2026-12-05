import OMAStatements.S_mo_311348
import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
open OMA.S_mo_311348

section Helpers

private lemma batchSum_gaussianReal (m : ℝ) (v : ℝ≥0) :
    ∀ k : ℕ, batchSum (gaussianReal m v) k = gaussianReal (k * m) (k * v)
  | 0 => by
    simp [batchSum, gaussianReal_zero_var]
  | k + 1 => by
    rw [batchSum, batchSum_gaussianReal m v k, gaussianReal_conv_gaussianReal]
    congr 1 <;> push_cast <;> ring

private lemma partialExp_zero_arg : ∀ k : ℕ, partialExp k 0 = 1
  | 0 => by simp [partialExp]
  | k + 1 => by
    rw [partialExp, Finset.sum_range_succ]
    change partialExp k 0 + 0 ^ (k + 1) / ((k + 1).factorial : ℝ) = 1
    rw [partialExp_zero_arg k]
    simp

private lemma hasDerivAt_partialExp_succ :
    ∀ (k : ℕ) (x : ℝ), HasDerivAt (partialExp (k + 1)) (partialExp k x) x
  | 0, x => by
    have h : partialExp 1 = fun t => 1 + t := by
      ext t
      simp [partialExp, Finset.sum_range_succ]
    rw [h]
    have h0 : partialExp 0 x = 1 := by simp [partialExp]
    rw [h0]
    exact ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).congr_deriv (by ring)
  | k + 1, x => by
    have h : partialExp (k + 2) =
        fun t => partialExp (k + 1) t + t ^ (k + 2) / ((k + 2).factorial : ℝ) := by
      ext t
      simp [partialExp, Finset.sum_range_succ]
    rw [h]
    have h1 := hasDerivAt_partialExp_succ k x
    have h2 : HasDerivAt (fun t : ℝ => t ^ (k + 2) / ((k + 2).factorial : ℝ))
        (x ^ (k + 1) / ((k + 1).factorial : ℝ)) x := by
      refine ((hasDerivAt_pow (k + 2) x).div_const ((k + 2).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      have hne : ((k + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hne]
      ring
    have hsum : partialExp (k + 1) x =
        partialExp k x + x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      simp [partialExp, Finset.sum_range_succ]
    rw [hsum]
    exact h1.fun_add h2

private lemma hasDerivAt_neg_exp_mul_partialExp (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => -Real.exp (-t) * partialExp k t)
      (Real.exp (-x) * x ^ k / k.factorial) x := by
  have hexp : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).fun_neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x := h1.exp
    exact h2.fun_neg.congr_deriv (by ring)
  cases k with
  | zero =>
    have h0 : partialExp 0 = fun _ => (1 : ℝ) := by
      ext t
      simp [partialExp]
    simpa [h0] using hexp
  | succ k =>
    refine (hexp.fun_mul (hasDerivAt_partialExp_succ k x)).congr_deriv ?_
    have hdiff : partialExp (k + 1) x =
        partialExp k x + x ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      simp [partialExp, Finset.sum_range_succ]
    rw [hdiff]
    ring

private lemma integral_poisson_weight (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ x in Ioc (0 : ℝ) r, Real.exp (-x) * x ^ k / (k.factorial : ℝ) =
      1 - Real.exp (-r) * partialExp k r := by
  rw [← intervalIntegral.integral_of_le hr.le]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) r,
      HasDerivAt (fun t : ℝ => -Real.exp (-t) * partialExp k t)
        (Real.exp (-x) * x ^ k / (k.factorial : ℝ)) x :=
    fun x _ => hasDerivAt_neg_exp_mul_partialExp k x
  have hint : IntervalIntegrable (fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ))
      volume 0 r :=
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ)).intervalIntegrable 0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [partialExp_zero_arg]
  ring

private lemma lintegral_poisson_weight (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Ioc (0 : ℝ) r, ENNReal.ofReal (Real.exp (-x) * x ^ k / (k.factorial : ℝ)) =
      ENNReal.ofReal (1 - Real.exp (-r) * partialExp k r) := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ)) := by
    fun_prop
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ))
      (Ioc 0 r) volume :=
    hcont.integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) r)]
      fun x : ℝ => Real.exp (-x) * x ^ k / (k.factorial : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := hx.1.le
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_poisson_weight k hr]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_311348.main := by
  intro m v S hS
  have hpart1 : ∀ x : ℝ≥0, siteLaw x (gaussianReal m v) S =
      ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(x : ℝ)) * (x : ℝ) ^ k / k.factorial) *
        gaussianReal (k * m) (k * v) S := by
    intro x
    rw [siteLaw, Measure.sum_apply _ hS]
    refine tsum_congr fun k => ?_
    rw [Measure.smul_apply, smul_eq_mul, poissonMeasure_singleton, batchSum_gaussianReal]
  refine ⟨hpart1, ?_⟩
  intro r hr
  have hcongr : ∫⁻ x in Ioc (0 : ℝ) r, siteLaw x.toNNReal (gaussianReal m v) S =
      ∫⁻ x in Ioc (0 : ℝ) r,
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial) *
          gaussianReal (k * m) (k * v) S := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [hpart1 x.toNNReal, Real.coe_toNNReal x hx.1.le]
  rw [hcongr, lintegral_tsum]
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * x ^ k / k.factorial)) := by
      fun_prop
    rw [lintegral_mul_const _ hmeas, lintegral_poisson_weight k hr, ← mul_assoc]
    congr 1
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hr]
  · intro k
    fun_prop
