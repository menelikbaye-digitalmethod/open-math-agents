import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet

/-! Weighted exponential sums give a real-variable criterion for the logarithmic
Dirichlet moments. Boundedness at zero for weight m gives a disk of radius up to
4+m. The bounds and their neighborhoods may both depend on m. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R3.H4
-- Credit: @yuyongsh
-- uses note #630390

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1

open Filter Topology Set Complex MeasureTheory Asymptotics NumberField

/-- Absolute convergence at the single ordinary point three. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ¬ IsTotallyReal K → ¬ IsCMField K →
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

/-- On a cofinal set of weights, the positive-index exponential sum stays bounded at zero. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], ¬ IsTotallyReal K → ¬ IsCMField K →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      (fun t : ℝ ↦ ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^m * (E.LFunction (n+1) : ℂ) *
        Real.exp (-((n+1 : ℕ) : ℝ) * t)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ)

/-- Cauchy's disk bound from theopavlove's desk note 630390. -/
lemma moments_of_closedDisk {a : ℕ → ℂ} {g : ℂ → ℂ} {s : ℂ} {r R : NNReal}
    (hr : r < R) (ha : LSeries.abscissaOfAbsConv a < s.re)
    (hg : DifferentiableOn ℂ g (Metric.closedBall s R))
    (he : g =ᶠ[𝓝 s] LSeries a) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖LSeries (LSeries.logMul^[n] a) s / n.factorial‖ * (r : ℝ)^n ≤ C := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ iteratedDeriv n (LSeries a) s / n.factorial)
  have hR : 0 < R := (show 0 ≤ r by positivity).trans_lt hr
  have hp := hg.hasFPowerSeriesOnBall hR
  have hf := (LSeries_analyticOnNhd a s ha).hasFPowerSeriesAt
  have heq : cauchyPowerSeries g s R = p :=
    hp.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hf he
  have hlt : (r : ENNReal) < p.radius := by
    rw [← heq]
    exact (ENNReal.coe_lt_coe.mpr hr).trans_le hp.r_le
  obtain ⟨C, _, hC⟩ := p.norm_mul_pow_le_of_lt_radius hlt
  refine ⟨C, fun n ↦ ?_⟩
  simpa only [p, FormalMultilinearSeries.ofScalars_norm, LSeries_iteratedDeriv n ha,
    norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hC n

theorem mellin_eq {a : ℕ → ℂ} {F : ℝ → ℂ} {s : ℂ} (hs : 0 < s.re)
    (ha : LSeriesSummable a s)
    (hF : ∀ t > 0, HasSum (fun n : ℕ ↦ a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t)) (F t)) :
    mellin F s = Complex.Gamma s * LSeries a s := by
  have habs : Summable (fun n : ℕ ↦ ‖a (n+1)‖ / ((n+1 : ℕ) : ℝ) ^ s.re) := by
    have h := (summable_nat_add_iff 1).2 (show Summable (LSeries.term a s) from ha).norm
    simpa only [LSeries.norm_term_eq, Nat.add_one_ne_zero, if_false] using h
  have hsum := hasSum_mellin (a := fun n : ℕ ↦ a (n+1)) (p := fun n : ℕ ↦ ((n+1 : ℕ) : ℝ))
    (fun i ↦ Or.inr (by positivity)) hs hF habs
  have hpos : HasSum (fun n : ℕ ↦ LSeries.term a s (n+1)) (LSeries a s) := by
    have h : HasSum (LSeries.term a s) (LSeries a s) := ha.LSeriesHasSum
    simpa only [Finset.sum_range_one, LSeries.term_zero, sub_zero] using ((hasSum_nat_add_iff' 1).2 h)
  apply hsum.unique
  simpa [LSeries.term_def, mul_div_assoc] using hpos.mul_left (Complex.Gamma s)

theorem weighted_summable {a : ℕ → ℂ} {d : ℕ} (ha : LSeriesSummable a d) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ ‖a (n+1)‖ * Real.exp (-((n+1 : ℕ) : ℝ) * t)) := by
  obtain ⟨C, hc⟩ := ha.le_const_mul_rpow
  have hq : ‖Real.exp (-t)‖ < 1 := by simpa only [Real.norm_eq_abs, Real.abs_exp, Real.exp_lt_one_iff] using neg_neg_of_pos ht
  have hgeo : Summable (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-t) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one d hq
  have hmajor := (summable_nat_add_iff 1).2 (hgeo.mul_left C)
  apply hmajor.of_nonneg_of_le (fun n ↦ by positivity)
  intro n
  have hp : ‖a (n+1)‖ ≤ C * ((n+1 : ℕ) : ℝ) ^ d := by
    simpa using hc (n+1) (Nat.succ_ne_zero _)
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hp (pow_nonneg (Real.exp_nonneg _) _)

theorem hasSum_heat {a : ℕ → ℂ} {d : ℕ} (ha : LSeriesSummable a d) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t)) ((∑' n : ℕ, a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t))) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using weighted_summable ha ht

theorem heat_locallyIntegrable {a : ℕ → ℂ} {d : ℕ} (ha : LSeriesSummable a d) :
    LocallyIntegrableOn ((fun t : ℝ ↦ ∑' n : ℕ, a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t))) (Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  intro x hx
  have hx' : 0 < x := hx
  have half : x / 2 < x := by linarith
  have hcont : ContinuousOn ((fun t : ℝ ↦ ∑' n : ℕ, a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t))) (Ioi (x/2)) := by
    refine continuousOn_tsum (fun n ↦ ?_) (weighted_summable ha (half_pos hx')) ?_
    · fun_prop
    · intro n y hy
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (show x/2 ≤ y from le_of_lt hy) (neg_nonpos.mpr (Nat.cast_nonneg _)))) (norm_nonneg _)
  exact ((hcont x half).continuousAt (isOpen_Ioi.mem_nhds half)).continuousWithinAt

theorem heat_atTop {a : ℕ → ℂ} {d : ℕ} (ha : LSeriesSummable a d) :
    (fun t : ℝ ↦ ∑' n : ℕ, a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t)) =O[atTop] fun t : ℝ ↦ Real.exp (-(1/2) * t) := by
  let u (n : ℕ) := ‖a (n+1)‖ * Real.exp (-((n+1 : ℕ) : ℝ) * 1)
  have hu : Summable u := weighted_summable ha zero_lt_one
  refine IsBigO.of_bound (∑' n, u n) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have ht' : 0 < t := by linarith
  have bound (n : ℕ) : ‖a (n+1)‖ * Real.exp (-((n+1 : ℕ) : ℝ) * t) ≤ u n * Real.exp (-(1/2) * t) := by
    rw [show u n = ‖a (n+1)‖ * Real.exp (-((n+1 : ℕ) : ℝ) * 1) by rfl, mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ t - 1 by linarith)]
  calc ‖∑' n : ℕ, a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t)‖
      ≤ ∑' n : ℕ, ‖a (n+1)‖ * Real.exp (-((n+1 : ℕ) : ℝ) * t) := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using
          (norm_tsum_le_tsum_norm (f := fun n : ℕ ↦ a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t))
            (by simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] using weighted_summable ha ht'))
    _ ≤ ∑' n : ℕ, u n * Real.exp (-(1/2) * t) := (weighted_summable ha ht').tsum_le_tsum bound (hu.mul_right _)
    _ = (∑' n, u n) * ‖Real.exp (-(1/2) * t)‖ := by rw [tsum_mul_right, Real.norm_eq_abs, Real.abs_exp]

theorem term_shift (a : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    LSeries.term (fun k : ℕ ↦ (k : ℂ)^m * a k) (s + m) = LSeries.term a s := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn', Complex.cpow_natCast]
    field_simp [hn', Complex.cpow_ne_zero_iff.mpr (Or.inl hn')]

theorem summable_shift (a : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    LSeriesSummable (fun k : ℕ ↦ (k : ℂ)^m * a k) (s + m) ↔ LSeriesSummable a s := by
  simp only [LSeriesSummable, term_shift]

theorem LSeries_shift (a : ℕ → ℂ) (m : ℕ) (s : ℂ) :
    LSeries (fun k : ℕ ↦ (k : ℂ)^m * a k) (s + m) = LSeries a s := by
  simp only [LSeries, term_shift]

theorem germ_eq_shift {a : ℕ → ℂ} {F : ℝ → ℂ} (m : ℕ) (ha : LSeriesSummable a 3)
    (hF : ∀ t > 0, HasSum (fun n : ℕ ↦ ((n+1 : ℕ) : ℂ)^m * a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t)) (F t)) :
    (fun z ↦ (Complex.Gamma (z+m))⁻¹ * mellin F (z+m)) =ᶠ[𝓝 (4 : ℂ)] LSeries a := by
  have near : ∀ᶠ z in 𝓝 (4 : ℂ), 3 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  filter_upwards [near] with z hz
  have hz' : 0 < (z + m).re := by simp only [Complex.add_re, Complex.natCast_re]; positivity
  have ha' : LSeriesSummable a z := ha.of_re_le_re (by norm_num; linarith)
  rw [mellin_eq hz' ((summable_shift a m z).2 ha') hF, ← mul_assoc,
      inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hz'), one_mul, LSeries_shift]

theorem moments_of_bounded_weight {a : ℕ → ℂ} (ha : LSeriesSummable a 3) (m : ℕ)
    (hsmall : (fun t : ℝ ↦ ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^m * a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ))
    (r : NNReal) (hr : (r : ℝ) < 4+m) :
    ∃ C : ℝ, ∀ n : ℕ, ‖LSeries (LSeries.logMul^[n] a) 4 / n.factorial‖ * (r : ℝ)^n ≤ C := by
  have hconv : LSeries.abscissaOfAbsConv a < (4 : ℂ).re := ha.abscissaOfAbsConv_le.trans_lt (by norm_num)
  have hshift : LSeriesSummable (fun k : ℕ ↦ (k : ℂ)^m * a k) ((3+m : ℕ) : ℂ) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_shift a m (3 : ℂ)).2 ha
  obtain ⟨v, hrv, hv⟩ := exists_between hr
  let R : NNReal := ⟨v, r.coe_nonneg.trans hrv.le⟩
  have agrees := germ_eq_shift m ha (fun _ h ↦ hasSum_heat hshift h)
  refine moments_of_closedDisk (R := R) (show r < R from hrv) hconv ?_ agrees
  intro z hz
  have hdist : ‖(4 : ℂ) - z‖ ≤ v := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp hz
  have hRe := (Complex.re_le_norm ((4 : ℂ) - z)).trans hdist
  have hz' : 0 < (z + m).re := by
    norm_num [Complex.sub_re] at hRe
    simp only [Complex.add_re, Complex.natCast_re]
    linarith
  have hm := mellin_differentiableAt_of_isBigO_rpow_exp (s := z + m) (a := (1/2 : ℝ)) (b := 0)
    (by norm_num) (heat_locallyIntegrable hshift) (heat_atTop hshift) (by simpa using hsmall) (by simpa using hz')
  have hreg := (Complex.differentiable_one_div_Gamma (z+m)).mul hm
  exact (hreg.comp z (differentiableAt_id.add_const (m : ℂ))).differentiableWithinAt

theorem moments_of_cofinal_weights {a : ℕ → ℂ} (ha : LSeriesSummable a 3)
    (hsmall : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ (fun t : ℝ ↦ ∑' n : ℕ, ((n+1 : ℕ) : ℂ)^m * a (n+1) * Real.exp (-((n+1 : ℕ) : ℝ) * t)) =O[𝓝[>] 0] fun _ : ℝ ↦ (1 : ℝ))
    (r : NNReal) :
    ∃ C : ℝ, ∀ n : ℕ, ‖LSeries (LSeries.logMul^[n] a) 4 / n.factorial‖ * (r : ℝ)^n ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
  obtain ⟨m, hNm, hm⟩ := hsmall N
  have hNm' : (N : ℝ) ≤ m := by exact_mod_cast hNm
  exact moments_of_bounded_weight ha m hm r (by linarith)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3.H4 := by
  intro convergence bounded K _ _ _ E _ hreal hcm r
  exact moments_of_cofinal_weights (convergence K E hreal hcm) (bounded K E hreal hcm) r

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R3_H4_R1
