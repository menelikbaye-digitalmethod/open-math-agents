import OMAStatements.S_mo_38790
import Mathlib

namespace OMA_mo_38790

open OMA.S_mo_38790

private lemma coeff_abs_le_one : ∀ (k : ℕ) (n : ℤ), |coeff k n| ≤ 1
  | 0, n => by
    unfold coeff
    split_ifs <;> norm_num
  | k + 1, n => by
    unfold coeff
    have h1 := coeff_abs_le_one k (n + 1)
    have h2 := coeff_abs_le_one k (n - 1)
    have hden_pos : (0 : ℝ) < 2 * ((k : ℝ) + 1 + (n : ℝ) ^ 2) := by positivity
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_of_pos hden_pos]
    rw [div_le_one hden_pos]
    have htri : |coeff k (n + 1) + coeff k (n - 1)| ≤ 2 := by
      calc |coeff k (n + 1) + coeff k (n - 1)|
          ≤ |coeff k (n + 1)| + |coeff k (n - 1)| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add h1 h2
        _ = 2 := by norm_num
    have hmul : ((k : ℝ) + 1) * |coeff k (n + 1) + coeff k (n - 1)| ≤ ((k : ℝ) + 1) * 2 :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    nlinarith [sq_nonneg (n : ℝ)]

private lemma coeff_neg : ∀ (k : ℕ) (n : ℤ), coeff k (-n) = coeff k n
  | 0, n => by
    unfold coeff
    simp [neg_eq_zero]
  | k + 1, n => by
    unfold coeff
    have h1 : coeff k (-n + 1) = coeff k (n - 1) := by
      have : (-n + 1 : ℤ) = -(n - 1) := by ring
      rw [this, coeff_neg k (n - 1)]
    have h2 : coeff k (-n - 1) = coeff k (n + 1) := by
      have : (-n - 1 : ℤ) = -(n + 1) := by ring
      rw [this, coeff_neg k (n + 1)]
    rw [h1, h2]
    push_cast
    ring

private lemma summable_term (n : ℤ) (t : ℝ) : Summable (fun k => term (coeff · n) k t) := by
  refine Summable.of_norm_bounded (g := fun k => |t| ^ k / (k.factorial : ℝ))
    (Real.summable_pow_div_factorial |t|) fun k => ?_
  unfold term
  have hfac : |(k.factorial : ℝ)| = (k.factorial : ℝ) := abs_of_pos (by positivity)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, hfac]
  have hc := coeff_abs_le_one k n
  have h1 : |coeff k n| / (k.factorial : ℝ) * |t| ^ k ≤ 1 / (k.factorial : ℝ) * |t| ^ k := by
    gcongr
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1

private lemma solution_zero (n : ℤ) : solution n 0 = if n = 0 then 1 else 0 := by
  unfold solution
  rw [tsum_eq_single 0]
  · simp [term, coeff]
  · intro k hk
    simp [term, zero_pow hk]

private lemma solution_neg (n : ℤ) (t : ℝ) : solution (-n) t = solution n t := by
  unfold solution
  congr 1
  ext k
  simp [term, coeff_neg]

private noncomputable def pSeries (n : ℤ) : FormalMultilinearSeries ℝ ℝ ℝ :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (coeff k n / (k.factorial : ℝ))

private lemma pSeries_radius_top (n : ℤ) : (pSeries n).radius = ⊤ := by
  by_contra hne
  let r : NNReal := (pSeries n).radius.toNNReal + 1
  have hle : (r : ENNReal) ≤ (pSeries n).radius := by
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (Real.summable_pow_div_factorial (r : ℝ))
    have hnorm : ‖pSeries n k‖ = |coeff k n| / (k.factorial : ℝ) := by
      simp [pSeries, ContinuousMultilinearMap.norm_mkPiRing, Real.norm_eq_abs, abs_div,
        abs_of_pos (show (0 : ℝ) < (k.factorial : ℝ) by positivity)]
    rw [hnorm]
    have hc := coeff_abs_le_one k n
    have h1 : |coeff k n| / (k.factorial : ℝ) * (r : ℝ) ^ k ≤ 1 / (k.factorial : ℝ) * (r : ℝ) ^ k := by
      gcongr
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hr_gt : (pSeries n).radius < (r : ENNReal) := by
    have heq : ((pSeries n).radius.toNNReal : ENNReal) = (pSeries n).radius :=
      ENNReal.coe_toNNReal hne
    dsimp only [r]
    rw [ENNReal.coe_add, heq]
    exact ENNReal.lt_add_right hne one_ne_zero
  exact not_lt_of_ge hle hr_gt

private lemma pSeries_hasFPowerSeriesOnBall (n : ℤ) :
    HasFPowerSeriesOnBall (solution n) (pSeries n) 0 ⊤ := by
  refine
    { r_le := by rw [pSeries_radius_top]
      r_pos := by simp
      hasSum := fun {y} _ => ?_ }
  have hfun : (fun k => pSeries n k (fun _ => y)) = fun k => term (coeff · n) k y := by
    ext k
    simp [pSeries, term, mul_comm]
  rw [hfun, zero_add]
  exact (summable_term n y).hasSum

private lemma solution_analyticAt (n : ℤ) (t : ℝ) : AnalyticAt ℝ (solution n) t := by
  have hball := pSeries_hasFPowerSeriesOnBall n
  exact hball.analyticAt_of_mem (by simp)

private noncomputable def dterm (n : ℤ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, x => coeff (k + 1) n / (k.factorial : ℝ) * x ^ k

private lemma hasDerivAt_term (n : ℤ) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y => term (coeff · n) k y) (dterm n k x) x := by
  cases k with
  | zero =>
    simp [term, dterm, hasDerivAt_const]
  | succ k =>
    unfold term dterm
    have hpow : HasDerivAt (fun y : ℝ => y ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have hmul := hpow.const_mul (coeff (k + 1) n / ((k + 1).factorial : ℝ))
    have heq : coeff (k + 1) n / ((k + 1).factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * x ^ k) =
        coeff (k + 1) n / (k.factorial : ℝ) * x ^ k := by
      rw [Nat.factorial_succ]
      push_cast
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk, hfac]
    rwa [heq] at hmul

private lemma hasDerivAt_solution (n : ℤ) (t : ℝ) :
    HasDerivAt (solution n) (∑' k, dterm n k t) t := by
  let R : ℝ := |t| + 1
  let bound : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => R ^ m / (m.factorial : ℝ)
  have hbound_sum : Summable bound := by
    rw [← summable_nat_add_iff 1]
    exact Real.summable_pow_div_factorial R
  have hderiv : ∀ k x, x ∈ Metric.ball t 1 →
      HasDerivAt (fun y => term (coeff · n) k y) (dterm n k x) x := fun k x _ =>
    hasDerivAt_term n k x
  have hbound : ∀ k x, x ∈ Metric.ball t 1 → ‖dterm n k x‖ ≤ bound k := by
    intro k x hx
    cases k with
    | zero => simp [dterm, bound]
    | succ m =>
      have hxR : |x| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq] at hx
        have h1 : |x| - |t| ≤ |x - t| := abs_sub_abs_le_abs_sub x t
        linarith
      simp only [dterm, bound, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_pos (show (0 : ℝ) < (m.factorial : ℝ) by positivity)]
      have hc := coeff_abs_le_one (m + 1) n
      have hpow : |x| ^ m ≤ R ^ m := pow_le_pow_left₀ (abs_nonneg x) hxR m
      have h1 : |coeff (m + 1) n| / (m.factorial : ℝ) * |x| ^ m ≤ 1 / (m.factorial : ℝ) * R ^ m := by
        gcongr
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hmem : t ∈ Metric.ball t 1 := Metric.mem_ball_self (by norm_num)
  exact hasDerivAt_tsum_of_isPreconnected hbound_sum Metric.isOpen_ball
    (convex_ball t 1).isPreconnected hderiv hbound hmem (summable_term n t) hmem

private lemma summable_dterm (n : ℤ) (t : ℝ) : Summable (fun k => dterm n k t) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded (g := fun m => |t| ^ m / (m.factorial : ℝ))
    (Real.summable_pow_div_factorial |t|) fun m => ?_
  simp only [dterm, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_pos (show (0 : ℝ) < (m.factorial : ℝ) by positivity)]
  have hc := coeff_abs_le_one (m + 1) n
  have h1 : |coeff (m + 1) n| / (m.factorial : ℝ) * |t| ^ m ≤ 1 / (m.factorial : ℝ) * |t| ^ m := by
    gcongr
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1

private lemma solution_ode (n : ℤ) (t : ℝ) :
    (n : ℝ) ^ 2 * solution n t + t * deriv (solution n) t =
      t / 2 * (solution (n + 1) t + solution (n - 1) t) := by
  rw [(hasDerivAt_solution n t).deriv]
  unfold solution
  have hs1 := summable_term n t
  have hs2 := summable_dterm n t
  have hsp := summable_term (n + 1) t
  have hsm := summable_term (n - 1) t
  rw [← tsum_mul_left, ← tsum_mul_left, ← Summable.tsum_add (hs1.mul_left _) (hs2.mul_left _)]
  rw [← Summable.tsum_add hsp hsm, ← tsum_mul_left]
  rw [Summable.tsum_eq_zero_add ((hs1.mul_left _).add (hs2.mul_left _))]
  have h0 : (n : ℝ) ^ 2 * term (coeff · n) 0 t + t * dterm n 0 t = 0 := by
    simp [term, dterm, coeff]
  rw [h0, zero_add]
  congr 1
  ext k
  simp only [term, dterm, coeff]
  rw [Nat.factorial_succ]
  push_cast
  have hden : (2 * ((k : ℝ) + 1 + (n : ℝ) ^ 2)) ≠ 0 := by positivity
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [pow_succ]
  field_simp [hden, hk1, hfac]
  ring

end OMA_mo_38790

theorem OMA.solution : type_of% @OMA.S_mo_38790.main := by
  open OMA.S_mo_38790 OMA_mo_38790 in
  refine ⟨OMA.S_mo_38790.solution, fun n => ⟨solution_zero n, fun t _ => ?_⟩⟩
  exact ⟨(summable_term n t).hasSum, solution_analyticAt n t, solution_neg n t, solution_ode n t⟩
