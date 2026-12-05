import OMAStatements.S_arxiv_2111_07097

namespace Proof_S_arxiv_2111_07097

open Real Set Filter MeasureTheory intervalIntegral Finset
open scoped Topology
open OMA.S_arxiv_2111_07097

/-! Normalized cosine moments satisfy a two-step integration by parts recurrence. -/

noncomputable def mon (d : ℕ) (x : ℝ) : ℝ := x ^ d / d.factorial

lemma mon_zero (x : ℝ) : mon 0 x = 1 := by simp [mon]

lemma mon_at_zero {d : ℕ} (hd : d ≠ 0) : mon d 0 = 0 := by simp [mon, zero_pow hd]

lemma mon_deriv (d : ℕ) (x : ℝ) :
    HasDerivAt (mon (d + 1)) (mon d x) x := by
  have h := (hasDerivAt_pow (d + 1) x).div_const ((d + 1).factorial : ℝ)
  have hv : ((d + 1 : ℕ) : ℝ) * x ^ (d + 1 - 1) / ((d + 1).factorial : ℝ) = mon d x := by
    simp only [mon, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  rw [hv] at h
  exact h

lemma mon_cont (d : ℕ) : Continuous (mon d) := by unfold mon; fun_prop

noncomputable def wall (n : ℕ) : ℝ := ∫ x in 0..(Real.pi / 2), cos x ^ (2 * n + 1)

lemma wall_pos (n : ℕ) : 0 < wall n := EulerSine.integral_cos_pow_pos _

lemma wall_step (n : ℕ) :
    wall (n + 1) = ((2 * (n : ℝ) + 2) / (2 * n + 3)) * wall n := by
  unfold wall
  rw [EulerSine.integral_cos_pow_eq, EulerSine.integral_cos_pow_eq]
  have hh : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
  rw [hh, integral_sin_pow]
  simp [Nat.cast_add, Nat.cast_mul, add_assoc]
  ring

noncomputable def moment (k n : ℕ) : ℝ :=
  (∫ x in 0..(Real.pi / 2), mon (2 * k) x * cos x ^ (2 * n + 1)) / wall n

lemma moment_zero (n : ℕ) : moment 0 n = 1 := by
  have h : (∫ x in 0..(Real.pi / 2), mon (2 * 0) x * cos x ^ (2 * n + 1)) = wall n := by
    simp [mon_zero, wall]
  rw [moment, h, div_self (wall_pos n).ne']

lemma moment_nonneg (k n : ℕ) : 0 ≤ moment k n := by
  refine div_nonneg (integral_nonneg pi_div_two_pos.le fun x hx => ?_) (wall_pos n).le
  have hc := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hx.1, pi_pos], hx.2⟩)
  exact mul_nonneg (div_nonneg (pow_nonneg hx.1 _) (by positivity)) (pow_nonneg hc _)

lemma cos_weight_deriv (q : ℕ) (x : ℝ) :
    HasDerivAt (fun t => sin t * cos t ^ (q + 1))
      ((q + 2 : ℝ) * cos x ^ (q + 2) - (q + 1 : ℝ) * cos x ^ q) x := by
  have h₀ := (hasDerivAt_cos x).fun_pow (q + 1)
  have h := (hasDerivAt_sin x).fun_mul h₀
  have hv : cos x * cos x ^ (q + 1) +
      sin x * (((q + 1 : ℕ) : ℝ) * cos x ^ (q + 1 - 1) * -sin x) =
      (q + 2 : ℝ) * cos x ^ (q + 2) - (q + 1 : ℝ) * cos x ^ q := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [show cos x ^ (q + 2) = cos x ^ q * cos x ^ 2 by rw [pow_add], pow_succ]
    linear_combination -(↑q + 1) * cos x ^ q * (sin_sq_add_cos_sq x)
  rw [hv] at h
  exact h

lemma raw_moment_step (k q : ℕ) :
    (q + 2 : ℝ) ^ 2 * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ (q + 2)) -
      ((q + 2 : ℝ) * (q + 1)) * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ q) =
      -(∫ x in 0..(Real.pi / 2), mon k x * cos x ^ (q + 2)) := by
  let a := (q + 2 : ℝ)
  let b := (q + 1 : ℝ)
  let I := ∫ x in 0..(Real.pi / 2), mon (k + 1) x * (sin x * cos x ^ (q + 1))
  have h₁ := integral_mul_deriv_eq_deriv_mul
    (u := mon (k + 2)) (v := fun x => sin x * cos x ^ (q + 1))
    (fun x _ => mon_deriv (k + 1) x) (fun x _ => cos_weight_deriv q x)
    ((mon_cont _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  have hp (d p : ℕ) : Continuous (fun x => mon d x * cos x ^ p) :=
    (mon_cont _).mul (continuous_cos.pow _)
  have h₁' : a * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ (q + 2)) -
        b * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ q) = -I := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hp _ _).const_mul a |>.intervalIntegrable _ _)
        ((hp _ _).const_mul b |>.intervalIntegrable _ _)]
    convert h₁ using 1
    · apply integral_congr
      intro x _
      dsimp [a, b]
      ring
    · simp [I, Real.sin_zero, Real.cos_pi_div_two]
  have hd (x : ℝ) :
      HasDerivAt (fun t => cos t ^ (q + 2)) (-a * (sin x * cos x ^ (q + 1))) x := by
    have h := (hasDerivAt_cos x).fun_pow (q + 2)
    have hv : ((q + 2 : ℕ) : ℝ) * cos x ^ (q + 2 - 1) * -sin x =
        -a * (sin x * cos x ^ (q + 1)) := by
      rw [show q + 2 - 1 = q + 1 by omega]
      simp only [a, Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hv] at h
    exact h
  have h₂ := integral_mul_deriv_eq_deriv_mul
    (fun x _ => mon_deriv k x) (fun x _ => hd x)
    ((mon_cont _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  have h₂' : -a * I = -(∫ x in 0..(Real.pi / 2), mon k x * cos x ^ (q + 2)) := by
    rw [← intervalIntegral.integral_const_mul]
    convert h₂ using 1
    · apply integral_congr
      intro x _
      ring
    · simp [mon_at_zero (Nat.succ_ne_zero k), Real.cos_pi_div_two]
  calc
    a ^ 2 * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ (q + 2)) -
        a * b * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ q) =
        a * (a * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ (q + 2)) -
          b * (∫ x in 0..(Real.pi / 2), mon (k + 2) x * cos x ^ q)) := by ring
    _ = _ := by rw [h₁']; linarith

lemma moment_step (k n : ℕ) :
    moment (k + 1) n =
      moment (k + 1) (n + 1) + moment k (n + 1) / (2 * (n : ℝ) + 3) ^ 2 := by
  have h := raw_moment_step (2 * k) (2 * n + 1)
  have h₁ : 2 * (k + 1) = 2 * k + 2 := by omega
  have h₂ : 2 * (n + 1) + 1 = 2 * n + 1 + 2 := by omega
  have hc : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  have hb : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hw := (wall_pos n).ne'
  simp only [moment, h₁, h₂]
  rw [wall_step]
  push_cast at h
  field_simp
  linear_combination -h


/-! The convolution keeps track of the upper cutoff in each nested sum. -/

noncomputable def d (n : ℕ) : ℝ := 2 * (n : ℝ) + 1

lemma d_pos (n : ℕ) : 0 < d n := by unfold d; positivity

lemma d_succ (n : ℕ) : d (n + 1) = 2 * (n : ℝ) + 3 := by simp [d, Nat.cast_add]; ring

lemma partial_step_zero (m : ℕ) : partialT 0 (m + 1) = partialT 0 m + 1 / d m := by
  simp [partialT, Finset.sum_range_succ, d]

lemma partial_step (k m : ℕ) :
    partialT (k + 1) (m + 1) = partialT (k + 1) m + partialT k m / d m ^ 2 := by
  simp [partialT, Finset.sum_range_succ, d]

lemma partial_at_zero (k : ℕ) : partialT k 0 = 0 := by
  cases k <;> simp [partialT]

lemma partial_nonneg (k : ℕ) (m : ℕ) : 0 ≤ partialT k m := by
  induction k generalizing m with
  | zero =>
    exact Finset.sum_nonneg fun i _ => by positivity
  | succ k ih =>
    exact Finset.sum_nonneg fun i _ => div_nonneg (ih i) (sq_nonneg _)

noncomputable def convolution (k m : ℕ) : ℝ :=
  ∑ j ∈ range (k + 1), partialT j (m + 1) * moment (k - j) m

lemma convolution_shift (k m : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range (k + 1), f j * moment (k - j) m) =
      (∑ j ∈ range (k + 1), f j * moment (k - j) (m + 1)) +
      ∑ j ∈ range k, f j / d (m + 1) ^ 2 * moment (k - (j + 1)) (m + 1) := by
  rw [Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
  simp only [Nat.sub_self, moment_zero, mul_one]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have he : k - j = (k - (j + 1)) + 1 := by omega
  nth_rw 1 [he]
  rw [moment_step, ← d_succ, ← he]
  ring

lemma convolution_step (k m : ℕ) :
    convolution k (m + 1) = convolution k m + moment k (m + 1) / d (m + 1) := by
  unfold convolution
  rw [convolution_shift k m, Finset.sum_range_succ'
    (fun j => partialT j (m + 1) * moment (k - j) (m + 1)) k]
  rw [Finset.sum_range_succ' (fun j => partialT j (m + 1 + 1) * moment (k - j) (m + 1)) k,
    partial_step_zero (m + 1)]
  simp only [Nat.sub_zero, partial_step _ (m + 1), add_mul, Finset.sum_add_distrib]
  ring

lemma convolution_eq (k m : ℕ) :
    convolution k m = ∑ j ∈ range (m + 1), moment k j / d j := by
  induction m with
  | zero =>
    unfold convolution
    rw [Finset.sum_range_succ']
    simp only [partial_step, partial_step_zero, partial_at_zero, zero_div, add_zero,
      zero_add, zero_mul, Finset.sum_const_zero, Nat.sub_zero, Finset.sum_range_one]
    ring
  | succ m ih =>
    rw [convolution_step, ih, Finset.sum_range_succ _ (m + 1)]

/-! The binomial series sums the weights multiplying the cosine moments. -/

noncomputable def coeff (n : ℕ) : ℝ := (d n * wall n)⁻¹

lemma coeff_nonneg (n : ℕ) : 0 ≤ coeff n :=
  inv_nonneg.mpr (mul_pos (d_pos n) (wall_pos n)).le

lemma coeff_binomial (n : ℕ) : coeff n = Ring.choose (- (1 / 2 : ℝ)) n * (-1) ^ n := by
  induction n with
  | zero =>
    have hw : wall 0 = 1 := by simp [wall]
    simp [coeff, hw, d]
  | succ n ih =>
    have hc := Ring.choose_smul_choose (- (1 / 2 : ℝ))
      (show n ≤ n + 1 by omega)
    rw [show (n + 1).choose n = n + 1 by
      rw [← Nat.choose_symm (show n ≤ n + 1 by omega)]
      simp, show n + 1 - n = 1 by omega, Ring.choose_one_right] at hc
    simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hc
    have hstep : coeff (n + 1) = ((2 * (n : ℝ) + 1) / (2 * n + 2)) * coeff n := by
      rw [coeff, coeff, d_succ, wall_step, d]
      have hh := (wall_pos n).ne'
      field_simp
    have hn : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    have hs : Ring.choose (-(1 / 2 : ℝ)) (n + 1) =
        -((2 * (n : ℝ) + 1) * Ring.choose (-(1 / 2 : ℝ)) n / (2 * (n : ℝ) + 2)) := by
      calc
        Ring.choose (-(1 / 2 : ℝ)) (n + 1) =
            (-((2 * (n : ℝ) + 1) * Ring.choose (-(1 / 2 : ℝ)) n)) / (2 * (n : ℝ) + 2) := by
          apply (eq_div_iff hn).2
          linear_combination 2 * hc
        _ = _ := neg_div _ _
    rw [hstep, ih, hs, pow_succ' (-1 : ℝ) n]
    ring

lemma cos_nonneg_half {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ (Real.pi / 2)) : 0 ≤ cos x :=
  cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx₁⟩

lemma sin_pos_half {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx₀ (by linarith [pi_pos])

lemma kernel_hasSum {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    HasSum (fun n => coeff n * cos x ^ (2 * n + 1)) (cos x / sin x) := by
  have hc := cos_nonneg_half hx₀.le hx₁
  have hcl : cos x < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (y := x) le_rfl hx₁ hx₀
  have hy : |-(cos x ^ 2)| < 1 := by
    rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hy' : -(cos x ^ 2) ∈ Metric.eball (0 : ℝ) 1 := by
    simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero
    (a := - (1 / 2 : ℝ))).hasSum hy'
  have hs := sin_pos_half hx₀ hx₁
  have hh : (1 + -(cos x ^ 2)) ^ (-(1 / 2 : ℝ)) = (sin x)⁻¹ := by
    rw [← sub_eq_add_neg, ← sin_sq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hs.le]
  simp only [zero_add, binomialSeries_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, hh] at h
  have he (n : ℕ) :
      cos x * (Ring.choose (-(1 / 2 : ℝ)) n * (-(cos x ^ 2)) ^ n) =
        coeff n * cos x ^ (2 * n + 1) := by
    rw [coeff_binomial, neg_pow, pow_succ (cos x) (2 * n), pow_mul (cos x) 2]
    ring
  simpa only [he, ← div_eq_mul_inv] using h.mul_left (cos x)

lemma moment_integral_term (k n : ℕ) :
    moment k n / d n =
    ∫ x in 0..(Real.pi / 2), mon (2 * k) x * (coeff n * cos x ^ (2 * n + 1)) := by
  have he (x : ℝ) : mon (2 * k) x * (coeff n * cos x ^ (2 * n + 1)) =
      coeff n * (mon (2 * k) x * cos x ^ (2 * n + 1)) := by ring
  simp_rw [he, intervalIntegral.integral_const_mul, moment, coeff]
  ring

noncomputable def cotMoment (k : ℕ) : ℝ :=
  ∫ x in 0..(Real.pi / 2), mon (2 * k) x * (cos x / sin x)

lemma cot_bound {p : ℕ} (hp : 0 < p) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    mon p x * (cos x / sin x) ≤ (Real.pi / 2) ^ p / (p.factorial : ℝ) := by
  have hs := sin_pos_half hx₀ hx₁
  have hx := Real.mul_le_sin hx₀.le hx₁
  have hx' : x / sin x ≤ (Real.pi / 2) := by
    apply (div_le_iff₀ hs).2
    calc
      x = (Real.pi / 2) * (2 / π * x) := by field_simp
      _ ≤ (Real.pi / 2) * sin x := mul_le_mul_of_nonneg_left hx pi_div_two_pos.le
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [mon, pow_succ, pow_succ]
  have hh : x ^ q ≤ (Real.pi / 2) ^ q := pow_le_pow_left₀ hx₀.le hx₁ _
  have hc : 0 ≤ cos x := cos_nonneg_half hx₀.le hx₁
  calc
    x ^ q * x / (q + 1).factorial * (cos x / sin x) =
        (x ^ q * (x / sin x) * cos x) / (q + 1).factorial := by ring
    _ ≤ ((Real.pi / 2) ^ q * (Real.pi / 2)) / (q + 1).factorial := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        x ^ q * (x / sin x) * cos x ≤ x ^ q * (x / sin x) * 1 :=
          mul_le_mul_of_nonneg_left (cos_le_one _) (by positivity)
        _ ≤ _ := by
          rw [mul_one]
          exact mul_le_mul hh hx' (by positivity) (by positivity)

lemma cot_integrable {p : ℕ} (hp : 0 < p) :
    IntervalIntegrable (fun x => mon p x * (cos x / sin x)) volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff, uIoc_of_le pi_div_two_pos.le]
  have hm : Measurable (fun x => mon p x * (cos x / sin x)) :=
    (mon_cont p).measurable.mul (continuous_cos.measurable.div continuous_sin.measurable)
  apply Integrable.mono' (integrable_const ((Real.pi / 2) ^ p / (p.factorial : ℝ))) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := (Real.pi / 2)))] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · exact cot_bound hp hx.1 hx.2
  · exact mul_nonneg (div_nonneg (pow_nonneg hx.1.le _) (by positivity))
      (div_nonneg (cos_nonneg_half hx.1.le hx.2) (sin_pos_half hx.1 hx.2).le)

lemma sum_moments_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun m : ℕ => ∑ n ∈ range m, moment k n / d n) atTop (𝓝 (cotMoment k)) := by
  let F : ℕ → ℝ → ℝ := fun m x =>
    ∑ n ∈ range m, mon (2 * k) x * (coeff n * cos x ^ (2 * n + 1))
  have hct (n : ℕ) : Continuous (fun x =>
      mon (2 * k) x * (coeff n * cos x ^ (2 * n + 1))) :=
    (mon_cont _).mul ((continuous_cos.pow _).const_mul _)
  have hfin (m : ℕ) : Continuous (F m) := by
    exact continuous_finsetSum (range m) fun n _ => hct n
  have hterm (m : ℕ) :
      (∫ x in 0..(Real.pi / 2), F m x) = ∑ n ∈ range m, moment k n / d n := by
    rw [show F m = _ from rfl, intervalIntegral.integral_finsetSum
      (fun n _ => (hct n).intervalIntegrable _ _)]
    simp_rw [moment_integral_term]
  simp_rw [← hterm]
  unfold cotMoment
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => (Real.pi / 2) ^ (2 * k) / ((2 * k).factorial : ℝ))
  · exact Eventually.of_forall fun m => (hfin m).aestronglyMeasurable
  · apply Eventually.of_forall
    intro m
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    have hm : 0 ≤ mon (2 * k) x := div_nonneg (pow_nonneg hx.1.le _) (by positivity)
    have hn (n : ℕ) : 0 ≤ mon (2 * k) x * (coeff n * cos x ^ (2 * n + 1)) :=
      mul_nonneg hm (mul_nonneg (coeff_nonneg n) (pow_nonneg (cos_nonneg_half hx.1.le hx.2) _))
    have hs := (kernel_hasSum hx.1 hx.2).mul_left (mon (2 * k) x)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun n _ => hn n)]
    apply le_trans _ (cot_bound (by omega) hx.1 hx.2)
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun i _ => hn i)
  · exact continuous_const.intervalIntegrable _ _
  · apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    exact ((kernel_hasSum hx.1 hx.2).mul_left (mon (2 * k) x)).tendsto_sum_nat

/-! The boundary terms vanish as the upper cutoff goes to infinity. -/

lemma moment_bound (k n : ℕ) :
    moment (k + 1) n ≤ mon (2 * (k + 1)) (Real.pi / 2) / d (n + 1) := by
  let p := 2 * (k + 1)
  have hp : p = 2 * k + 2 := by dsimp [p]; omega
  have hi : (∫ x in 0..(Real.pi / 2), sin x ^ 2 * cos x ^ (2 * n + 1)) = wall n / d (n + 1) := by
    have he (x : ℝ) : sin x ^ 2 * cos x ^ (2 * n + 1) =
        cos x ^ (2 * n + 1) - cos x ^ (2 * (n + 1) + 1) := by
      rw [sin_sq, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub ((continuous_cos.fun_pow _).intervalIntegrable _ _)
        ((continuous_cos.fun_pow _).intervalIntegrable _ _)]
    change wall n - wall (n + 1) = wall n / d (n + 1)
    rw [wall_step, d_succ]
    have hd : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    field_simp
    ring
  change (∫ x in 0..(Real.pi / 2), mon p x * cos x ^ (2 * n + 1)) / wall n ≤
    mon p (Real.pi / 2) / d (n + 1)
  apply (div_le_iff₀ (wall_pos n)).2
  rw [div_mul_eq_mul_div, mul_div_assoc, ← hi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on pi_div_two_pos.le
    (((mon_cont _).mul (continuous_cos.pow _)).intervalIntegrable _ _)
    ((((continuous_sin.pow _).mul (continuous_cos.pow _)).const_mul _).intervalIntegrable _ _)
  intro x hx
  have hc := cos_nonneg_half hx.1 hx.2
  have hs : 0 ≤ sin x := sin_nonneg_of_mem_Icc ⟨hx.1, by linarith [hx.2, pi_pos]⟩
  change mon p x * cos x ^ (2 * n + 1) ≤ mon p (Real.pi / 2) * (sin x ^ 2 * cos x ^ (2 * n + 1))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hc _)
  have hsin : x ≤ (Real.pi / 2) * sin x := calc
    x = (Real.pi / 2) * (2 / π * x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin hx.1 hx.2) pi_div_two_pos.le
  have hxx : x ^ 2 ≤ (Real.pi / 2) ^ 2 * sin x ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx.1 hsin _
  have hpow := pow_le_pow_left₀ hx.1 hx.2 (2 * k)
  simp only [mon, hp, pow_add]
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    x ^ (2 * k) * x ^ 2 ≤ (Real.pi / 2) ^ (2 * k) * ((Real.pi / 2) ^ 2 * sin x ^ 2) :=
      mul_le_mul hpow hxx (sq_nonneg _) (by positivity)
    _ = _ := by ring

lemma inv_succ_tendsto : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

lemma partial_le_sum_moments (j m : ℕ) :
    partialT j (m + 1) ≤ ∑ n ∈ range (m + 1), moment j n / d n := by
  rw [← convolution_eq, convolution, Finset.sum_range_succ _ j]
  simp only [Nat.sub_self, moment_zero, mul_one]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun i _ => mul_nonneg (partial_nonneg _ _) (moment_nonneg _ _))

lemma partial_average (j : ℕ) :
    Tendsto (fun m : ℕ => partialT j (m + 1) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
  cases j with
  | zero =>
    have hd : Tendsto (fun n : ℕ => 1 / d n) atTop (𝓝 0) := by
      simp only [one_div, d]
      exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop' (by norm_num : (0 : ℝ) < 2)).atTop_add
          tendsto_const_nhds)
    simpa only [partialT, d, Function.comp_def, Nat.cast_add, Nat.cast_one, div_eq_inv_mul]
      using hd.cesaro.comp (tendsto_add_atTop_nat 1)
  | succ j =>
    have hs := (sum_moments_tendsto (k := j + 1) (by omega)).comp (tendsto_add_atTop_nat 1)
    have ht : Tendsto (fun m : ℕ =>
        (∑ n ∈ range (m + 1), moment (j + 1) n / d n) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using hs.mul inv_succ_tendsto
    refine squeeze_zero (fun m => div_nonneg (partial_nonneg _ _) (by positivity)) (fun m => ?_) ht
    exact div_le_div_of_nonneg_right (partial_le_sum_moments _ _) (by positivity)

lemma convolution_error_tendsto {k j : ℕ} (hj : j < k) :
    Tendsto (fun m : ℕ => partialT j (m + 1) * moment (k - j) m) atTop (𝓝 0) := by
  obtain ⟨r, hr⟩ : ∃ r, k - j = r + 1 := ⟨k - j - 1, by omega⟩
  let C := mon (2 * (r + 1)) (Real.pi / 2)
  have hC : 0 ≤ C := by dsimp [C, mon]; positivity
  have ht := (partial_average j).mul_const C
  rw [zero_mul] at ht
  refine squeeze_zero (fun m => mul_nonneg (partial_nonneg _ _) (moment_nonneg _ _))
    (fun m => ?_) ht
  have hm : moment (k - j) m ≤ C / ((m : ℝ) + 1) := by
    rw [hr]
    apply (moment_bound r m).trans
    apply div_le_div_of_nonneg_left hC (by positivity)
    rw [d_succ]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  calc
    partialT j (m + 1) * moment (k - j) m ≤
        partialT j (m + 1) * (C / ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hm (partial_nonneg _ _)
    _ = _ := by ring

lemma tendsto_partial_cot {k : ℕ} (hk : 0 < k) :
    Tendsto (partialT k) atTop (𝓝 (cotMoment k)) := by
  have hconv (m : ℕ) :
      (∑ n ∈ range (m + 1), moment k n / d n) -
        (∑ j ∈ range k, partialT j (m + 1) * moment (k - j) m) = partialT k (m + 1) := by
    rw [← convolution_eq, convolution, Finset.sum_range_succ _ k]
    simp [moment_zero]
  have hsum := (sum_moments_tendsto hk).comp (tendsto_add_atTop_nat 1)
  have herr : Tendsto (fun m : ℕ => ∑ j ∈ range k, partialT j (m + 1) * moment (k - j) m)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (s := range k) (fun j hj => convolution_error_tendsto (Finset.mem_range.mp hj))
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Function.comp_def, sub_zero, hconv] using hsum.sub herr

/-! Fourier moments of normalized monomials reduce by integration by parts. -/

noncomputable def freq (n : ℕ) : ℝ := 2 * ((n : ℝ) + 1)

lemma freq_pos (n : ℕ) : 0 < freq n := by unfold freq; positivity

noncomputable def cosMoment (p n : ℕ) : ℝ :=
  ∫ x in 0..(Real.pi / 2), mon p x * cos (freq n * x)

noncomputable def sinMoment (p n : ℕ) : ℝ :=
  ∫ x in 0..(Real.pi / 2), mon p x * sin (freq n * x)

lemma freq_endpoint (n : ℕ) : freq n * (Real.pi / 2) = ((n + 1 : ℕ) : ℝ) * π := by
  push_cast
  unfold freq
  ring

lemma cosMoment_succ (p n : ℕ) :
    freq n * cosMoment (p + 1) n = -sinMoment p n := by
  have hd (x : ℝ) : HasDerivAt (fun t => sin (freq n * t))
      (freq n * cos (freq n * x)) x := by
    have hu : HasDerivAt (fun t : ℝ => freq n * t) (freq n) x := by
      simpa using (hasDerivAt_id x).const_mul (freq n)
    have hv := (Real.hasDerivAt_sin (freq n * x)).comp x hu
    change HasDerivAt (fun t => sin (freq n * t)) (cos (freq n * x) * freq n) x at hv
    rwa [mul_comm (cos (freq n * x))] at hv
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => mon_deriv p x) (fun x _ => hd x)
    ((mon_cont _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  simp only [freq_endpoint, sin_nat_mul_pi, mul_zero, sin_zero, sub_self, zero_sub] at h
  rw [cosMoment, sinMoment, ← intervalIntegral.integral_const_mul]
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x _
  ring

lemma sinMoment_succ (p n : ℕ) :
    freq n * sinMoment (p + 1) n =
      -mon (p + 1) (Real.pi / 2) * (-1) ^ (n + 1) + cosMoment p n := by
  have hd (x : ℝ) : HasDerivAt (fun t => -cos (freq n * t))
      (freq n * sin (freq n * x)) x := by
    have hu : HasDerivAt (fun t : ℝ => freq n * t) (freq n) x := by
      simpa using (hasDerivAt_id x).const_mul (freq n)
    have hv := ((Real.hasDerivAt_cos (freq n * x)).comp x hu).neg
    change HasDerivAt (fun t => -cos (freq n * t)) (-(-sin (freq n * x) * freq n)) x at hv
    rwa [neg_mul, neg_neg, mul_comm (sin (freq n * x))] at hv
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => mon_deriv p x) (fun x _ => hd x)
    ((mon_cont _).intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  simp only [freq_endpoint, cos_nat_mul_pi, mul_zero, cos_zero,
    mon_at_zero (Nat.succ_ne_zero p), zero_mul, mul_neg, intervalIntegral.integral_neg] at h
  rw [sinMoment, ← intervalIntegral.integral_const_mul]
  have he : (fun x : ℝ => freq n * (mon (p + 1) x * sin (freq n * x))) =
      fun x => mon (p + 1) x * (freq n * sin (freq n * x)) := by
    funext x
    ring
  rw [he, h, cosMoment]
  ring

lemma sinMoment_zero (n : ℕ) : freq n * sinMoment 0 n = 1 - (-1) ^ (n + 1) := by
  have hd (x : ℝ) : HasDerivAt (fun t => -cos (freq n * t))
      (freq n * sin (freq n * x)) x := by
    have hu : HasDerivAt (fun t : ℝ => freq n * t) (freq n) x := by
      simpa using (hasDerivAt_id x).const_mul (freq n)
    have hv := ((Real.hasDerivAt_cos (freq n * x)).comp x hu).neg
    change HasDerivAt (fun t => -cos (freq n * t)) (-(-sin (freq n * x) * freq n)) x at hv
    rwa [neg_mul, neg_neg, mul_comm (sin (freq n * x))] at hv
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) 0 (Real.pi / 2))
  rw [sinMoment]
  simp only [mon_zero, one_mul, ← intervalIntegral.integral_const_mul]
  rw [h, freq_endpoint, cos_nat_mul_pi, mul_zero, cos_zero]
  ring

lemma cosMoment_one (n : ℕ) :
    cosMoment 1 n = ((-1) ^ (n + 1) - 1) / freq n ^ 2 := by
  apply (eq_div_iff (pow_ne_zero _ (freq_pos n).ne')).2
  have h := congrArg (fun x => freq n * x) (cosMoment_succ 0 n)
  rw [mul_neg, sinMoment_zero] at h
  linear_combination h

lemma cosMoment_step (p n : ℕ) :
    cosMoment (p + 2) n =
      (mon (p + 1) (Real.pi / 2) * (-1) ^ (n + 1) - cosMoment p n) / freq n ^ 2 := by
  apply (eq_div_iff (pow_ne_zero _ (freq_pos n).ne')).2
  have h := congrArg (fun x => freq n * x) (cosMoment_succ (p + 1) n)
  rw [mul_neg, sinMoment_succ] at h
  linear_combination h

noncomputable def zTerm (j n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ (2 * j + 1)

lemma summable_zTerm {j : ℕ} (hj : 0 < j) : Summable (zTerm j) := by
  have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (2 * j + 1)) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  change Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * j + 1))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

lemma tsum_zTerm (j : ℕ) : ∑' n, zTerm j n = zetaOdd j := rfl

lemma alternating_summable {j : ℕ} (hj : 0 < j) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n * zTerm j n) :=
  (summable_zTerm hj).alternating

lemma alternating_tsum {j : ℕ} (hj : 0 < j) :
    ∑' n : ℕ, (-1 : ℝ) ^ n * zTerm j n = eta j := by
  let f := zTerm j
  have hf : Summable f := summable_zTerm hj
  have he : Summable (fun n => f (2 * n)) := hf.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have ho : Summable (fun n => f (2 * n + 1)) :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)))
  have hh := (he.hasSum.even_add_odd ho.hasSum).tsum_eq
  have hpow (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by rw [pow_mul]; norm_num
  have hpow' (n : ℕ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by rw [pow_succ, hpow, one_mul]
  have haf : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * f n)
      ((∑' n, f (2 * n)) - (∑' n, f (2 * n + 1))) := by
    rw [sub_eq_add_neg]
    exact HasSum.even_add_odd (by simpa only [hpow, one_mul] using he.hasSum)
      (by simpa only [hpow', neg_one_mul] using ho.hasSum.neg)
  have hoeq : (∑' n : ℕ, f (2 * n + 1)) =
      (1 / 2 ^ (2 * j + 1)) * zetaOdd j := by
    have hpt (n : ℕ) : f (2 * n + 1) = (1 / 2 ^ (2 * j + 1)) * f n := by
      dsimp [f, zTerm]
      push_cast
      rw [show 2 * (n : ℝ) + 1 + 1 = 2 * ((n : ℝ) + 1) by ring, mul_pow]
      rw [one_div_mul_one_div]
    simp_rw [hpt, tsum_mul_left]
    rfl
  change (∑' n : ℕ, (-1 : ℝ) ^ n * f n) = _
  rw [haf.tsum_eq, eta, if_neg hj.ne']
  change (∑' n, f n) = _ at hh
  change zetaOdd j = _ at hh
  rw [hoeq] at hh
  rw [hoeq]
  rw [pow_succ (2 : ℝ)] at hh ⊢
  linarith [show (1 / (2 : ℝ) ^ (2 * j)) * zetaOdd j =
    2 * ((1 / ((2 : ℝ) ^ (2 * j) * 2)) * zetaOdd j) by ring]

noncomputable def fTerm (k j n : ℕ) : ℝ := cosMoment (2 * k + 1) n * zTerm j n

lemma fTerm_zero (j n : ℕ) :
    fTerm 0 j n = (1 / 4 : ℝ) *
      (((-1 : ℝ) ^ (n + 1) * zTerm (j + 1) n) - zTerm (j + 1) n) := by
  change cosMoment 1 n * zTerm j n = _
  rw [cosMoment_one]
  simp only [zTerm, freq]
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
    pow_add _ (2 * j + 1) 2, mul_pow (2 : ℝ)]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma fTerm_step (k j n : ℕ) :
    fTerm (k + 1) j n = (1 / 4 : ℝ) *
      (mon (2 * (k + 1)) (Real.pi / 2) * ((-1 : ℝ) ^ (n + 1) * zTerm (j + 1) n) -
        fTerm k (j + 1) n) := by
  have h : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by omega
  have h' : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  simp only [fTerm, h, cosMoment_step, h', zTerm, freq]
  rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
    pow_add _ (2 * j + 1) 2, mul_pow (2 : ℝ)]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma signed_zTerm_summable (j : ℕ) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * zTerm (j + 1) n) := by
  simpa only [pow_succ, mul_neg_one, neg_mul] using (alternating_summable (j := j + 1) (by omega)).neg

lemma signed_zTerm_tsum (j : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * zTerm (j + 1) n = -eta (j + 1) := by
  simp only [pow_succ, mul_neg_one, neg_mul, tsum_neg, alternating_tsum (show 0 < j + 1 by omega)]

lemma summable_fTerm (k j : ℕ) : Summable (fTerm k j) := by
  induction k generalizing j with
  | zero =>
    change Summable (fun n => fTerm 0 j n)
    simp_rw [fTerm_zero]
    exact ((signed_zTerm_summable j).sub (summable_zTerm (by omega))).mul_left _
  | succ k ih =>
    change Summable (fun n => fTerm (k + 1) j n)
    simp_rw [fTerm_step]
    exact (((signed_zTerm_summable j).mul_left _).sub (ih (j + 1))).mul_left _

noncomputable def fourierSum (k j : ℕ) : ℝ := ∑' n, fTerm k j n

lemma fourierSum_zero (j : ℕ) :
    fourierSum 0 j = -(eta (j + 1) + zetaOdd (j + 1)) / 4 := by
  simp_rw [fourierSum, fTerm_zero, tsum_mul_left,
    (signed_zTerm_summable j).tsum_sub (summable_zTerm (j := j + 1) (by omega)),
    signed_zTerm_tsum, tsum_zTerm]
  ring

lemma fourierSum_step (k j : ℕ) :
    fourierSum (k + 1) j =
      -(mon (2 * (k + 1)) (Real.pi / 2) * eta (j + 1) + fourierSum k (j + 1)) / 4 := by
  unfold fourierSum
  simp_rw [fTerm_step, tsum_mul_left,
    ((signed_zTerm_summable j).mul_left (mon (2 * (k + 1)) (Real.pi / 2))).tsum_sub (summable_fTerm k (j + 1)),
    tsum_mul_left, signed_zTerm_tsum]
  ring

lemma fourierSum_explicit (k j : ℕ) :
    fourierSum k j =
      (∑ i ∈ range (k + 1), (-(1 / 4) : ℝ) ^ (i + 1) *
        mon (2 * (k - i)) (Real.pi / 2) * eta (j + i + 1)) +
      (-(1 / 4) : ℝ) ^ (k + 1) * zetaOdd (j + k + 1) := by
  induction k generalizing j with
  | zero =>
    rw [fourierSum_zero, Finset.sum_range_one]
    simp [mon_zero]
    ring
  | succ k ih =>
    rw [fourierSum_step, ih (j + 1), Finset.sum_range_succ'
      (fun i => (-(1 / 4) : ℝ) ^ (i + 1) * mon (2 * (k + 1 - i)) (Real.pi / 2) * eta (j + i + 1)) (k + 1)]
    simp only [Nat.sub_zero, Nat.zero_add, Nat.add_zero, pow_one]
    have h (i : ℕ) : (-(1 / 4) : ℝ) ^ (i + 1 + 1) *
        mon (2 * (k + 1 - (i + 1))) (Real.pi / 2) * eta (j + (i + 1) + 1) =
        (-(1 / 4) : ℝ) *
          ((-(1 / 4) : ℝ) ^ (i + 1) * mon (2 * (k - i)) (Real.pi / 2) * eta (j + 1 + i + 1)) := by
      rw [show k + 1 - (i + 1) = k - i by omega,
        show j + (i + 1) + 1 = j + 1 + i + 1 by omega, pow_succ]
      ring
    simp_rw [h]
    rw [← Finset.mul_sum]
    rw [show j + (k + 1) + 1 = j + 1 + k + 1 by omega, pow_succ' (-(1 / 4) : ℝ) (k + 1)]
    ring

/-! Apply the logarithm series inside the unit disk, then pass to its boundary. -/

noncomputable def circle (x : ℝ) : ℂ := Complex.exp ((↑(2 * x) : ℂ) * Complex.I)

noncomputable def logKernel (r x : ℝ) : ℝ := -log ‖1 - (r : ℂ) * circle x‖

lemma circle_norm (x : ℝ) : ‖circle x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma logKernel_norm_sq (r x : ℝ) :
    ‖1 - (r : ℂ) * circle x‖ ^ 2 = (1 - r) ^ 2 + 4 * r * sin x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, circle_norm]
  simp only [norm_one, one_pow, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_mul,
    Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold circle
  rw [Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
    Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero]
  rw [Real.cos_two_mul_eq_one_sub]
  ring

lemma logKernel_one {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    logKernel 1 x = -log (2 * sin x) := by
  unfold logKernel
  have hp : 0 ≤ 2 * sin x := by linarith [sin_pos_half hx₀ hx₁]
  congr 2
  have h := logKernel_norm_sq 1 x
  have hh : ‖1 - ((1 : ℝ) : ℂ) * circle x‖ ^ 2 = (2 * sin x) ^ 2 := by
    rw [h]
    ring
  have he := (sq_eq_sq_iff_abs_eq_abs _ _).1 hh
  simpa only [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hp] using he

lemma logKernel_bound {r x : ℝ} (hr₀ : 1 / 2 ≤ r) (hr₁ : r ≤ 1)
    (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    ‖logKernel r x‖ ≤ log 2 - log (sin x) := by
  have hs := sin_pos_half hx₀ hx₁
  have hr : 0 ≤ r := by linarith
  have hlow : sin x ≤ ‖1 - (r : ℂ) * circle x‖ := by
    have H := logKernel_norm_sq r x
    have h₁ : 1 ≤ 4 * r := by linarith
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (sin x))
    nlinarith [norm_nonneg (1 - (r : ℂ) * circle x), sq_nonneg (1 - r)]
  have hu : ‖1 - (r : ℂ) * circle x‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) ((r : ℂ) * circle x)
    rw [norm_one, norm_mul, circle_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr] at h
    linarith
  have hp := hs.trans_le hlow
  have hlog := Real.log_le_log hs hlow
  have hlog' := Real.log_le_log hp hu
  have hneg : log (sin x) ≤ 0 := log_nonpos hs.le (sin_le_one _)
  have hpos : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [Real.norm_eq_abs, logKernel, abs_neg, abs_le]
  constructor <;> linarith

lemma logKernel_hasSum {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (x : ℝ) :
    HasSum (fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1) * cos (freq n * x))
      (logKernel r x) := by
  let z := (r : ℂ) * circle x
  have hn : ‖z‖ < 1 := by
    simpa [z, norm_mul, circle_norm, Real.norm_eq_abs, abs_of_nonneg hr₀] using hr₁
  have h' : HasSum (fun n : ℕ => z ^ (n + 1) / ((n + 1 : ℕ) : ℂ))
      (-Complex.log (1 - z)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using Complex.hasSum_taylorSeries_neg_log' hn
  have hreal := Complex.reCLM.hasSum h'
  have hterm (n : ℕ) :
      (z ^ (n + 1) / ((n + 1 : ℕ) : ℂ)).re =
        r ^ (n + 1) / ((n : ℝ) + 1) * cos (freq n * x) := by
    have hpow : circle x ^ (n + 1) =
        Complex.exp ((↑(freq n * x) : ℂ) * Complex.I) := by
      unfold circle
      rw [← Complex.exp_nat_mul]
      congr 1
      unfold freq
      push_cast
      ring
    have he : z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) =
        ((r ^ (n + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) *
          Complex.exp ((↑(freq n * x) : ℂ) * Complex.I) := by
      rw [show z = (r : ℂ) * circle x from rfl, mul_pow, hpow]
      push_cast
      ring
    rw [he, Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, sub_zero, sub_self, add_zero]
  simpa only [Complex.reCLM_apply, hterm, Complex.neg_re, Complex.log_re, logKernel, z] using hreal

lemma mon_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℕ) : 0 ≤ mon p x :=
  div_nonneg (pow_nonneg hx _) (by positivity)

lemma mon_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (p : ℕ) :
    mon p x ≤ mon p y :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy _) (by positivity)

lemma logKernel_integral_hasSum (p : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    HasSum (fun n : ℕ => r ^ (n + 1) / ((n : ℝ) + 1) * cosMoment p n)
      (∫ x in 0..(Real.pi / 2), mon p x * logKernel r x) := by
  let F (n : ℕ) (x : ℝ) := mon p x * (r ^ (n + 1) / ((n : ℝ) + 1) * cos (freq n * x))
  have hC (n : ℕ) : Continuous (F n) := by
    unfold F
    exact (mon_cont _).mul (continuous_const.mul (continuous_cos.comp (continuous_const.mul continuous_id)))
  have hB : Summable (fun n : ℕ => mon p (Real.pi / 2) * r ^ (n + 1)) :=
    (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr₀ hr₁))).mul_left _
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := (Real.pi / 2)) (μ := volume)
    (F := F) (f := fun x => mon p x * logKernel r x)
    (fun n _ => mon p (Real.pi / 2) * r ^ (n + 1))
    (fun n => (hC n).aestronglyMeasurable) ?_ (.of_forall fun _ _ => hB)
    intervalIntegrable_const (.of_forall fun x _ => (logKernel_hasSum hr₀ hr₁ x).mul_left (mon p x))
  · have h (n : ℕ) :
        (∫ x in 0..(Real.pi / 2), F n x) = r ^ (n + 1) / ((n : ℝ) + 1) * cosMoment p n := by
      rw [cosMoment, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      unfold F
      ring
    simpa only [h] using hsum
  · intro n
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    have hd : r ^ (n + 1) / ((n : ℝ) + 1) ≤ r ^ (n + 1) := by
      apply div_le_self (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdn : 0 ≤ r ^ (n + 1) / ((n : ℝ) + 1) := by positivity
    change ‖mon p x * (r ^ (n + 1) / ((n : ℝ) + 1) * cos (freq n * x))‖ ≤ mon p (Real.pi / 2) * r ^ (n + 1)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (mon_nonneg hx.1.le _), Real.norm_of_nonneg hdn]
    calc
      mon p x * (r ^ (n + 1) / ((n : ℝ) + 1) * ‖cos (freq n * x)‖) ≤
          mon p x * (r ^ (n + 1) / ((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ (mon_nonneg hx.1.le _)
        exact mul_le_of_le_one_right hdn (by simpa [Real.norm_eq_abs] using abs_cos_le_one (freq n * x))
      _ ≤ _ := mul_le_mul (mon_mono hx.1.le hx.2 _) hd hdn (mon_nonneg pi_div_two_pos.le _)

noncomputable def radius (m : ℕ) : ℝ := 1 - ((m : ℝ) + 2)⁻¹

lemma radius_lower (m : ℕ) : 1 / 2 ≤ radius m := by
  unfold radius
  have h : ((m : ℝ) + 2)⁻¹ ≤ (2 : ℝ)⁻¹ := by
    exact inv_anti₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  linarith

lemma radius_nonneg (m : ℕ) : 0 ≤ radius m := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (radius_lower m)

lemma radius_lt_one (m : ℕ) : radius m < 1 := by
  have h : 0 < ((m : ℝ) + 2)⁻¹ := by positivity
  unfold radius
  linarith

lemma radius_tendsto : Tendsto radius atTop (𝓝 1) := by
  have h : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  unfold radius
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h

lemma logKernel_tendsto {x : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ (Real.pi / 2)) :
    Tendsto (fun m => logKernel (radius m) x) atTop (𝓝 (-log (2 * sin x))) := by
  have hc : Continuous (fun r : ℝ => ‖1 - (r : ℂ) * circle x‖) := by fun_prop
  have hn : ‖1 - ((1 : ℝ) : ℂ) * circle x‖ ≠ 0 := by
    intro hh
    have he := logKernel_norm_sq 1 x
    rw [hh] at he
    nlinarith [sq_pos_of_pos (sin_pos_half hx₀ hx₁)]
  have hlog : ContinuousAt log ‖1 - ((1 : ℝ) : ℂ) * circle x‖ :=
    Real.continuousAt_log hn
  have hcomp : ContinuousAt (fun r => logKernel r x) 1 :=
    (ContinuousAt.comp' (f := fun r : ℝ => ‖1 - (r : ℂ) * circle x‖)
      hlog (hc.continuousAt (x := (1 : ℝ)))).neg
  rw [← logKernel_one hx₀ hx₁]
  exact hcomp.tendsto.comp radius_tendsto

lemma log_sin_integrable : IntervalIntegrable (fun x : ℝ => log (sin x)) volume 0 (Real.pi / 2) :=
  intervalIntegrable_log_sin

lemma logKernel_integrals_tendsto (p : ℕ) :
    Tendsto (fun m => ∫ x in 0..(Real.pi / 2), mon p x * logKernel (radius m) x) atTop
      (𝓝 (∫ x in 0..(Real.pi / 2), mon p x * (-log (2 * sin x)))) := by
  have hbound : IntervalIntegrable (fun x => mon p (Real.pi / 2) * (log 2 - log (sin x))) volume 0 (Real.pi / 2) :=
    (intervalIntegrable_const.sub log_sin_integrable).const_mul _
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun x => mon p (Real.pi / 2) * (log 2 - log (sin x))) ?_ ?_ hbound ?_
  · apply Eventually.of_forall
    intro m
    have hm : Measurable (fun x => mon p x * logKernel (radius m) x) := by
      have hc : Continuous (fun x : ℝ => ‖1 - (radius m : ℂ) * circle x‖) := by
        unfold circle
        fun_prop
      exact (mon_cont _).measurable.mul (Real.measurable_log.comp hc.measurable).neg
    exact hm.aestronglyMeasurable
  · apply Eventually.of_forall
    intro m
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    rw [norm_mul, Real.norm_of_nonneg (mon_nonneg hx.1.le _)]
    have hB := logKernel_bound (radius_lower m) (radius_lt_one m).le hx.1 hx.2
    exact mul_le_mul (mon_mono hx.1.le hx.2 _) hB (norm_nonneg _) (mon_nonneg pi_div_two_pos.le _)
  · apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    exact (logKernel_tendsto hx.1 hx.2).const_mul _

lemma logFourier (k : ℕ) :
    (∫ x in 0..(Real.pi / 2), mon (2 * k + 1) x * (-log (2 * sin x))) = fourierSum k 0 := by
  have hsum m := (logKernel_integral_hasSum (2 * k + 1) (radius_nonneg m) (radius_lt_one m)).tsum_eq
  have he (m n : ℕ) : radius m ^ (n + 1) / ((n : ℝ) + 1) * cosMoment (2 * k + 1) n =
      radius m ^ (n + 1) * fTerm k 0 n := by
    unfold fTerm zTerm
    ring
  simp_rw [he] at hsum
  have ht := tendsto_tsum_of_dominated_convergence (summable_fTerm k 0).norm
      (f := fun m n => radius m ^ (n + 1) * fTerm k 0 n)
      (g := fTerm k 0) (fun n => by simpa using (radius_tendsto.pow (n + 1)).mul_const (fTerm k 0 n))
      (Eventually.of_forall fun m n => by
        rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (radius_nonneg m) _)]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (radius_nonneg m) (radius_lt_one m).le))
  exact tendsto_nhds_unique (logKernel_integrals_tendsto (2 * k + 1))
    (ht.congr (fun m => hsum m))

/-! Integration by parts transfers the cotangent moment to the logarithm integral. -/

lemma x_log_sin_tendsto :
    Tendsto (fun x : ℝ => x * log (sin x)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => sin x * log (sin x)) :=
    Real.continuous_mul_log.comp continuous_sin
  have h := (hc.continuousAt (x := 0)).tendsto
  have ht : Tendsto (fun x : ℝ => -(Real.pi / 2) * (sin x * log (sin x))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sin_zero, zero_mul, mul_zero] using
      (h.mono_left nhdsWithin_le_nhds).const_mul (-(Real.pi / 2))
  apply (tendsto_zero_iff_norm_tendsto_zero).2
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ ht
  have hx₀ : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hx₁ : ∀ᶠ x : ℝ in 𝓝[>] 0, x < (Real.pi / 2) :=
    nhdsWithin_le_nhds (Iio_mem_nhds pi_div_two_pos)
  filter_upwards [hx₀, hx₁] with x h₀ h₁
  have hs := sin_pos_half h₀ h₁.le
  have hl : log (sin x) ≤ 0 := log_nonpos hs.le (sin_le_one _)
  have hxs : x ≤ (Real.pi / 2) * sin x := calc
    x = (Real.pi / 2) * (2 / π * x) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.mul_le_sin h₀.le h₁.le) pi_div_two_pos.le
  rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos h₀.le hl)]
  have hh := mul_le_mul_of_nonneg_right hxs (neg_nonneg.mpr hl)
  linarith only [show -(x * log (sin x)) = x * (-log (sin x)) by ring,
    show -(Real.pi / 2) * (sin x * log (sin x)) = ((Real.pi / 2) * sin x) * (-log (sin x)) by ring, hh]

lemma mon_log_sin_tendsto (p : ℕ) :
    Tendsto (fun x : ℝ => mon (p + 1) x * log (sin x)) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun x : ℝ => x ^ p / ((p + 1).factorial : ℝ)) := by fun_prop
  have h := ((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).mul x_log_sin_tendsto
  have he (x : ℝ) :
      x ^ p / ↑(p + 1).factorial * (x * log (sin x)) =
      mon (p + 1) x * log (sin x) := by
    rw [mon, pow_succ]
    ring
  simpa only [he, mul_zero] using h

lemma cotMoment_log (k : ℕ) :
    cotMoment (k + 1) =
      mon (2 * (k + 1)) (Real.pi / 2) * log 2 +
      ∫ x in 0..(Real.pi / 2), mon (2 * k + 1) x * (-log (2 * sin x)) := by
  let p := 2 * k + 1
  have hp : p + 1 = 2 * (k + 1) := by dsimp [p]; omega
  have hlog : IntervalIntegrable (fun x => mon p x * log (sin x)) volume 0 (Real.pi / 2) :=
    log_sin_integrable.continuousOn_mul (mon_cont _).continuousOn
  have hcot := cot_integrable (p := p + 1) (by omega)
  have hd (x : ℝ) (hx : x ∈ Ioo 0 (Real.pi / 2)) :
      HasDerivAt (fun x => mon (p + 1) x * log (sin x))
        (mon p x * log (sin x) + mon (p + 1) x * (cos x / sin x)) x := by
    have hl := (Real.hasDerivAt_log (sin_pos_half hx.1 hx.2.le).ne').comp x (hasDerivAt_sin x)
    have hh : (sin x)⁻¹ * cos x = cos x / sin x := by ring
    rw [hh] at hl
    exact (mon_deriv p x).fun_mul hl
  have hright : Tendsto (fun x => mon (p + 1) x * log (sin x)) (𝓝[<] (Real.pi / 2)) (𝓝 0) := by
    have hc := (Real.continuousAt_log (x := sin (Real.pi / 2)) (by simp)).comp
      (continuous_sin.continuousAt (x := (Real.pi / 2)))
    have htt : ContinuousAt (fun x => mon (p + 1) x * log (sin x)) (Real.pi / 2) :=
      ((mon_cont (p + 1)).continuousAt (x := (Real.pi / 2))).mul hc
    simpa only [sin_pi_div_two, log_one, mul_zero] using
      htt.tendsto.mono_left nhdsWithin_le_nhds
  have he := integral_eq_sub_of_hasDerivAt_of_tendsto pi_div_two_pos hd
    (hlog.add hcot) (mon_log_sin_tendsto p) hright
  rw [intervalIntegral.integral_add hlog hcot, sub_self] at he
  have hmon : (∫ x in 0..(Real.pi / 2), mon p x) = mon (p + 1) (Real.pi / 2) := by
    simpa only [mon_at_zero (Nat.succ_ne_zero p), sub_zero] using
      integral_eq_sub_of_hasDerivAt (a := 0) (b := (Real.pi / 2)) (fun x _ => mon_deriv p x)
        ((mon_cont p).intervalIntegrable _ _)
  have hh :
      (∫ x in 0..(Real.pi / 2), mon p x * (-log (2 * sin x))) =
        -log 2 * mon (p + 1) (Real.pi / 2) - ∫ x in 0..(Real.pi / 2), mon p x * log (sin x) := by
    rw [← hmon, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        ((mon_cont p).const_mul (-log 2) |>.intervalIntegrable _ _) hlog]
    apply intervalIntegral.integral_congr_ae
    apply Eventually.of_forall
    intro x hx
    rw [uIoc_of_le pi_div_two_pos.le] at hx
    rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) (sin_pos_half hx.1 hx.2).ne']
    ring
  rw [cotMoment, ← hp]
  change _ = mon (p + 1) (Real.pi / 2) * log 2 + ∫ x in 0..(Real.pi / 2), mon p x * (-log (2 * sin x))
  rw [hh]
  linarith only [he, show mon (p + 1) (Real.pi / 2) * log 2 + (-log 2) * mon (p + 1) (Real.pi / 2) = 0 by ring]

lemma cotMoment_explicit (k : ℕ) :
    cotMoment (k + 1) =
      (∑ j ∈ range (k + 1), (-(1 / 4) : ℝ) ^ j *
        mon (2 * (k + 1 - j)) (Real.pi / 2) * eta j) +
      (-(1 / 4) : ℝ) ^ (k + 1) * (eta (k + 1) + zetaOdd (k + 1)) := by
  rw [cotMoment_log, logFourier, fourierSum_explicit, Finset.sum_range_succ _ k]
  rw [Finset.sum_range_succ' (fun j : ℕ =>
    (-(1 / 4) : ℝ) ^ j * mon (2 * (k + 1 - j)) (Real.pi / 2) * eta j) k]
  have hη : eta 0 = log 2 := by simp [eta]
  simp only [Nat.sub_self, Nat.sub_zero, Nat.mul_zero, mon_zero, mul_one, pow_zero, one_mul,
    Nat.zero_add, hη]
  have hs (j : ℕ) : k + 1 - (j + 1) = k - j := by omega
  simp only [hs]
  ring

lemma scale_term {N j : ℕ} (hj : j ≤ N) :
    (-(1 / 4) : ℝ) ^ j * mon (2 * (N - j)) (Real.pi / 2) =
      (1 / (2 : ℝ) ^ (2 * N)) *
        ((-1 : ℝ) ^ j * π ^ (2 * N - 2 * j) / ((2 * N - 2 * j).factorial : ℝ)) := by
  have hm : 2 * (N - j) = 2 * N - 2 * j := by omega
  have hN : 2 * N = 2 * j + 2 * (N - j) := by omega
  have hh : (-(1 / 4) : ℝ) ^ j = (-1 : ℝ) ^ j / (2 : ℝ) ^ (2 * j) := by
    rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, ← div_pow]
    norm_num
  have hpow : (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ (2 * (N - j)) := by
    rw [← pow_add, ← hN]
  rw [hh, mon, div_pow, ← hm, hpow]
  ring

lemma eta_add_zeta {N : ℕ} (hN : 0 < N) :
    eta N + zetaOdd N = 2 * (1 - 1 / (2 : ℝ) ^ (2 * N + 1)) * zetaOdd N := by
  rw [eta, if_neg hN.ne', pow_succ (2 : ℝ)]
  ring

lemma cotMoment_closed (k : ℕ) : cotMoment (k + 1) = closedForm (k + 1) := by
  rw [cotMoment_explicit, closedForm, mul_add (1 / (2 : ℝ) ^ (2 * (k + 1))), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [scale_term (Finset.mem_range.mp hj).le]
    ring
  · rw [eta_add_zeta (by omega)]
    have h : (-(1 / 4) : ℝ) ^ (k + 1) =
        (1 / (2 : ℝ) ^ (2 * (k + 1))) * (-1 : ℝ) ^ (k + 1) := by
      simpa [mon_zero] using (scale_term (N := k + 1) (j := k + 1) le_rfl)
    rw [h]
    ring

end Proof_S_arxiv_2111_07097

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_07097.main := by
  intro N hN
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  simpa only [Proof_S_arxiv_2111_07097.cotMoment_closed] using
    Proof_S_arxiv_2111_07097.tendsto_partial_cot (Nat.succ_pos k)
