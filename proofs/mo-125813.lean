import OMAStatements.S_mo_125813
import Mathlib

namespace OMA.P_mo_125813

open Filter Topology Finset

/-- minus the binomial coefficients of (1 - v)^β, shifted by one: (1-v)^β = 1 - ∑ d k v^(k+1) -/
noncomputable def d (β : ℝ) (k : ℕ) : ℝ := (-1) ^ k * Ring.choose β (k + 1)

lemma choose_succ (β : ℝ) (k : ℕ) :
    Ring.choose β (k + 1) = Ring.choose β k * (β - k) / (k + 1) := by
  have h := Ring.choose_smul_choose β (Nat.le_succ k)
  simp only [Nat.succ_eq_add_one, Nat.choose_succ_self_right, add_tsub_cancel_left,
    Ring.choose_one_right, nsmul_eq_mul] at h
  rw [← h]
  push_cast
  field_simp

lemma d_succ (β : ℝ) (k : ℕ) : d β (k + 1) = d β k * ((k + 1 - β) / (k + 2)) := by
  unfold d
  rw [choose_succ β (k + 1)]
  push_cast
  have : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma d_nonneg {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (k : ℕ) : 0 ≤ d β k := by
  induction k with
  | zero => simp [d, Ring.choose_one_right]; exact h0.le
  | succ k ih =>
    rw [d_succ]
    apply mul_nonneg ih
    apply div_nonneg
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    · positivity

lemma hasSum_d (β : ℝ) {v : ℝ} (hv : |v| < 1) :
    HasSum (fun k => d β k * v ^ (k + 1)) (1 - (1 - v) ^ β) := by
  have hmem : (-v) ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.emetric_ball]
    simpa using hv
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := β)).hasSum hmem
  simp only [binomialSeries_apply, zero_add, List.ofFn_const, List.prod_replicate,
    smul_eq_mul] at h
  have h2 := (hasSum_nat_add_iff' 1).mpr h
  simp only [range_one, sum_singleton, pow_zero, mul_one, Ring.choose_zero_right] at h2
  have e : (fun k => d β k * v ^ (k + 1))
      = fun n => -(Ring.choose β (n + 1) * (-v) ^ (n + 1)) := by
    funext k
    simp only [d]
    rw [neg_pow v]
    ring
  have e2 : 1 - (1 - v) ^ β = -((1 + -v) ^ β - 1) := by
    rw [← sub_eq_add_neg]
    ring
  rw [e, e2]
  exact h2.neg

lemma sum_d_le {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (K : ℕ) : ∑ k ∈ range K, d β k ≤ 1 := by
  have hcont : Continuous (fun v : ℝ => ∑ k ∈ range K, d β k * v ^ (k + 1)) := by fun_prop
  have ht : Tendsto (fun v : ℝ => ∑ k ∈ range K, d β k * v ^ (k + 1)) (𝓝[<] 1)
      (𝓝 (∑ k ∈ range K, d β k)) := by
    have := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with v hv
  have hv' : |v| < 1 := by rw [abs_of_pos hv.1]; exact hv.2
  have hs := hasSum_d β hv'
  have hle := sum_le_hasSum (range K)
    (fun k _ => mul_nonneg (d_nonneg h0 h1 k) (pow_nonneg hv.1.le _)) hs
  have : 0 ≤ (1 - v) ^ β := Real.rpow_nonneg (by linarith [hv.2]) _
  linarith

lemma summable_d {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : Summable (d β) :=
  summable_of_sum_range_le (d_nonneg h0 h1) (sum_d_le h0 h1)

lemma tsum_d {β : ℝ} (h0 : 0 < β) (h1 : β < 1) : ∑' k, d β k = 1 := by
  apply le_antisymm (Real.tsum_le_of_sum_range_le (d_nonneg h0 h1) (sum_d_le h0 h1))
  have hc : Continuous (fun v : ℝ => 1 - (1 - v) ^ β) := by
    have := Real.continuous_rpow_const h0.le
    fun_prop
  have ht : Tendsto (fun v : ℝ => 1 - (1 - v) ^ β) (𝓝[<] 1) (𝓝 1) := by
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa [Real.zero_rpow h0.ne.symm] using this
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with v hv
  have hv' : |v| < 1 := by rw [abs_of_pos hv.1]; exact hv.2
  have hs := hasSum_d β hv'
  rw [← hs.tsum_eq]
  refine (hs.summable).tsum_le_tsum (fun k => ?_) (summable_d h0 h1)
  have : v ^ (k + 1) ≤ 1 := pow_le_one₀ hv.1.le hv.2.le
  have := mul_le_mul_of_nonneg_left this (d_nonneg h0 h1 k)
  simpa using this

/-- powers of the cosine as nonnegative combinations of cosines of multiples -/
lemma cos_pow (y : ℝ) (k : ℕ) :
    Real.cos y ^ k
      = (1 / 2) ^ k * ∑ m ∈ range (k + 1), (k.choose m : ℝ) * Real.cos ((2 * m - k) * y) := by
  have h : ((Real.cos y : ℝ) : ℂ) ^ k = ∑ m ∈ range (k + 1),
      (((1 / 2 : ℝ) ^ k * (k.choose m : ℝ) : ℝ) : ℂ)
        * Complex.exp ((((2 * m - k) * y : ℝ) : ℂ) * Complex.I) := by
    have h2 : ((Real.cos y : ℝ) : ℂ)
        = (Complex.exp (y * Complex.I) + Complex.exp (-(y * Complex.I))) / 2 := by
      rw [Complex.ofReal_cos, eq_div_iff (by norm_num), mul_comm, Complex.two_cos, neg_mul]
    rw [h2, div_pow, add_pow, Finset.sum_div]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have : (m : ℂ) * (y * Complex.I) + ((k - m : ℕ) : ℂ) * (-(y * Complex.I))
        = (((2 * m - k) * y : ℝ) : ℂ) * Complex.I := by
      push_cast [Nat.cast_sub hm']
      ring
    rw [this]
    push_cast
    simp only [one_div, inv_pow]
    ring
  have h3 := congrArg Complex.re h
  rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_sum] at h3
  rw [h3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

lemma one_sub_cos_pow (x : ℝ) (k : ℕ) :
    1 - Real.cos (2 * x) ^ k
      = ∑ m ∈ range (k + 1), 2 * (1 / 2) ^ k * (k.choose m : ℝ)
          * Real.sin ((Int.natAbs (2 * (m : ℤ) - k) : ℝ) * x) ^ 2 := by
  have h1 : (1 : ℝ) = (1 / 2) ^ k * ∑ m ∈ range (k + 1), (k.choose m : ℝ) := by
    have := Nat.sum_range_choose k
    have h : (∑ m ∈ range (k + 1), (k.choose m : ℝ)) = 2 ^ k := by exact_mod_cast this
    rw [h, ← mul_pow]
    norm_num
  rw [cos_pow]
  nth_rewrite 1 [h1]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have habs : Real.sin ((Int.natAbs (2 * (m : ℤ) - k) : ℝ) * x) ^ 2
      = Real.sin ((2 * m - k) * x) ^ 2 := by
    have hc : ((Int.natAbs (2 * (m : ℤ) - k) : ℕ) : ℝ) = |(2 * (m : ℝ) - k)| := by
      rw [Nat.cast_natAbs]
      push_cast
      rfl
    rw [hc]
    rcases abs_choice (2 * (m : ℝ) - k) with h | h
    · rw [h]
    · rw [h, neg_mul, Real.sin_neg, neg_sq]
  rw [habs, Real.sin_sq_eq_half_sub]
  have : (2 * (m : ℝ) - k) * (2 * x) = 2 * ((2 * m - k) * x) := by ring
  rw [this]
  ring

/-- weights on pairs (k, m) -/
noncomputable def w (β : ℝ) (p : ℕ × ℕ) : ℝ :=
  d β p.1 * (2 * (1 / 2) ^ (p.1 + 1) * ((p.1 + 1).choose p.2 : ℝ))

/-- the frequency attached to the pair (k, m) -/
def nu (p : ℕ × ℕ) : ℕ := Int.natAbs (2 * (p.2 : ℤ) - ((p.1 + 1 : ℕ) : ℤ))

lemma w_nonneg {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (p : ℕ × ℕ) : 0 ≤ w β p :=
  mul_nonneg (d_nonneg h0 h1 _) (by positivity)

/-- the terms of the double series at x -/
noncomputable def g (β x : ℝ) (p : ℕ × ℕ) : ℝ := w β p * Real.sin ((nu p : ℝ) * x) ^ 2

lemma hasSum_inner (β x : ℝ) (k : ℕ) :
    HasSum (fun m => g β x (k, m)) (d β k * (1 - Real.cos (2 * x) ^ (k + 1))) := by
  rw [one_sub_cos_pow, Finset.mul_sum]
  have : HasSum (fun m => g β x (k, m)) (∑ m ∈ range (k + 1 + 1), g β x (k, m)) :=
    hasSum_sum_of_ne_finset_zero (fun m hm => by
      have : k + 1 < m := by
        simp at hm
        omega
      simp [g, w, Nat.choose_eq_zero_of_lt this])
  convert this using 1
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [g, w, nu]
  push_cast
  ring

lemma summable_g {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (x : ℝ) : Summable (g β x) := by
  have hnn : 0 ≤ g β x := fun p => mul_nonneg (w_nonneg h0 h1 p) (sq_nonneg _)
  rw [summable_prod_of_nonneg hnn]
  refine ⟨fun k => (hasSum_inner β x k).summable, ?_⟩
  have : (fun k => ∑' m, g β x (k, m)) = fun k => d β k * (1 - Real.cos (2 * x) ^ (k + 1)) :=
    funext fun k => (hasSum_inner β x k).tsum_eq
  rw [this]
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) ((summable_d h0 h1).mul_right 2)
  · have : Real.cos (2 * x) ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (n := k + 1) (abs_nonneg _) (Real.abs_cos_le_one _) |>.trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    exact mul_nonneg (d_nonneg h0 h1 k) (by linarith)
  · have : -1 ≤ Real.cos (2 * x) ^ (k + 1) := by
      have h := pow_le_one₀ (n := k + 1) (abs_nonneg _) (Real.abs_cos_le_one (2 * x))
      rw [← abs_pow] at h
      exact (abs_le.mp h).1
    exact mul_le_mul_of_nonneg_left (by linarith) (d_nonneg h0 h1 k)

lemma tsum_g {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {x : ℝ} (hx : |Real.cos (2 * x)| < 1) :
    ∑' p, g β x p = (1 - Real.cos (2 * x)) ^ β := by
  rw [(summable_g h0 h1 x).tsum_prod]
  have : (fun k => ∑' m, g β x (k, m)) = fun k => d β k - d β k * Real.cos (2 * x) ^ (k + 1) :=
    funext fun k => by rw [(hasSum_inner β x k).tsum_eq]; ring
  rw [this, (summable_d h0 h1).tsum_sub (hasSum_d β hx).summable, tsum_d h0 h1,
    (hasSum_d β hx).tsum_eq]
  ring

/-- the coefficients: total weight of the pairs with frequency n -/
noncomputable def theta (β : ℝ) (n : ℕ) : ℝ := ∑' b : nu ⁻¹' {n}, w β b

lemma hasSum_theta {β : ℝ} (h0 : 0 < β) (h1 : β < 1) (x : ℝ) :
    HasSum (fun n : ℕ => theta β n * Real.sin ((n : ℝ) * x) ^ 2) (∑' p, g β x p) := by
  have h := (summable_g h0 h1 x).hasSum.tsum_fiberwise nu
  have e : (fun n : ℕ => theta β n * Real.sin ((n : ℝ) * x) ^ 2)
      = fun c => ∑' b : nu ⁻¹' {c}, g β x b := by
    funext n
    simp only [theta]
    rw [← tsum_mul_right]
    refine tsum_congr fun b => ?_
    have hb : nu b.1 = n := b.2
    simp [g, hb]
  rw [e]
  exact h

end OMA.P_mo_125813

open Filter Topology OMA.P_mo_125813 in
theorem OMA.solution : type_of% @OMA.S_mo_125813.main := by
  intro α hα1 hα2
  have h0 : 0 < α / 2 := by linarith
  have h1 : α / 2 < 1 := by linarith
  refine ⟨theta (α / 2), fun n => tsum_nonneg fun b => w_nonneg h0 h1 _,
    fun x => (hasSum_theta h0 h1 x).summable, (2 : ℝ) ^ (α / 2), by positivity, ?_⟩
  have hc : Continuous (fun x : ℝ => (2 * Real.sinc x ^ 2) ^ (α / 2)) := by
    have := Real.continuous_rpow_const h0.le
    have := Real.continuous_sinc
    fun_prop
  have ht : Tendsto (fun x : ℝ => (2 * Real.sinc x ^ 2) ^ (α / 2)) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ (α / 2))) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hxpos : 0 < x := hx.1
  have hsin0 : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith [hx.2, Real.pi_gt_three])
  have hsin1 : Real.sin x < 1 := (Real.sin_lt hxpos).trans hx.2
  have hcos : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  have hsq : Real.sin x ^ 2 < 1 := by nlinarith
  have hsq0 : 0 < Real.sin x ^ 2 := by positivity
  have habs : |Real.cos (2 * x)| < 1 := by
    rw [abs_lt, hcos]; constructor <;> linarith
  rw [(hasSum_theta h0 h1 x).tsum_eq, tsum_g h0 h1 habs, hcos, Real.sinc_of_ne_zero hxpos.ne.symm]
  have hxa : x ^ α = (x ^ 2) ^ (α / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    congr 1
    push_cast
    ring
  have e : 1 - (1 - 2 * Real.sin x ^ 2) = 2 * Real.sin x ^ 2 := by ring
  rw [e, hxa, ← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp
