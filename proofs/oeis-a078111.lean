import OMAStatements.S_oeis_a078111

open Filter Topology

set_option maxHeartbeats 1000000 in
private lemma core {t : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) :
    |(1 + t) ^ 2 * Real.exp (2 / t * Real.log (1 + t) - 2) - 1 - t - t ^ 2 / 6| ≤ 24 * t ^ 3 := by
  have hlog := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg, abs_of_pos ht]; linarith) 3
  rw [abs_neg, abs_of_pos ht] at hlog
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add] at hlog
  norm_num at hlog
  have hlog2 := abs_le.mp (hlog.trans (by rw [div_le_iff₀ (by linarith)]; nlinarith [pow_nonneg ht.le 4] : t ^ 4 / (1 - t) ≤ 2 * t ^ 4))
  set L := Real.log (1 + t); set u := 2 / t * L - 2 with hu; set u0 := -t + 2 * t ^ 2 / 3 with hu0; set δ := u - u0 with hδ
  have ht3 : 0 < t ^ 3 := by positivity
  have ht2b : t ^ 2 ≤ 1 / 4 := by have := pow_le_pow_left₀ ht.le ht2 2; linarith
  have ht3b : t ^ 3 ≤ 1 / 8 := by have := pow_le_pow_left₀ ht.le ht2 3; linarith
  have hδabs : |δ| ≤ 4 * t ^ 3 := by
    have hδeq : δ = 2 / t * (L - t + t ^ 2 / 2 - t ^ 3 / 3) := by rw [hδ, hu, hu0]; field_simp; ring
    rw [hδeq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / t)]
    have hx : |L - t + t ^ 2 / 2 - t ^ 3 / 3| ≤ 2 * t ^ 4 := abs_le.mpr ⟨by linarith [hlog2.1], by linarith [hlog2.2]⟩
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by field_simp; ring)
  have hδ2 := abs_le.mp hδabs
  have hu0b : -t ≤ u0 ∧ u0 ≤ 0 := ⟨by nlinarith, by nlinarith⟩
  have huabs : |u| ≤ 2 * t := by rw [abs_le, show u = u0 + δ by linarith]; constructor <;> nlinarith [hδ2.1, hδ2.2]
  have hexp := Real.exp_bound (show |u| ≤ 1 by linarith) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hexp; norm_num [Nat.factorial] at hexp
  set R := Real.exp u - (1 + u + u ^ 2 / 2) with hR
  have hRabs : |R| ≤ 2 * t ^ 3 := by
    have h1 : |R| ≤ |u| ^ 3 * (4 / 18) := by rw [hR]; convert hexp using 2 <;> ring
    have h2 := pow_le_pow_left₀ (abs_nonneg _) huabs 3; nlinarith
  set W := δ * (1 + u0 + δ / 2) + R with hW
  have hWabs : |W| ≤ 7 * t ^ 3 := by
    have ha : |1 + u0 + δ / 2| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [hδ2.1, hu0b.1], by linarith [hδ2.2, hu0b.2]⟩
    have hm : |δ * (1 + u0 + δ / 2)| ≤ 4 * t ^ 3 * (5 / 4) := by rw [abs_mul]; exact mul_le_mul hδabs ha (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by linarith)
  have hprod : |(1 + t) ^ 2 * W| ≤ 9 / 4 * (7 * t ^ 3) := by
    rw [abs_mul]; exact mul_le_mul (by rw [abs_of_nonneg (by positivity)]; nlinarith) hWabs (abs_nonneg _) (by norm_num)
  have hpoly : |2 / 3 * t ^ 3 + 1 / 18 * t ^ 4 - 2 / 9 * t ^ 5 + 2 / 9 * t ^ 6| ≤ t ^ 3 := by
    rw [show 2 / 3 * t ^ 3 + 1 / 18 * t ^ 4 - 2 / 9 * t ^ 5 + 2 / 9 * t ^ 6 = t ^ 3 * (2 / 3 + 1 / 18 * t - 2 / 9 * t ^ 2 + 2 / 9 * t ^ 3) by ring,
        abs_mul, abs_of_pos ht3]
    have : |2 / 3 + 1 / 18 * t - 2 / 9 * t ^ 2 + 2 / 9 * t ^ 3| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    nlinarith
  have hfinal : (1 + t) ^ 2 * Real.exp u - 1 - t - t ^ 2 / 6 =
      (2 / 3 * t ^ 3 + 1 / 18 * t ^ 4 - 2 / 9 * t ^ 5 + 2 / 9 * t ^ 6) + (1 + t) ^ 2 * W := by
    rw [show Real.exp u = 1 + (u0 + δ) + (u0 + δ) ^ 2 / 2 + R by linarith, hW, hu0]; ring
  rw [hfinal]; exact (abs_add_le _ _).trans (by linarith)

theorem OMA.solution : type_of% @OMA.S_oeis_a078111.main := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 192)
  filter_upwards [eventually_ge_atTop 4] with n hn
  rw [Real.norm_eq_abs]
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set t : ℝ := 2 / n with ht
  have hc := core (by positivity : 0 < t) (by rw [ht, div_le_iff₀ hn0]; linarith)
  have hq : OMA.S_oeis_a078111.quotient n / Real.exp 2 = (n : ℝ) ^ 2 * ((1 + t) ^ 2 * Real.exp (2 / t * Real.log (1 + t) - 2)) := by
    unfold OMA.S_oeis_a078111.quotient
    rw [Real.exp_sub, show (2 : ℝ) / t = n by rw [ht]; field_simp, Real.exp_nat_mul,
        Real.exp_log (by positivity : (0 : ℝ) < 1 + t), show (1 : ℝ) + t = ((n : ℝ) + 2) / n by rw [ht]; field_simp,
        pow_add, div_pow, div_pow]
    field_simp
  rw [hq, show (n : ℝ) ^ 2 * ((1 + t) ^ 2 * Real.exp (2 / t * Real.log (1 + t) - 2)) - ((n : ℝ) ^ 2 + 2 * n + 2 / 3) =
      (n : ℝ) ^ 2 * ((1 + t) ^ 2 * Real.exp (2 / t * Real.log (1 + t) - 2) - 1 - t - t ^ 2 / 6) by
        have e1 : (n : ℝ) ^ 2 * t = 2 * n := by rw [ht]; field_simp
        have e2 : (n : ℝ) ^ 2 * t ^ 2 = 4 := by rw [ht]; field_simp; norm_num
        linear_combination e1 + e2 / 6,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by rw [ht]; field_simp; ring)
