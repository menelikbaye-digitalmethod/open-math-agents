import OMAStatements.S_mo_152205
import Mathlib
open Filter Topology OMA.S_mo_152205
set_option maxHeartbeats 2000000 in
private lemma cb (N : ℕ) (p r d : ℝ) (hr : 1 < r) (hd : 0 < d) (hd' : d ≤ 1) (hN : 0 < (N:ℝ)) (h : (p^2+1/4) ≤ d*(N/2:ℝ)*(r-1)) : ∀ k, |coeff N p k| ≤ (if k=0 then 1 else d)*r^k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [coeff]
    | succ k =>
      rw [coeff]
      simp only [Nat.succ_ne_zero, if_false, abs_mul, abs_div, abs_neg,
        abs_of_pos (show 0 < p^2+1/4 by positivity),
        abs_of_pos (show 0 < ((k:ℝ)+1)*(k+(N:ℝ)/2) by positivity)]
      have hs : |∑ i : Fin (k+1), ((k:ℝ)+1-i.val)*coeff N p i.val| ≤
          ((k:ℝ)+1) * ∑ i : Fin (k+1), r^i.val := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have hiNat : i.val ≤ k := Nat.le_of_lt_succ i.isLt
        have hiReal : (i.val : ℝ) ≤ (k : ℝ) := by exact_mod_cast hiNat
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ k+1-i.val by linarith)]
        apply mul_le_mul
        · exact sub_le_self _ (Nat.cast_nonneg _)
        · exact (ih i.val i.isLt).trans (by
            split_ifs with hi0
            · simp
            · simpa using mul_le_mul_of_nonneg_right hd' (pow_nonneg (by linarith : (0:ℝ) ≤ r) i.val))
        · exact abs_nonneg _
        · positivity
      have hg : (∑ i : Fin (k+1), r^i.val)*(r-1) ≤ r^(k+1) := by
        rw [Fin.sum_univ_eq_sum_range, geom_sum_mul]
        linarith
      apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right h
        (show 0 ≤ ((k:ℝ)+1)*∑ i : Fin (k+1), r^i.val by positivity)
      have h2 := mul_le_mul_of_nonneg_left hg
        (show 0 ≤ d*((N:ℝ)/2)*((k:ℝ)+1) by positivity)
      nlinarith only [h1,h2,show 0 ≤ d*r^(k+1)*((k:ℝ)+1)*k by positivity]

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_152205.main := by
  intro x p hx hp
  let z := (x-1)/(x+1)
  have hz : 0 < z := div_pos (by linarith) (by linarith)
  have hz' : z < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨r,hr,hr'⟩ := exists_between (show 1 < 1/z by exact (lt_div_iff₀ hz).mpr (by linarith))
  have hq : r*z < 1 := (lt_div_iff₀ hz).mp hr'
  have hr0 : 0 < r := by linarith
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let d := min 1 (ε*(1-r*z)/2)
  have hd : 0 < d := lt_min (by norm_num) (div_pos (mul_pos he (sub_pos.mpr hq)) (by norm_num))
  have hev := eventually_ge_atTop (Nat.ceil (2*(p^2+1/4)/(d*(r-1)))+1)
  filter_upwards [hev] with N hN
  have hn : 2*(p^2+1/4)/(d*(r-1)) ≤ (N:ℝ) := by
    have hc : Nat.ceil (2*(p^2+1/4)/(d*(r-1))) ≤ N := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have H := cb N p r d hr hd (min_le_left ..) hn0 (by
    have hh := (div_le_iff₀ (mul_pos hd (sub_pos.mpr hr))).mp hn
    linarith only [hh])
  have G := hasSum_geometric_of_lt_one (mul_nonneg hr0.le hz.le) hq
  have D := G.mul_left d
  have B (k : ℕ) : ‖coeff N p (k+1)*z^(k+1)‖ ≤ d*(r*z)^k := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hz _)]
    have hh := mul_le_mul_of_nonneg_right (H (k+1)) (pow_nonneg hz.le (k+1))
    simp only [Nat.succ_ne_zero, if_false] at hh
    apply hh.trans
    rw [mul_assoc, ← mul_pow, pow_succ]
    apply mul_le_mul_of_nonneg_left _ hd.le
    simpa using mul_le_mul_of_nonneg_left hq.le (pow_nonneg (mul_nonneg hr0.le hz.le) k)
  have S := Summable.of_norm_bounded D.summable B
  have S' := (summable_nat_add_iff (f := fun k => coeff N p k*z^k) 1).mp S
  have hl : 0 < leading N x := div_pos (Real.rpow_pos_of_pos hz _) (Real.Gamma_pos_of_pos (by positivity))
  rw [conicalP, mul_div_cancel_left₀ _ hl.ne']
  change dist (∑' k, coeff N p k*z^k) 1 < ε
  rw [← S'.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, show coeff N p 0 = 1 by rw [coeff], pow_zero, mul_one, Real.dist_eq, add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm (S.norm)).trans_lt
  apply (S.norm.tsum_le_tsum B D.summable).trans_lt
  rw [D.tsum_eq]
  have hdε : d ≤ ε*(1-r*z)/2 := min_le_right 1 _
  rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith)]
  linarith only [hdε,mul_pos he (sub_pos.mpr hq)]
