import OMAStatements.S_oeis_a010767
import Mathlib

/-!
# Proof of OEIS A010767 (Plouffe's Series for 2^(1/4) via Theta Quotients)

We prove that
  `HasSum (fun k : N => A007096 k / Real.exp (k * Real.pi)) ((2 : R) ^ ((1 : R) / 4))`,
where `A007096` is the coefficient sequence of the formal power series `theta_3 / theta_4`.

Proof structure:
1. Let `q = exp(-pi)`. Since `pi > 3` and `exp(pi) >= 1 + pi > 4`, we have `0 < q < 1/4`.
   The coefficients `b(n)` of `P4^(-1)` satisfy `sum_{n=0}^N |b(n)| * q^n <= 3` for all `N`
   because `sum_{m=1}^N t3(m) * q^m <= 2 * q / (1 - q) <= 2/3 < 1`.
   Hence `t3(n) * q^n`, `((-1)^n * t3(n)) * q^n`, `b(n) * q^n`, and the Cauchy product
   `A007096(k) * q^k` are all absolutely summable, with
     `sum_{k >= 0} A007096(k) * q^k = theta_3(q) / theta_4(q)`.
2. Let `T3(c) = sum_{n in Z} exp(-pi * c * n^2)`,
   `T4(c) = sum_{n in Z} signInt(n) * exp(-pi * c * n^2)`, and
   `T2(c) = sum_{n in Z} exp(-pi * c * (n + 1/2)^2)`.
   - Reindexing `N -> Z` shows `theta_3(q) = T3(1)` and `theta_4(q) = T4(1)`.
   - Parity splitting on `Z` gives `T3(1/2) = T3(2) + T2(2)`.
   - Poisson summation (`Real.tsum_exp_neg_mul_int_sq` at `a = 2`) gives
     `T3(2) = (1 / sqrt 2) * T3(1/2)`, hence `T2(2) = (sqrt 2 - 1) * T3(2)`.
   - Parity splitting on `Z x Z` via `(u + v, u - v)` and `(u + v + 1, u - v)` gives
     `T3(1)^2 = T3(2)^2 + T2(2)^2` and `T4(1)^2 = T3(2)^2 - T2(2)^2`.
   - Substituting `T2(2) = (sqrt 2 - 1) * T3(2)` yields `T3(1)^2 = sqrt 2 * T4(1)^2`,
     so `(T3(1) / T4(1))^4 = 2`, and positivity gives `T3(1) / T4(1) = 2^(1/4)`.
-/

namespace A010767Proof

open Filter Topology Real Finset BigOperators OMA.S_oeis_a010767

/-! ### Section 1: Power series inversion, absolute summability, and Cauchy product -/

noncomputable def q : ℝ := Real.exp (-Real.pi)

lemma q_pos : 0 < q := Real.exp_pos _

lemma q_lt_quarter : q < 1 / 4 := by
  unfold q
  rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (Real.exp_pos _) (by norm_num)]
  have h1 : Real.pi + 1 ≤ Real.exp Real.pi := Real.add_one_le_exp Real.pi
  have h2 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  linarith

lemma q_lt_one : q < 1 := lt_trans q_lt_quarter (by norm_num)

lemma inv_exp_mul_pi (k : ℕ) : (1 : ℝ) / Real.exp ((k : ℝ) * Real.pi) = q ^ k := by
  unfold q
  rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
  congr 1; ring

lemma t3_nonneg (n : ℕ) : 0 ≤ t3 n := by
  unfold t3
  split_ifs <;> norm_num

lemma t3_le_two (n : ℕ) : t3 n ≤ 2 := by
  unfold t3
  split_ifs <;> norm_num

lemma t3_zero : t3 0 = 1 := by simp [t3]

noncomputable def P3 : PowerSeries ℝ := PowerSeries.mk t3

noncomputable def P4 : PowerSeries ℝ := PowerSeries.mk (fun n => (-1 : ℝ) ^ n * t3 n)

noncomputable def b (n : ℕ) : ℝ := PowerSeries.coeff n (P4⁻¹)

lemma P4_const_coeff : PowerSeries.constantCoeff P4 = 1 := by
  simp [P4, t3]

lemma P4_mul_inv : P4 * P4⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel P4 (by rw [P4_const_coeff]; exact one_ne_zero)

lemma b_zero : b 0 = 1 := by
  have h := congr_arg (PowerSeries.coeff 0) P4_mul_inv
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one, P4_const_coeff, one_mul] at h
  simpa [b, PowerSeries.coeff_zero_eq_constantCoeff] using h

lemma sum_antidiagonal_P4_b (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((-1 : ℝ) ^ p.1 * t3 p.1) * b p.2 =
      if n = 0 then 1 else 0 := by
  have h := congr_arg (PowerSeries.coeff n) P4_mul_inv
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  have hcongr : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 P4 * PowerSeries.coeff p.2 (P4⁻¹) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((-1 : ℝ) ^ p.1 * t3 p.1) * b p.2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [P4, b]
  rw [← hcongr]
  exact h

lemma A007096_eq_antidiagonal (n : ℕ) :
    A007096 n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, t3 p.1 * b p.2 := by
  unfold A007096
  change PowerSeries.coeff n (P3 * P4⁻¹) = _
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [P3, b]

lemma abs_b_le_sum {n : ℕ} (hn : 1 ≤ n) :
    |b n| ≤ ∑ k ∈ Finset.range n, t3 (n - k) * |b k| := by
  have h0 := sum_antidiagonal_P4_b n
  rw [if_neg (by omega : n ≠ 0), Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h0
  have hrev : ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (n - k) * t3 (n - k)) * b k = 0 := by
    have := Finset.sum_range_reflect (fun k => ((-1 : ℝ) ^ k * t3 k) * b (n - k)) (n + 1)
    have hcongr : ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (n - k) * t3 (n - k)) * b k =
        ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (n + 1 - 1 - k) * t3 (n + 1 - 1 - k)) *
          b (n - (n + 1 - 1 - k)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have h1 : n + 1 - 1 - k = n - k := by omega
      have h2 : n - (n - k) = k := by omega
      rw [h1, h2]
    rw [hcongr, this]
    exact h0
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, t3_zero, one_mul, one_mul] at hrev
  have hbn : b n = -(∑ k ∈ Finset.range n, ((-1 : ℝ) ^ (n - k) * t3 (n - k)) * b k) := by
    linarith
  rw [hbn, abs_neg]
  calc |∑ k ∈ Finset.range n, ((-1 : ℝ) ^ (n - k) * t3 (n - k)) * b k|
      ≤ ∑ k ∈ Finset.range n, |((-1 : ℝ) ^ (n - k) * t3 (n - k)) * b k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range n, t3 (n - k) * |b k| := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (t3_nonneg _)]

lemma sum_tail_t3_q_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, t3 m * q ^ m ≤ 2 / 3 := by
  have h1 : ∑ m ∈ Finset.Icc 1 N, t3 m * q ^ m ≤ ∑ m ∈ Finset.Icc 1 N, 2 * q ^ m := by
    refine Finset.sum_le_sum fun m _ => ?_
    exact mul_le_mul_of_nonneg_right (t3_le_two m) (pow_nonneg q_pos.le m)
  have h2 : ∑ m ∈ Finset.Icc 1 N, (2 : ℝ) * q ^ m = 2 * q * ∑ j ∈ Finset.range N, q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro a ha b hb h; simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range, Set.mem_image, Finset.mem_Icc] at hj ⊢
      exact ⟨j + 1, by omega, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hm' : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm']
      rw [pow_succ']
      ring
  have hgeom : ∑ j ∈ Finset.range N, q ^ j ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq q_lt_one.ne]
    have hden : 0 < 1 - q := by linarith [q_lt_one]
    have hnum : 1 - q ^ N ≤ 1 := by linarith [pow_nonneg q_pos.le N]
    rw [show (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) by
      have : q - 1 ≠ 0 := by linarith [q_lt_one]
      have : 1 - q ≠ 0 := by linarith [q_lt_one]
      field_simp; ring]
    rw [inv_eq_one_div, div_le_div_iff₀ hden hden]
    nlinarith
  have h3 : 2 * q * (1 - q)⁻¹ ≤ 2 / 3 := by
    have hden : 0 < 1 - q := by linarith [q_lt_one]
    rw [← div_eq_mul_inv, div_le_iff₀ hden]
    linarith [q_lt_quarter]
  have h4 : 2 * q * ∑ j ∈ Finset.range N, q ^ j ≤ 2 * q * (1 - q)⁻¹ :=
    mul_le_mul_of_nonneg_left hgeom (by linarith [q_pos])
  linarith

lemma sum_abs_b_q_le (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), |b n| * q ^ n ≤ 3 := by
  set S : ℝ := ∑ n ∈ Finset.range (N + 1), |b n| * q ^ n
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (pow_nonneg q_pos.le n)
  have hsplit : S = |b 0| * q ^ 0 + ∑ n ∈ Finset.Icc 1 N, |b n| * q ^ n := by
    dsimp only [S]
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
  have h0 : |b 0| * q ^ 0 = 1 := by rw [b_zero, abs_one, pow_zero, mul_one]
  have hstep1 : ∑ n ∈ Finset.Icc 1 N, |b n| * q ^ n ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range (N + 1),
        if k < n then (t3 (n - k) * q ^ (n - k)) * (|b k| * q ^ k) else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hfilter : (Finset.range (N + 1)).filter (· < n) = Finset.range n := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [← Finset.sum_filter, hfilter]
    calc |b n| * q ^ n
        ≤ (∑ k ∈ Finset.range n, t3 (n - k) * |b k|) * q ^ n :=
          mul_le_mul_of_nonneg_right (abs_b_le_sum hn.1) (pow_nonneg q_pos.le n)
      _ = ∑ k ∈ Finset.range n, t3 (n - k) * |b k| * q ^ n := Finset.sum_mul _ _ _
      _ = ∑ k ∈ Finset.range n, (t3 (n - k) * q ^ (n - k)) * (|b k| * q ^ k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hpow : q ^ n = q ^ (n - k) * q ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hk.le]
          rw [hpow]; ring
  have hstep2 : (∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.range (N + 1),
        if k < n then (t3 (n - k) * q ^ (n - k)) * (|b k| * q ^ k) else 0) ≤
      (∑ m ∈ Finset.Icc 1 N, t3 m * q ^ m) * S := by
    rw [Finset.sum_comm]
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hfactor : (∑ n ∈ Finset.Icc 1 N,
          if k < n then (t3 (n - k) * q ^ (n - k)) * (|b k| * q ^ k) else 0) =
        (∑ n ∈ (Finset.Icc 1 N).filter (k < ·), t3 (n - k) * q ^ (n - k)) * (|b k| * q ^ k) := by
      rw [← Finset.sum_filter, ← Finset.sum_mul]
    rw [hfactor]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (pow_nonneg q_pos.le k))
    have hsub : (∑ n ∈ (Finset.Icc 1 N).filter (k < ·), t3 (n - k) * q ^ (n - k)) =
        ∑ m ∈ Finset.Icc 1 (N - k), t3 m * q ^ m := by
      refine Finset.sum_nbij (· - k) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢; omega
      · intro a ha b hb h
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        dsimp only at h
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_filter] at hm ⊢
        exact ⟨m + k, by omega, by omega⟩
      · intro _ _; rfl
    rw [hsub]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m _ _ =>
      mul_nonneg (t3_nonneg m) (pow_nonneg q_pos.le m))
    rw [Finset.mem_Icc] at hm ⊢; omega
  have htail : ∑ n ∈ Finset.Icc 1 N, |b n| * q ^ n ≤ (2 / 3) * S := by
    calc _ ≤ (∑ m ∈ Finset.Icc 1 N, t3 m * q ^ m) * S := le_trans hstep1 hstep2
      _ ≤ (2 / 3) * S := mul_le_mul_of_nonneg_right (sum_tail_t3_q_le N) hS_nn
  linarith

lemma summable_abs_b_q : Summable (fun n : ℕ => |b n| * q ^ n) := by
  refine summable_of_sum_range_le (c := 3)
    (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg q_pos.le n)) fun N => ?_
  calc ∑ n ∈ Finset.range N, |b n| * q ^ n
      ≤ ∑ n ∈ Finset.range (N + 1), |b n| * q ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          (fun n _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg q_pos.le n))
    _ ≤ 3 := sum_abs_b_q_le N

lemma summable_b_q : Summable (fun n : ℕ => b n * q ^ n) := by
  refine Summable.of_norm ?_
  have heq : (fun n : ℕ => ‖b n * q ^ n‖) = (fun n : ℕ => |b n| * q ^ n) := by
    ext n; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg q_pos.le n)]
  rw [heq]
  exact summable_abs_b_q

lemma summable_t3_q : Summable (fun n : ℕ => t3 n * q ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (t3_nonneg n) (pow_nonneg q_pos.le n))
    (fun n => mul_le_mul_of_nonneg_right (t3_le_two n) (pow_nonneg q_pos.le n)) ?_
  exact (summable_geometric_of_lt_one q_pos.le q_lt_one).mul_left 2

lemma summable_t4_q : Summable (fun n : ℕ => ((-1 : ℝ) ^ n * t3 n) * q ^ n) := by
  refine Summable.of_norm ?_
  have heq : (fun n : ℕ => ‖((-1 : ℝ) ^ n * t3 n) * q ^ n‖) = (fun n : ℕ => t3 n * q ^ n) := by
    ext n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (t3_nonneg n), abs_of_nonneg (pow_nonneg q_pos.le n)]
  rw [heq]
  exact summable_t3_q

lemma summable_prod_t4_b :
    Summable (fun p : ℕ × ℕ => (((-1 : ℝ) ^ p.1 * t3 p.1) * q ^ p.1) * (b p.2 * q ^ p.2)) := by
  refine Summable.of_norm ?_
  have hmul := summable_t3_q.mul_of_nonneg summable_abs_b_q
    (fun n => mul_nonneg (t3_nonneg n) (pow_nonneg q_pos.le n))
    (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg q_pos.le n))
  refine hmul.congr fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (t3_nonneg p.1), abs_of_nonneg (pow_nonneg q_pos.le p.1),
    abs_of_nonneg (pow_nonneg q_pos.le p.2)]

lemma summable_prod_t3_b :
    Summable (fun p : ℕ × ℕ => (t3 p.1 * q ^ p.1) * (b p.2 * q ^ p.2)) := by
  refine Summable.of_norm ?_
  have hmul := summable_t3_q.mul_of_nonneg summable_abs_b_q
    (fun n => mul_nonneg (t3_nonneg n) (pow_nonneg q_pos.le n))
    (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg q_pos.le n))
  refine hmul.congr fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (t3_nonneg p.1), abs_of_nonneg (pow_nonneg q_pos.le p.1),
    abs_of_nonneg (pow_nonneg q_pos.le p.2)]

lemma tsum_t4_mul_tsum_b :
    (∑' n : ℕ, ((-1 : ℝ) ^ n * t3 n) * q ^ n) * (∑' n : ℕ, b n * q ^ n) = 1 := by
  rw [summable_t4_q.tsum_mul_tsum_eq_tsum_sum_antidiagonal summable_b_q summable_prod_t4_b]
  have hcongr : ∀ n : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (((-1 : ℝ) ^ p.1 * t3 p.1) * q ^ p.1) * (b p.2 * q ^ p.2)) =
      if n = 0 then (1 : ℝ) else 0 := by
    intro n
    have h1 := sum_antidiagonal_P4_b n
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1 ⊢
    have hfactor : (∑ k ∈ Finset.range (n + 1),
          (((-1 : ℝ) ^ k * t3 k) * q ^ k) * (b (n - k) * q ^ (n - k))) =
        (∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k * t3 k) * b (n - k)) * q ^ n := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hpow : q ^ k * q ^ (n - k) = q ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ hk)]
      calc (((-1 : ℝ) ^ k * t3 k) * q ^ k) * (b (n - k) * q ^ (n - k))
          = ((-1 : ℝ) ^ k * t3 k) * b (n - k) * (q ^ k * q ^ (n - k)) := by ring
        _ = ((-1 : ℝ) ^ k * t3 k) * b (n - k) * q ^ n := by rw [hpow]
    rw [hfactor, h1]
    split_ifs with h0
    · subst h0; simp
    · ring
  simp_rw [hcongr]
  exact tsum_ite_eq (0 : ℕ) (fun _ : ℕ => (1 : ℝ))

lemma hasSum_A007096_eq_div :
    HasSum (fun k : ℕ => A007096 k / Real.exp ((k : ℝ) * Real.pi))
      ((∑' n : ℕ, t3 n * q ^ n) / (∑' n : ℕ, ((-1 : ℝ) ^ n * t3 n) * q ^ n)) := by
  have hconv : ∀ k : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (t3 p.1 * q ^ p.1) * (b p.2 * q ^ p.2)) =
      A007096 k * q ^ k := by
    intro k
    rw [A007096_eq_antidiagonal, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hpow : q ^ j * q ^ (k - j) = q ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ hj)]
    calc (t3 j * q ^ j) * (b (k - j) * q ^ (k - j))
        = t3 j * b (k - j) * (q ^ j * q ^ (k - j)) := by ring
      _ = t3 j * b (k - j) * q ^ k := by rw [hpow]
  have hsum : Summable (fun k : ℕ => A007096 k * q ^ k) := by
    have h1 : Summable (fun k : ℕ =>
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (t3 p.1 * q ^ p.1) * (b p.2 * q ^ p.2)) :=
      summable_sum_mul_antidiagonal_of_summable_mul
        (f := fun n => t3 n * q ^ n) (g := fun n => b n * q ^ n) summable_prod_t3_b
    exact h1.congr hconv
  have hval : (∑' k : ℕ, A007096 k * q ^ k) =
      (∑' n : ℕ, t3 n * q ^ n) * (∑' n : ℕ, b n * q ^ n) := by
    rw [summable_t3_q.tsum_mul_tsum_eq_tsum_sum_antidiagonal summable_b_q summable_prod_t3_b]
    exact tsum_congr fun k => (hconv k).symm
  have hb_eq : (∑' n : ℕ, b n * q ^ n) = (∑' n : ℕ, ((-1 : ℝ) ^ n * t3 n) * q ^ n)⁻¹ :=
    eq_inv_of_mul_eq_one_right tsum_t4_mul_tsum_b
  have heq_fn : (fun k : ℕ => A007096 k / Real.exp ((k : ℝ) * Real.pi)) =
      (fun k : ℕ => A007096 k * q ^ k) := by
    ext k
    rw [div_eq_mul_one_div, inv_exp_mul_pi]
  rw [heq_fn, div_eq_mul_inv, ← hb_eq, ← hval]
  exact hsum.hasSum

/-! ### Section 2: Theta identities via Poisson summation and 2D parity splitting -/

def signInt (n : ℤ) : ℝ := if n % 2 = 0 then 1 else -1

lemma signInt_natCast (m : ℕ) : signInt (m : ℤ) = (-1 : ℝ) ^ m := by
  unfold signInt
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hmod : ((k + k : ℕ) : ℤ) % 2 = 0 := by push_cast; omega
    rw [if_pos hmod, Even.neg_one_pow ⟨k, rfl⟩]
  · have hmod : ((2 * k + 1 : ℕ) : ℤ) % 2 ≠ 0 := by push_cast; omega
    rw [if_neg hmod, Odd.neg_one_pow ⟨k, rfl⟩]

lemma signInt_neg (n : ℤ) : signInt (-n) = signInt n := by
  unfold signInt
  split_ifs <;> first | rfl | omega

lemma signInt_mul_even (u v : ℤ) : signInt (u + v) * signInt (u - v) = 1 := by
  unfold signInt
  split_ifs <;> (try omega) <;> norm_num

lemma signInt_mul_odd (u v : ℤ) : signInt (u + v + 1) * signInt (u - v) = -1 := by
  unfold signInt
  split_ifs <;> (try omega) <;> norm_num

lemma abs_signInt (n : ℤ) : |signInt n| = 1 := by
  unfold signInt
  split_ifs <;> norm_num

lemma neg_one_pow_mul_self (m : ℕ) : (-1 : ℝ) ^ (m * m) = (-1 : ℝ) ^ m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : Even ((k + k) * (k + k)) := ⟨2 * k * k, by ring⟩
    rw [h1.neg_one_pow, Even.neg_one_pow ⟨k, rfl⟩]
  · have h1 : Odd ((2 * k + 1) * (2 * k + 1)) := ⟨2 * k * k + 2 * k, by ring⟩
    rw [h1.neg_one_pow, Odd.neg_one_pow ⟨k, rfl⟩]

noncomputable def T3 (c : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * c * (n : ℝ) ^ 2)

noncomputable def T4 (c : ℝ) : ℝ := ∑' n : ℤ, signInt n * Real.exp (-Real.pi * c * (n : ℝ) ^ 2)

noncomputable def T2 (c : ℝ) : ℝ := ∑' n : ℤ, Real.exp (-Real.pi * c * ((n : ℝ) + 1 / 2) ^ 2)

lemma summable_exp_neg_pi_nat {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-Real.pi * c * (n : ℝ) ^ 2)) := by
  have hpc : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (summable_geometric_of_lt_one (r := Real.exp (-Real.pi * c)) (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith)))
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n ≤ n * n := Nat.le_mul_self n
    have : (n : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have : (n : ℝ) * (Real.pi * c) ≤ (Real.pi * c) * (n : ℝ) ^ 2 := by nlinarith
  linarith

lemma summable_T3_term {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * c * (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa using summable_exp_neg_pi_nat hc
  · have heq : (fun n : ℕ => Real.exp (-Real.pi * c * ((-(n : ℤ) : ℤ) : ℝ) ^ 2)) =
        (fun n : ℕ => Real.exp (-Real.pi * c * (n : ℝ) ^ 2)) := by
      ext n; push_cast; ring_nf
    rw [heq]
    exact summable_exp_neg_pi_nat hc

lemma summable_T4_term {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => signInt n * Real.exp (-Real.pi * c * (n : ℝ) ^ 2)) := by
  refine Summable.of_norm ?_
  refine (summable_T3_term hc).congr fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_signInt, one_mul, abs_of_pos (Real.exp_pos _)]

lemma summable_T2_term {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * c * ((n : ℝ) + 1 / 2) ^ 2)) := by
  have hpc : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (r := Real.exp (-Real.pi * c)) (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith)))
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have hle : (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]
    push_cast
    have : (n : ℝ) * (Real.pi * c) ≤ (Real.pi * c) * ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith
    linarith
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      ((summable_geometric_of_lt_one (r := Real.exp (-Real.pi * c)) (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith))).mul_left (Real.exp (Real.pi * c)))
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hle : (n : ℝ) - 1 ≤ (-(n : ℝ) + 1 / 2) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
    push_cast
    have : ((n : ℝ) - 1) * (Real.pi * c) ≤ (Real.pi * c) * (-(n : ℝ) + 1 / 2) ^ 2 := by nlinarith
    linarith

def intSplitEquiv : ℕ ⊕ ℕ ≃ ℤ where
  toFun
    | Sum.inl m => (m : ℤ)
    | Sum.inr m => -((m + 1 : ℕ) : ℤ)
  invFun n := if 0 ≤ n then Sum.inl n.toNat else Sum.inr ((-n - 1).toNat)
  left_inv := by
    rintro (m | m)
    · simp
    · have hlt : ¬ (0 : ℤ) ≤ -((m + 1 : ℕ) : ℤ) := by omega
      simp only [hlt, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv := by
    intro n
    dsimp only
    split_ifs with h <;> dsimp only <;> omega

lemma intSplitEquiv_inl (m : ℕ) : intSplitEquiv (Sum.inl m) = (m : ℤ) := rfl
lemma intSplitEquiv_inr (m : ℕ) : intSplitEquiv (Sum.inr m) = -((m + 1 : ℕ) : ℤ) := rfl

lemma tsum_sum_eq_add {α β : Type*} (f : α ⊕ β → ℝ)
    (hf1 : Summable (f ∘ Sum.inl)) (hf2 : Summable (f ∘ Sum.inr)) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) :=
  hf1.tsum_sum hf2

lemma tsum_t3_eq_T3_one : (∑' n : ℕ, t3 n * q ^ n) = T3 1 := by
  have hq_sq : ∀ m : ℕ, Real.exp (-Real.pi * 1 * (m : ℝ) ^ 2) = q ^ (m * m) := by
    intro m
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hT3 : T3 1 = 1 + 2 * ∑' m : ℕ, q ^ ((m + 1) * (m + 1)) := by
    unfold T3
    let f : ℕ ⊕ ℕ → ℝ := fun x => Real.exp (-Real.pi * 1 * (intSplitEquiv x : ℝ) ^ 2)
    have hrew : (∑' n : ℤ, Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2)) = ∑' x : ℕ ⊕ ℕ, f x :=
      (intSplitEquiv.tsum_eq (fun n : ℤ => Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2))).symm
    have hs1 : Summable (f ∘ Sum.inl) := by
      refine (summable_exp_neg_pi_nat one_pos).congr fun m => ?_
      change Real.exp (-Real.pi * 1 * (m : ℝ) ^ 2) = Real.exp (-Real.pi * 1 * (intSplitEquiv (Sum.inl m) : ℝ) ^ 2)
      rw [intSplitEquiv_inl, Int.cast_natCast]
    have hs2 : Summable (f ∘ Sum.inr) := by
      refine ((summable_exp_neg_pi_nat one_pos).comp_injective Nat.succ_injective).congr fun m => ?_
      change Real.exp (-Real.pi * 1 * ((m + 1 : ℕ) : ℝ) ^ 2) =
        Real.exp (-Real.pi * 1 * (intSplitEquiv (Sum.inr m) : ℝ) ^ 2)
      rw [intSplitEquiv_inr, Int.cast_neg, Int.cast_natCast, neg_sq]
    rw [hrew, tsum_sum_eq_add f hs1 hs2]
    have h1 : (∑' m : ℕ, f (Sum.inl m)) = 1 + ∑' m : ℕ, q ^ ((m + 1) * (m + 1)) := by
      change (∑' m : ℕ, (f ∘ Sum.inl) m) = _
      rw [hs1.tsum_eq_zero_add]
      have h0 : (f ∘ Sum.inl) 0 = 1 := by dsimp only [f, Function.comp]; rw [intSplitEquiv_inl]; norm_num
      rw [h0]
      congr 1
      refine tsum_congr fun m => ?_
      dsimp only [f, Function.comp]; rw [intSplitEquiv_inl, Int.cast_natCast]; exact hq_sq (m + 1)
    have h2 : (∑' m : ℕ, f (Sum.inr m)) = ∑' m : ℕ, q ^ ((m + 1) * (m + 1)) := by
      refine tsum_congr fun m => ?_
      dsimp only [f]; rw [intSplitEquiv_inr, Int.cast_neg, Int.cast_natCast, neg_sq]
      exact hq_sq (m + 1)
    rw [h1, h2]; ring
  have ht3_sum : (∑' n : ℕ, t3 n * q ^ n) = 1 + 2 * ∑' m : ℕ, q ^ ((m + 1) * (m + 1)) := by
    have hinj : Function.Injective (fun m : ℕ => m * m) := by
      intro a b hab
      have := congr_arg Nat.sqrt hab
      simpa [Nat.sqrt_eq] using this
    have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => m * m) → t3 n * q ^ n = 0 := by
      intro n hn
      unfold t3
      have h0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, rfl⟩
      have hsq : Nat.sqrt n * Nat.sqrt n ≠ n := fun h => hn ⟨Nat.sqrt n, h⟩
      simp [h0, hsq]
    have hcomp : HasSum (fun m : ℕ => t3 (m * m) * q ^ (m * m)) (∑' n : ℕ, t3 n * q ^ n) :=
      (hinj.hasSum_iff hsupp).2 summable_t3_q.hasSum
    rw [← hcomp.tsum_eq, hcomp.summable.tsum_eq_zero_add]
    simp only [mul_zero, t3_zero, pow_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hne : (m + 1) * (m + 1) ≠ 0 := by positivity
    simp [t3, hne]
  rw [ht3_sum, hT3]

lemma tsum_t4_eq_T4_one : (∑' n : ℕ, ((-1 : ℝ) ^ n * t3 n) * q ^ n) = T4 1 := by
  have hq_sq : ∀ m : ℕ, Real.exp (-Real.pi * 1 * (m : ℝ) ^ 2) = q ^ (m * m) := by
    intro m
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hT4 : T4 1 = 1 + 2 * ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * q ^ ((m + 1) * (m + 1)) := by
    unfold T4
    let f : ℕ ⊕ ℕ → ℝ := fun x =>
      signInt (intSplitEquiv x) * Real.exp (-Real.pi * 1 * (intSplitEquiv x : ℝ) ^ 2)
    have hrew : (∑' n : ℤ, signInt n * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2)) =
        ∑' x : ℕ ⊕ ℕ, f x :=
      (intSplitEquiv.tsum_eq (fun n : ℤ => signInt n * Real.exp (-Real.pi * 1 * (n : ℝ) ^ 2))).symm
    have hs1 : Summable (f ∘ Sum.inl) := by
      refine Summable.of_norm ?_
      refine (summable_exp_neg_pi_nat one_pos).congr fun m => ?_
      change Real.exp (-Real.pi * 1 * (m : ℝ) ^ 2) =
        ‖signInt (intSplitEquiv (Sum.inl m)) * Real.exp (-Real.pi * 1 * (intSplitEquiv (Sum.inl m) : ℝ) ^ 2)‖
      rw [intSplitEquiv_inl, Real.norm_eq_abs, abs_mul, abs_signInt, one_mul,
        abs_of_pos (Real.exp_pos _), Int.cast_natCast]
    have hs2 : Summable (f ∘ Sum.inr) := by
      refine Summable.of_norm ?_
      refine ((summable_exp_neg_pi_nat one_pos).comp_injective Nat.succ_injective).congr fun m => ?_
      change Real.exp (-Real.pi * 1 * ((m + 1 : ℕ) : ℝ) ^ 2) =
        ‖signInt (intSplitEquiv (Sum.inr m)) * Real.exp (-Real.pi * 1 * (intSplitEquiv (Sum.inr m) : ℝ) ^ 2)‖
      rw [intSplitEquiv_inr, Real.norm_eq_abs, abs_mul, abs_signInt, one_mul,
        abs_of_pos (Real.exp_pos _), Int.cast_neg, Int.cast_natCast, neg_sq]
    rw [hrew, tsum_sum_eq_add f hs1 hs2]
    have h1 : (∑' m : ℕ, f (Sum.inl m)) =
        1 + ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * q ^ ((m + 1) * (m + 1)) := by
      change (∑' m : ℕ, (f ∘ Sum.inl) m) = _
      rw [hs1.tsum_eq_zero_add]
      have h0 : (f ∘ Sum.inl) 0 = 1 := by
        dsimp only [f, Function.comp]; rw [intSplitEquiv_inl]; norm_num [signInt]
      rw [h0]
      congr 1
      refine tsum_congr fun m => ?_
      dsimp only [f, Function.comp]
      rw [intSplitEquiv_inl, signInt_natCast, Int.cast_natCast, hq_sq (m + 1)]
    have h2 : (∑' m : ℕ, f (Sum.inr m)) =
        ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * q ^ ((m + 1) * (m + 1)) := by
      refine tsum_congr fun m => ?_
      dsimp only [f]
      rw [intSplitEquiv_inr, signInt_neg, signInt_natCast, Int.cast_neg, Int.cast_natCast, neg_sq,
        hq_sq (m + 1)]
    rw [h1, h2]; ring
  have ht4_sum : (∑' n : ℕ, ((-1 : ℝ) ^ n * t3 n) * q ^ n) =
      1 + 2 * ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * q ^ ((m + 1) * (m + 1)) := by
    have hinj : Function.Injective (fun m : ℕ => m * m) := by
      intro a b hab
      have := congr_arg Nat.sqrt hab
      simpa [Nat.sqrt_eq] using this
    have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => m * m) →
        ((-1 : ℝ) ^ n * t3 n) * q ^ n = 0 := by
      intro n hn
      unfold t3
      have h0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, rfl⟩
      have hsq : Nat.sqrt n * Nat.sqrt n ≠ n := fun h => hn ⟨Nat.sqrt n, h⟩
      simp [h0, hsq]
    have hcomp : HasSum (fun m : ℕ => ((-1 : ℝ) ^ (m * m) * t3 (m * m)) * q ^ (m * m))
        (∑' n : ℕ, ((-1 : ℝ) ^ n * t3 n) * q ^ n) :=
      (hinj.hasSum_iff hsupp).2 summable_t4_q.hasSum
    rw [← hcomp.tsum_eq, hcomp.summable.tsum_eq_zero_add]
    simp only [mul_zero, pow_zero, t3_zero, mul_one]
    congr 1
    rw [← tsum_mul_left]
    refine tsum_congr fun m => ?_
    have hne : (m + 1) * (m + 1) ≠ 0 := by positivity
    have hsq : Nat.sqrt ((m + 1) * (m + 1)) * Nat.sqrt ((m + 1) * (m + 1)) = (m + 1) * (m + 1) := by
      rw [Nat.sqrt_eq]
    rw [neg_one_pow_mul_self (m + 1)]
    simp only [t3, hne, ↓reduceIte, hsq]
    ring
  rw [ht4_sum, hT4]

def intParityEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv := by
    rintro (k | k)
    · simp
    · have h : (2 * k + 1) % 2 ≠ 0 := by omega
      simp only [h, ↓reduceIte, Sum.inr.injEq]
      omega
  right_inv := by
    intro n
    dsimp only
    split_ifs <;> dsimp only <;> omega

lemma intParityEquiv_inl (k : ℤ) : intParityEquiv (Sum.inl k) = 2 * k := rfl
lemma intParityEquiv_inr (k : ℤ) : intParityEquiv (Sum.inr k) = 2 * k + 1 := rfl

lemma T3_half_eq : T3 (1 / 2) = T3 2 + T2 2 := by
  unfold T3 T2
  let f : ℤ ⊕ ℤ → ℝ := fun x => Real.exp (-Real.pi * (1 / 2) * (intParityEquiv x : ℝ) ^ 2)
  have hrew : (∑' n : ℤ, Real.exp (-Real.pi * (1 / 2) * (n : ℝ) ^ 2)) = ∑' x : ℤ ⊕ ℤ, f x :=
    (intParityEquiv.tsum_eq (fun n : ℤ => Real.exp (-Real.pi * (1 / 2) * (n : ℝ) ^ 2))).symm
  have hs1 : Summable (f ∘ Sum.inl) := by
    refine (summable_T3_term (by norm_num : (0 : ℝ) < 2)).congr fun k => ?_
    change Real.exp (-Real.pi * 2 * (k : ℝ) ^ 2) =
      Real.exp (-Real.pi * (1 / 2) * (intParityEquiv (Sum.inl k) : ℝ) ^ 2)
    rw [intParityEquiv_inl]; push_cast; congr 1; ring
  have hs2 : Summable (f ∘ Sum.inr) := by
    refine (summable_T2_term (by norm_num : (0 : ℝ) < 2)).congr fun k => ?_
    change Real.exp (-Real.pi * 2 * ((k : ℝ) + 1 / 2) ^ 2) =
      Real.exp (-Real.pi * (1 / 2) * (intParityEquiv (Sum.inr k) : ℝ) ^ 2)
    rw [intParityEquiv_inr]; push_cast; congr 1; ring
  rw [hrew, tsum_sum_eq_add f hs1 hs2]
  congr 1
  · refine tsum_congr fun k => ?_
    dsimp only [f]; rw [intParityEquiv_inl]; push_cast; congr 1; ring
  · refine tsum_congr fun k => ?_
    dsimp only [f]; rw [intParityEquiv_inr]; push_cast; congr 1; ring

lemma T2_two_eq : T2 2 = (Real.sqrt 2 - 1) * T3 2 := by
  have hpois := Real.tsum_exp_neg_mul_int_sq (by norm_num : (0 : ℝ) < 2)
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * 2 * (n : ℝ) ^ 2)) = T3 2 := rfl
  have hrhs : (∑' n : ℤ, Real.exp (-Real.pi / 2 * (n : ℝ) ^ 2)) = T3 (1 / 2) := by
    unfold T3
    refine tsum_congr fun n => ?_
    congr 1; ring
  rw [hlhs, hrhs, ← Real.sqrt_eq_rpow 2, T3_half_eq] at hpois
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hmul : Real.sqrt 2 * T3 2 = T3 2 + T2 2 := by
    calc Real.sqrt 2 * T3 2
        = Real.sqrt 2 * (1 / Real.sqrt 2 * (T3 2 + T2 2)) := congr_arg (Real.sqrt 2 * ·) hpois
      _ = (Real.sqrt 2 * (1 / Real.sqrt 2)) * (T3 2 + T2 2) := by ring
      _ = T3 2 + T2 2 := by rw [mul_one_div_cancel hsq2.ne', one_mul]
  linarith

def int2ParityToFun : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ
  | Sum.inl p => (p.1 + p.2, p.1 - p.2)
  | Sum.inr p => (p.1 + p.2 + 1, p.1 - p.2)

def int2ParityInvFun (p : ℤ × ℤ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) :=
  if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)

lemma int2Parity_left_inv : Function.LeftInverse int2ParityInvFun int2ParityToFun := by
  rintro (⟨u, v⟩ | ⟨u, v⟩)
  · dsimp only [int2ParityToFun, int2ParityInvFun]
    have h : (u + v + (u - v)) % 2 = 0 := by omega
    simp only [h, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]
    omega
  · dsimp only [int2ParityToFun, int2ParityInvFun]
    have h : (u + v + 1 + (u - v)) % 2 ≠ 0 := by omega
    simp only [h, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]
    omega

lemma int2Parity_right_inv : Function.RightInverse int2ParityInvFun int2ParityToFun := by
  rintro ⟨m, n⟩
  dsimp only [int2ParityToFun, int2ParityInvFun]
  split_ifs <;> dsimp only [int2ParityToFun] <;> ext <;> dsimp only <;> omega

def int2ParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun := int2ParityToFun
  invFun := int2ParityInvFun
  left_inv := int2Parity_left_inv
  right_inv := int2Parity_right_inv

lemma int2ParityEquiv_inl_fst (p : ℤ × ℤ) : (int2ParityEquiv (Sum.inl p)).1 = p.1 + p.2 := rfl
lemma int2ParityEquiv_inl_snd (p : ℤ × ℤ) : (int2ParityEquiv (Sum.inl p)).2 = p.1 - p.2 := rfl
lemma int2ParityEquiv_inr_fst (p : ℤ × ℤ) : (int2ParityEquiv (Sum.inr p)).1 = p.1 + p.2 + 1 := rfl
lemma int2ParityEquiv_inr_snd (p : ℤ × ℤ) : (int2ParityEquiv (Sum.inr p)).2 = p.1 - p.2 := rfl

lemma summable_T3_prod (c : ℝ) (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-Real.pi * c * (p.1 : ℝ) ^ 2) * Real.exp (-Real.pi * c * (p.2 : ℝ) ^ 2)) :=
  (summable_T3_term hc).mul_of_nonneg (summable_T3_term hc)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

lemma summable_T2_prod (c : ℝ) (hc : 0 < c) :
    Summable (fun p : ℤ × ℤ =>
      Real.exp (-Real.pi * c * ((p.1 : ℝ) + 1 / 2) ^ 2) *
      Real.exp (-Real.pi * c * ((p.2 : ℝ) + 1 / 2) ^ 2)) :=
  (summable_T2_term hc).mul_of_nonneg (summable_T2_term hc)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)

lemma tsum_sq_eq_tsum_prod {f : ℤ → ℝ} (hf : Summable f)
    (hprod : Summable (fun p : ℤ × ℤ => f p.1 * f p.2)) :
    (∑' n : ℤ, f n) ^ 2 = ∑' p : ℤ × ℤ, f p.1 * f p.2 := by
  rw [sq]
  exact hf.tsum_mul_tsum hf hprod

lemma T3_sq_eq_prod {c : ℝ} (hc : 0 < c) :
    T3 c ^ 2 = ∑' p : ℤ × ℤ,
      Real.exp (-Real.pi * c * (p.1 : ℝ) ^ 2) * Real.exp (-Real.pi * c * (p.2 : ℝ) ^ 2) :=
  tsum_sq_eq_tsum_prod (summable_T3_term hc) (summable_T3_prod c hc)

lemma T2_sq_eq_prod {c : ℝ} (hc : 0 < c) :
    T2 c ^ 2 = ∑' p : ℤ × ℤ,
      Real.exp (-Real.pi * c * ((p.1 : ℝ) + 1 / 2) ^ 2) *
      Real.exp (-Real.pi * c * ((p.2 : ℝ) + 1 / 2) ^ 2) :=
  tsum_sq_eq_tsum_prod (summable_T2_term hc) (summable_T2_prod c hc)

lemma T3_one_sq : T3 1 ^ 2 = T3 2 ^ 2 + T2 2 ^ 2 := by
  let f : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ := fun x =>
    Real.exp (-Real.pi * 1 * ((int2ParityEquiv x).1 : ℝ) ^ 2) *
    Real.exp (-Real.pi * 1 * ((int2ParityEquiv x).2 : ℝ) ^ 2)
  have hinl : ∀ p : ℤ × ℤ,
      Real.exp (-Real.pi * 2 * (p.1 : ℝ) ^ 2) * Real.exp (-Real.pi * 2 * (p.2 : ℝ) ^ 2) =
      f (Sum.inl p) := by
    intro p
    dsimp only [f]
    rw [int2ParityEquiv_inl_fst, int2ParityEquiv_inl_snd, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have hinr : ∀ p : ℤ × ℤ,
      Real.exp (-Real.pi * 2 * ((p.1 : ℝ) + 1 / 2) ^ 2) *
      Real.exp (-Real.pi * 2 * ((p.2 : ℝ) + 1 / 2) ^ 2) = f (Sum.inr p) := by
    intro p
    dsimp only [f]
    rw [int2ParityEquiv_inr_fst, int2ParityEquiv_inr_snd, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have hs1 : Summable (f ∘ Sum.inl) := (summable_T3_prod 2 (by norm_num)).congr hinl
  have hs2 : Summable (f ∘ Sum.inr) := (summable_T2_prod 2 (by norm_num)).congr hinr
  have hrew : (∑' p : ℤ × ℤ,
      Real.exp (-Real.pi * 1 * (p.1 : ℝ) ^ 2) * Real.exp (-Real.pi * 1 * (p.2 : ℝ) ^ 2)) =
      ∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ), f x :=
    (int2ParityEquiv.tsum_eq (fun p : ℤ × ℤ =>
      Real.exp (-Real.pi * 1 * (p.1 : ℝ) ^ 2) * Real.exp (-Real.pi * 1 * (p.2 : ℝ) ^ 2))).symm
  rw [T3_sq_eq_prod one_pos, T3_sq_eq_prod (by norm_num), T2_sq_eq_prod (by norm_num),
    hrew, tsum_sum_eq_add f hs1 hs2]
  congr 1
  · exact tsum_congr fun p => (hinl p).symm
  · exact tsum_congr fun p => (hinr p).symm

lemma summable_T4_one_prod :
    Summable (fun p : ℤ × ℤ =>
      (signInt p.1 * Real.exp (-Real.pi * 1 * (p.1 : ℝ) ^ 2)) *
      (signInt p.2 * Real.exp (-Real.pi * 1 * (p.2 : ℝ) ^ 2))) := by
  refine Summable.of_norm ?_
  refine (summable_T3_prod 1 one_pos).congr fun p => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_signInt, abs_signInt,
    one_mul, one_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]

lemma T4_one_sq : T4 1 ^ 2 = T3 2 ^ 2 - T2 2 ^ 2 := by
  have hsq_T41 : T4 1 ^ 2 = ∑' p : ℤ × ℤ,
      (signInt p.1 * Real.exp (-Real.pi * 1 * (p.1 : ℝ) ^ 2)) *
      (signInt p.2 * Real.exp (-Real.pi * 1 * (p.2 : ℝ) ^ 2)) :=
    tsum_sq_eq_tsum_prod (summable_T4_term one_pos) summable_T4_one_prod
  let f : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℝ := fun x =>
    (signInt (int2ParityEquiv x).1 * Real.exp (-Real.pi * 1 * ((int2ParityEquiv x).1 : ℝ) ^ 2)) *
    (signInt (int2ParityEquiv x).2 * Real.exp (-Real.pi * 1 * ((int2ParityEquiv x).2 : ℝ) ^ 2))
  have hinl : ∀ p : ℤ × ℤ,
      Real.exp (-Real.pi * 2 * (p.1 : ℝ) ^ 2) * Real.exp (-Real.pi * 2 * (p.2 : ℝ) ^ 2) =
      f (Sum.inl p) := by
    intro p
    dsimp only [f]
    rw [int2ParityEquiv_inl_fst, int2ParityEquiv_inl_snd]
    have hmul_sign : signInt (p.1 + p.2) * Real.exp (-Real.pi * 1 * ((p.1 + p.2 : ℤ) : ℝ) ^ 2) *
        (signInt (p.1 - p.2) * Real.exp (-Real.pi * 1 * ((p.1 - p.2 : ℤ) : ℝ) ^ 2)) =
        (signInt (p.1 + p.2) * signInt (p.1 - p.2)) *
        (Real.exp (-Real.pi * 1 * ((p.1 + p.2 : ℤ) : ℝ) ^ 2) *
         Real.exp (-Real.pi * 1 * ((p.1 - p.2 : ℤ) : ℝ) ^ 2)) := by ring
    rw [hmul_sign, signInt_mul_even, one_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1; push_cast; ring
  have hinr : ∀ p : ℤ × ℤ,
      -(Real.exp (-Real.pi * 2 * ((p.1 : ℝ) + 1 / 2) ^ 2) *
        Real.exp (-Real.pi * 2 * ((p.2 : ℝ) + 1 / 2) ^ 2)) = f (Sum.inr p) := by
    intro p
    dsimp only [f]
    rw [int2ParityEquiv_inr_fst, int2ParityEquiv_inr_snd]
    have hmul_sign : signInt (p.1 + p.2 + 1) * Real.exp (-Real.pi * 1 * ((p.1 + p.2 + 1 : ℤ) : ℝ) ^ 2) *
        (signInt (p.1 - p.2) * Real.exp (-Real.pi * 1 * ((p.1 - p.2 : ℤ) : ℝ) ^ 2)) =
        (signInt (p.1 + p.2 + 1) * signInt (p.1 - p.2)) *
        (Real.exp (-Real.pi * 1 * ((p.1 + p.2 + 1 : ℤ) : ℝ) ^ 2) *
         Real.exp (-Real.pi * 1 * ((p.1 - p.2 : ℤ) : ℝ) ^ 2)) := by ring
    rw [hmul_sign, signInt_mul_odd, neg_one_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2; push_cast; ring
  have hs1 : Summable (f ∘ Sum.inl) := (summable_T3_prod 2 (by norm_num)).congr hinl
  have hs2 : Summable (f ∘ Sum.inr) := (summable_T2_prod 2 (by norm_num)).neg.congr hinr
  have hrew : (∑' p : ℤ × ℤ,
      (signInt p.1 * Real.exp (-Real.pi * 1 * (p.1 : ℝ) ^ 2)) *
      (signInt p.2 * Real.exp (-Real.pi * 1 * (p.2 : ℝ) ^ 2))) =
      ∑' x : (ℤ × ℤ) ⊕ (ℤ × ℤ), f x :=
    (int2ParityEquiv.tsum_eq (fun p : ℤ × ℤ =>
      (signInt p.1 * Real.exp (-Real.pi * 1 * (p.1 : ℝ) ^ 2)) *
      (signInt p.2 * Real.exp (-Real.pi * 1 * (p.2 : ℝ) ^ 2)))).symm
  rw [hsq_T41, T3_sq_eq_prod (by norm_num), T2_sq_eq_prod (by norm_num),
    hrew, tsum_sum_eq_add f hs1 hs2, sub_eq_add_neg, ← tsum_neg]
  congr 1
  · exact tsum_congr fun p => (hinl p).symm
  · exact tsum_congr fun p => (hinr p).symm

lemma T3_one_pos : 0 < T3 1 := by
  have h1 : (1 : ℝ) ≤ T3 1 := by
    have h0 := (summable_T3_term one_pos).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le)
    simpa [T3] using h0
  linarith

lemma T4_one_pos : 0 < T4 1 := by
  rw [← tsum_t4_eq_T4_one, summable_t4_q.tsum_eq_zero_add]
  simp only [pow_zero, t3_zero, mul_one]
  have htail_le : ∑' m : ℕ, t3 (m + 1) * q ^ (m + 1) ≤ 2 / 3 := by
    refine Real.tsum_le_of_sum_range_le
      (fun m => mul_nonneg (t3_nonneg (m + 1)) (pow_nonneg q_pos.le (m + 1))) fun N => ?_
    have hshift : ∑ m ∈ Finset.range N, t3 (m + 1) * q ^ (m + 1) =
        ∑ m ∈ Finset.Icc 1 N, t3 m * q ^ m := by
      refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
      · intro a _ b _ h; dsimp only at h; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Finset.mem_range] at hm ⊢
        exact ⟨m - 1, by omega, by omega⟩
      · intro _ _; rfl
    rw [hshift]
    exact sum_tail_t3_q_le N
  have habs_le : -(∑' m : ℕ, t3 (m + 1) * q ^ (m + 1)) ≤
      ∑' m : ℕ, ((-1 : ℝ) ^ (m + 1) * t3 (m + 1)) * q ^ (m + 1) := by
    have hs1 : Summable (fun m : ℕ => -(t3 (m + 1) * q ^ (m + 1))) :=
      (summable_t3_q.comp_injective Nat.succ_injective).neg
    have hs2 : Summable (fun m : ℕ => ((-1 : ℝ) ^ (m + 1) * t3 (m + 1)) * q ^ (m + 1)) :=
      summable_t4_q.comp_injective Nat.succ_injective
    rw [← tsum_neg]
    refine hs1.tsum_le_tsum (fun m => ?_) hs2
    have h1 : -1 ≤ (-1 : ℝ) ^ (m + 1) := by
      rcases Nat.even_or_odd (m + 1) with he | ho
      · rw [he.neg_one_pow]; norm_num
      · rw [ho.neg_one_pow]
    have hnn : 0 ≤ t3 (m + 1) * q ^ (m + 1) :=
      mul_nonneg (t3_nonneg (m + 1)) (pow_nonneg q_pos.le (m + 1))
    nlinarith
  linarith

lemma T3_one_div_T4_one : T3 1 / T4 1 = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hT3sq : T3 1 ^ 2 = (4 - 2 * Real.sqrt 2) * T3 2 ^ 2 := by
    rw [T3_one_sq, T2_two_eq]
    nlinarith [hsq2]
  have hT4sq : T4 1 ^ 2 = (2 * Real.sqrt 2 - 2) * T3 2 ^ 2 := by
    rw [T4_one_sq, T2_two_eq]
    nlinarith [hsq2]
  have hratio2 : T3 1 ^ 2 = Real.sqrt 2 * T4 1 ^ 2 := by
    rw [hT3sq, hT4sq]
    nlinarith [hsq2]
  have hratio4 : (T3 1 / T4 1) ^ 4 = 2 := by
    rw [div_pow]
    have hT4_ne : T4 1 ^ 4 ≠ 0 := pow_ne_zero 4 T4_one_pos.ne'
    rw [div_eq_iff hT4_ne]
    calc T3 1 ^ 4 = (T3 1 ^ 2) ^ 2 := by ring
      _ = (Real.sqrt 2 * T4 1 ^ 2) ^ 2 := by rw [hratio2]
      _ = Real.sqrt 2 ^ 2 * T4 1 ^ 4 := by ring
      _ = 2 * T4 1 ^ 4 := by rw [hsq2]
  have hrpow4 : ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hpos_lhs : 0 ≤ T3 1 / T4 1 := div_nonneg T3_one_pos.le T4_one_pos.le
  have hpos_rhs : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by norm_num) _
  have heq_pow : (T3 1 / T4 1) ^ 4 = ((2 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 := by rw [hratio4, hrpow4]
  exact (pow_left_inj₀ hpos_lhs hpos_rhs (by norm_num : 4 ≠ 0)).1 heq_pow

theorem main_proof :
    HasSum (fun k : ℕ => A007096 k / Real.exp ((k : ℝ) * Real.pi)) ((2 : ℝ) ^ ((1 : ℝ) / 4)) := by
  have h := hasSum_A007096_eq_div
  rwa [tsum_t3_eq_T3_one, tsum_t4_eq_T4_one, T3_one_div_T4_one] at h

end A010767Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a010767.main := A010767Proof.main_proof
