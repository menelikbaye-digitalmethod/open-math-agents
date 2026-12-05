import FormalConjectures.Wikipedia.RiemannZetaValues

/-! Proof of `RiemannZetaValues.apery_central_binomial_series` via Markov–Apéry telescoping. -/

open Finset Filter
open scoped Nat

namespace OMA_Apery

private noncomputable def F (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (k ! : ℝ) ^ 2 * ((n - k - 1)! : ℝ) / ((n : ℝ) ^ 2 * ((n + k)! : ℝ))

private noncomputable def H (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ) ^ 2 * ((n - k)! : ℝ) / (2 * k * ((n + k)! : ℝ))

private lemma fact_pred {m : ℕ} (hm : 1 ≤ m) : (m ! : ℝ) = m * ((m - 1)! : ℝ) := by
  cases m with
  | zero => omega
  | succ k => simp [Nat.factorial_succ]

private lemma cb_eq {n : ℕ} : (Nat.centralBinom n : ℝ) * (n ! : ℝ) ^ 2 = ((2 * n)! : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, mul_assoc, ← sq] at h
  exact_mod_cast (show Nat.centralBinom n * n ! ^ 2 = (2 * n)! from h)

private lemma F_zero {n : ℕ} (hn : 1 ≤ n) : F n 0 = 1 / (n : ℝ) ^ 3 := by
  unfold F
  rw [Nat.sub_zero, add_zero, fact_pred hn]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, one_mul]
  field_simp [hn0, hf0]

private lemma F_last {n : ℕ} (hn : 1 ≤ n) :
    F n (n - 1) = 2 * (-1 : ℝ) ^ (n - 1) / ((n : ℝ) ^ 3 * Nat.centralBinom n) := by
  unfold F
  rw [show n - (n - 1) - 1 = 0 by omega, show n + (n - 1) = 2 * n - 1 by omega,
    Nat.factorial_zero, Nat.cast_one, mul_one]
  have hcb := cb_eq (n := n)
  rw [fact_pred hn, fact_pred (show 1 ≤ 2 * n by omega)] at hcb
  push_cast at hcb
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf1 : ((2 * n - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcb0 : (Nat.centralBinom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hn0) hf1) (mul_ne_zero (pow_ne_zero 3 hn0) hcb0)]
  have hkey : 2 * ((2 * n - 1)! : ℝ) = (n : ℝ) * Nat.centralBinom n * ((n - 1)! : ℝ) ^ 2 :=
    mul_left_cancel₀ hn0 (by linear_combination -hcb)
  calc (-1 : ℝ) ^ (n - 1) * ((n - 1)! : ℝ) ^ 2 * ((n : ℝ) ^ 3 * Nat.centralBinom n)
      = (-1 : ℝ) ^ (n - 1) * (n : ℝ) ^ 2 * ((n : ℝ) * Nat.centralBinom n * ((n - 1)! : ℝ) ^ 2) := by ring
    _ = (-1 : ℝ) ^ (n - 1) * (n : ℝ) ^ 2 * (2 * ((2 * n - 1)! : ℝ)) := by rw [← hkey]
    _ = 2 * (-1 : ℝ) ^ (n - 1) * ((n : ℝ) ^ 2 * ((2 * n - 1)! : ℝ)) := by ring

private lemma H_diag {k : ℕ} (hk : 1 ≤ k) :
    H k k = (-1 : ℝ) ^ (k - 1) / (2 * (k : ℝ) ^ 3 * Nat.centralBinom k) := by
  unfold H
  rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, ← two_mul]
  have hcb := cb_eq (n := k)
  rw [fact_pred hk] at hcb
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf0 : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcb0 : (Nat.centralBinom k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_pos k).ne'
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hk0) hf0)
    (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 3 hk0)) hcb0)]
  rw [← hcb]
  ring

private lemma F_sub {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    F n (k - 1) - F n k = H (n - 1) k - H n k := by
  unfold F H
  rw [show n - (k - 1) - 1 = n - k by omega, show n + (k - 1) = n + k - 1 by omega,
    show n - 1 - k = n - k - 1 by omega, show n - 1 + k = n + k - 1 by omega,
    fact_pred hk, fact_pred (show 1 ≤ n - k by omega), fact_pred (show 1 ≤ n + k by omega),
    show (-1 : ℝ) ^ k = -(-1 : ℝ) ^ (k - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]; ring]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf1 : ((n + k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnk : (n : ℝ) + k ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega), show ((n + k : ℕ) : ℝ) = (n : ℝ) + k by push_cast; rfl]
  field_simp [hn0, hk0, hf1, hnk]
  ring

private lemma partial_sum_id (N : ℕ) :
    (∑ n ∈ range N, (1 : ℝ) / (n + 1) ^ 3) -
      (5 / 2 : ℝ) * (∑ n ∈ range N, (-1 : ℝ) ^ n / ((n + 1) ^ 3 * Nat.centralBinom (n + 1))) =
    -(∑ k ∈ range N, H N (k + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    have htele : F (N + 1) 0 - F (N + 1) N =
        ∑ k ∈ range N, (H N (k + 1) - H (N + 1) (k + 1)) := by
      rw [← sum_range_sub' (F (N + 1)) N]
      refine sum_congr rfl fun k hk => ?_
      simpa using F_sub (n := N + 1) (k := k + 1) (by omega) (by rw [mem_range] at hk; omega)
    have hf0 := F_zero (n := N + 1) (by omega)
    have hfl := F_last (n := N + 1) (by omega)
    have hd := H_diag (k := N + 1) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hf0 hfl hd
    rw [hf0, hfl, sum_sub_distrib] at htele
    have hd' : H (N + 1) (N + 1) =
        (1 / 2 : ℝ) * ((-1 : ℝ) ^ N / (((N : ℝ) + 1) ^ 3 * Nat.centralBinom (N + 1))) := by
      rw [hd]; field_simp
    linear_combination ih + htele + hd'

private lemma abs_H_le {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    |H N k| ≤ 1 / (2 * (N : ℝ) ^ 2) := by
  unfold H
  have hden : 0 < 2 * (k : ℝ) * ((N + k)! : ℝ) := by positivity
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hden,
    div_le_div_iff₀ hden (by positivity)]
  have hA : N * (k - 1)! * (N - k)! ≤ N ! := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ N - 1 by omega)
    have h2 : 1 ≤ (N - 1).choose (k - 1) := Nat.choose_pos (by omega)
    rw [show N - 1 - (k - 1) = N - k by omega] at h1
    have h3 : (k - 1)! * (N - k)! ≤ (N - 1)! := by nlinarith
    have h4 : N ! = N * (N - 1)! := by exact_mod_cast fact_pred (by omega : 1 ≤ N)
    rw [h4, mul_assoc]
    exact Nat.mul_le_mul_left N h3
  have hB : N * (k - 1)! * N ! ≤ (N + k)! := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ N + k - 1 by omega)
    have h2 : 1 ≤ (N + k - 1).choose (k - 1) := Nat.choose_pos (by omega)
    rw [show N + k - 1 - (k - 1) = N by omega] at h1
    have h3 : (k - 1)! * N ! ≤ (N + k - 1)! := by nlinarith
    have h4 : (N + k)! = (N + k) * (N + k - 1)! := by exact_mod_cast fact_pred (by omega : 1 ≤ N + k)
    rw [h4]
    calc N * (k - 1)! * N ! = N * ((k - 1)! * N !) := by ring
      _ ≤ (N + k) * (N + k - 1)! := Nat.mul_le_mul (by omega) h3
  have hnat : (k - 1)! ^ 2 * (N - k)! * N ^ 2 ≤ k * (N + k)! := by
    have h1 : (k - 1)! ^ 2 * (N - k)! * N ^ 2 * N ! ≤ (N + k)! * N ! := by
      calc (k - 1)! ^ 2 * (N - k)! * N ^ 2 * N !
          = (N * (k - 1)! * (N - k)!) * (N * (k - 1)! * N !) := by ring
        _ ≤ N ! * (N + k)! := Nat.mul_le_mul hA hB
        _ = (N + k)! * N ! := by ring
    exact le_trans (Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos N)) (Nat.le_mul_of_pos_left _ hk1)
  have hr : ((k - 1)! : ℝ) ^ 2 * ((N - k)! : ℝ) * (N : ℝ) ^ 2 ≤ (k : ℝ) * ((N + k)! : ℝ) := by
    exact_mod_cast hnat
  calc ((k - 1)! : ℝ) ^ 2 * ((N - k)! : ℝ) * (2 * (N : ℝ) ^ 2)
      = 2 * (((k - 1)! : ℝ) ^ 2 * ((N - k)! : ℝ) * (N : ℝ) ^ 2) := by ring
    _ ≤ 2 * ((k : ℝ) * ((N + k)! : ℝ)) := mul_le_mul_of_nonneg_left hr (by norm_num)
    _ = 1 * (2 * (k : ℝ) * ((N + k)! : ℝ)) := by ring

private lemma real_apery :
    (∑' n : ℕ, (1 : ℝ) / (n + 1) ^ 3) =
      (5 / 2 : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n + 1) ^ 3 * Nat.centralBinom (n + 1)) := by
  let z (n : ℕ) : ℝ := 1 / (n + 1) ^ 3
  let a (n : ℕ) : ℝ := (-1) ^ n / ((n + 1) ^ 3 * Nat.centralBinom (n + 1))
  have hz : Summable z := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [z, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
  have ha : Summable a := by
    refine Summable.of_norm_bounded hz fun n => ?_
    have hcb : (1 : ℝ) ≤ Nat.centralBinom (n + 1) := by
      exact_mod_cast Nat.centralBinom_pos (n + 1)
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (n + 1) ^ 3 * Nat.centralBinom (n + 1))]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_right (by positivity) hcb)
  have h1 := hz.hasSum.tendsto_sum_nat.sub (ha.hasSum.tendsto_sum_nat.const_mul (5 / 2 : ℝ))
  have h2 : Tendsto (fun N => (∑ n ∈ range N, z n) - (5 / 2 : ℝ) * ∑ n ∈ range N, a n)
      atTop (nhds 0) := by
    simp_rw [show ∀ N, (∑ n ∈ range N, z n) - (5 / 2 : ℝ) * ∑ n ∈ range N, a n =
      -(∑ k ∈ range N, H N (k + 1)) from fun N => by dsimp [z, a]; exact partial_sum_id N]
    refine squeeze_zero_norm' (a := fun N : ℕ => (1 : ℝ) / (2 * N)) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [Real.norm_eq_abs, abs_neg]
      calc |∑ k ∈ range N, H N (k + 1)|
          ≤ ∑ k ∈ range N, |H N (k + 1)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ range N, 1 / (2 * (N : ℝ) ^ 2) :=
            sum_le_sum fun k hk => abs_H_le (by omega) (by rw [mem_range] at hk; omega)
        _ = 1 / (2 * (N : ℝ)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
            have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hN0]
    · simpa [div_eq_mul_inv, mul_comm] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2 : ℝ)
  exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)

end OMA_Apery

theorem OMA.solution : type_of% @RiemannZetaValues.apery_central_binomial_series := by
  have hz : riemannZeta (3 : ℂ) = ∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ (3 : ℕ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num)]
    congr 1; ext n; rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hc := congrArg Complex.ofReal OMA_Apery.real_apery
  rw [Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_tsum] at hc
  rw [hz]; simpa using hc
