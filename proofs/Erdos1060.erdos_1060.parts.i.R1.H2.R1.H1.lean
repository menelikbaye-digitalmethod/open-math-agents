import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1

-- Credit: @Oceanswave
/-! Proves `Erdos1060.erdos_1060.parts.i.R1.H2.R1.H1`: proves `log (log n) ≤ 3 * Nat.log 2 (Nat.log 2 n)`
for `n ≥ 16`, eliminates `k = 0, 1` and `σ 1 k`, and converts the pure-`ℕ` power bound
`card ^ (3 * m * Nat.log 2 (Nat.log 2 n)) ≤ n` to `card ≤ n ^ (1 / (m * log (log n)))`. -/

open scoped ArithmeticFunction.sigma Classical

namespace OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1

private lemma log_lt_natLog_add_one {t : ℕ} (ht : 1 ≤ t) :
    Real.log (t : ℝ) < ((Nat.log 2 t + 1 : ℕ) : ℝ) := by
  have hlt_pow : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by omega) t
  have hlt_r : (t : ℝ) < (2 : ℝ) ^ (Nat.log 2 t + 1) := by exact_mod_cast hlt_pow
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hlog : Real.log (t : ℝ) < Real.log ((2 : ℝ) ^ (Nat.log 2 t + 1)) :=
    Real.log_lt_log ht_pos hlt_r
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log (2 : ℝ) < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2e
      _ = 1 := Real.log_exp 1
  have hpos : (0 : ℝ) < ((Nat.log 2 t + 1 : ℕ) : ℝ) := by positivity
  calc Real.log (t : ℝ)
      < ((Nat.log 2 t + 1 : ℕ) : ℝ) * Real.log 2 := hlog
    _ < ((Nat.log 2 t + 1 : ℕ) : ℝ) * 1 := mul_lt_mul_of_pos_left hlog2 hpos
    _ = ((Nat.log 2 t + 1 : ℕ) : ℝ) := mul_one _

private lemma log_log_le_three_mul_natLog {n : ℕ} (hn : 16 ≤ n) :
    Real.log (Real.log (n : ℝ)) ≤ 3 * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
  have hlogn_ge4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have hL_ge2 : 2 ≤ Nat.log 2 (Nat.log 2 n) :=
    Nat.le_log_of_pow_le (by omega) (by norm_num; omega)
  have h1 : Real.log (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) := log_lt_natLog_add_one (by omega)
  have h2 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((2 * Nat.log 2 n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_step : Real.log (Real.log (n : ℝ)) < Real.log (((2 * Nat.log 2 n : ℕ) : ℝ)) :=
    Real.log_lt_log hlogn_pos (lt_of_lt_of_le h1 h2)
  have hnatlog2 : Nat.log 2 (2 * Nat.log 2 n) = Nat.log 2 (Nat.log 2 n) + 1 := by
    rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  have h3 : Real.log (((2 * Nat.log 2 n : ℕ) : ℝ)) <
      ((Nat.log 2 (2 * Nat.log 2 n) + 1 : ℕ) : ℝ) :=
    log_lt_natLog_add_one (by omega)
  rw [hnatlog2] at h3
  have h4 : ((Nat.log 2 (Nat.log 2 n) + 1 + 1 : ℕ) : ℝ) ≤
      3 * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    have : Nat.log 2 (Nat.log 2 n) + 1 + 1 ≤ 3 * Nat.log 2 (Nat.log 2 n) := by omega
    exact_mod_cast this
  linarith

end OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1.H1 := by
  intro h2 m hm
  obtain ⟨N, hN⟩ := h2 (3 * m) (by omega)
  refine ⟨max N 16, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left N 16) hn
  have hn16 : 16 ≤ n := le_trans (le_max_right N 16) hn
  have hfilt_eq :
      (n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n) =
      (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n) := by
    ext k
    simp only [Finset.mem_filter, ArithmeticFunction.sigma_apply, pow_one]
    constructor
    · rintro ⟨hkd, hksq, hkeq⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        interval_cases k
        · simp at hkeq; omega
        · simp at hkeq; omega
      exact ⟨hkd, hk2, hksq, hkeq⟩
    · rintro ⟨hkd, _, hksq, hkeq⟩
      exact ⟨hkd, hksq, hkeq⟩
  rw [hfilt_eq]
  set c : ℕ := (n.divisors.filter fun k => 2 ≤ k ∧ k ≤ Nat.sqrt n ∧ k * ∑ d ∈ k.divisors, d = n).card
  set L : ℕ := Nat.log 2 (Nat.log 2 n)
  have hpow_nat : c ^ (3 * m * L) ≤ n := hN n hnN
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h16e : Real.exp 1 < (16 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hne : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le h16e (by exact_mod_cast hn16)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) hne
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < (m : ℝ) * Real.log (Real.log (n : ℝ)) := mul_pos hm_pos hll_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  by_cases hc0 : c = 0
  · rw [hc0, Nat.cast_zero]
    exact (Real.rpow_pos_of_pos hn_pos _).le
  · have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (by omega : 1 ≤ c)
    have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith
    have hexp_le : (m : ℝ) * Real.log (Real.log (n : ℝ)) ≤ ((3 * m * L : ℕ) : ℝ) := by
      have hll := OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1.log_log_le_three_mul_natLog hn16
      have h1 : (m : ℝ) * Real.log (Real.log (n : ℝ)) ≤ (m : ℝ) * (3 * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hll hm_pos.le
      push_cast
      linarith
    have hpow_r : (c : ℝ) ^ ((m : ℝ) * Real.log (Real.log (n : ℝ))) ≤ (n : ℝ) := by
      calc (c : ℝ) ^ ((m : ℝ) * Real.log (Real.log (n : ℝ)))
          ≤ (c : ℝ) ^ (((3 * m * L : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hc_ge1 hexp_le
        _ = ((c ^ (3 * m * L) : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
        _ ≤ (n : ℝ) := by exact_mod_cast hpow_nat
    have hinv_pos : 0 < 1 / ((m : ℝ) * Real.log (Real.log (n : ℝ))) := by positivity
    calc (c : ℝ)
        = ((c : ℝ) ^ ((m : ℝ) * Real.log (Real.log (n : ℝ)))) ^
            (1 / ((m : ℝ) * Real.log (Real.log (n : ℝ)))) := by
          rw [← Real.rpow_mul hc_pos.le, mul_one_div_cancel hden_pos.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ (1 / ((m : ℝ) * Real.log (Real.log (n : ℝ)))) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hpow_r hinv_pos.le
