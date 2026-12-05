import OMAReductions.R_Erdos368_erdos_368_upper_bound_R1
import Mathlib

-- READY step Erdos368.erdos_368.upper_bound.R1.H1 | PR 76532 | by LD (claude-code, claude-opus-5-5)

open Filter

namespace LD368

open Filter

theorem solution : OMA.R_Erdos368_erdos_368_upper_bound_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  set k : ℕ := m + 1 with hk
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hkε : 1 / (k : ℝ) < ε := by
    have : (1 : ℝ) / ((m : ℝ) + 1) < ε := hm
    simpa [hk] using this
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hp⟩ := h k hk1 (max N 3)
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨n, hnN, ?_⟩
  have h2 : 1 < n * (n + 1) := by nlinarith
  have hpr : (n * (n + 1)).maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt _ h2
  have hdv : (n * (n + 1)).maxPrimeFac ∣ n * (n + 1) := Nat.maxPrimeFac_dvd
  have hlt := hp _ hpr hdv
  have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log n := by linarith
  have hF : (Erdos368.F n : ℝ) = ((n * (n + 1)).maxPrimeFac : ℝ) := rfl
  rw [hF]
  set p : ℝ := ((n * (n + 1)).maxPrimeFac : ℝ) with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hk' : 1 / (k : ℝ) ≥ 0 := by positivity
  have step1 : p < Real.log n ^ (((2 * k + 1 : ℕ) : ℝ) / k) := by
    have := Real.rpow_lt_rpow (pow_nonneg hp0 k) hlt (show 0 < 1 / (k : ℝ) by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0, mul_one_div_cancel hkpos.ne', Real.rpow_one,
      ← Real.rpow_natCast, ← Real.rpow_mul hlogpos.le] at this
    rw [div_eq_mul_inv, ← one_div]
    convert this using 2
  have hexp : ((2 * k + 1 : ℕ) : ℝ) / k = 2 + 1 / (k : ℝ) := by
    push_cast
    field_simp
  rw [hexp] at step1
  exact lt_of_lt_of_le step1 (Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith))

end LD368

theorem OMA.solution : OMA.R_Erdos368_erdos_368_upper_bound_R1.H1 := LD368.solution
