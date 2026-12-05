import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R1
import Mathlib

theorem OMA.solution : OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun G _ _ _ hnc => ?_⟩
  have hb := hC G hnc
  set n : ℕ := Fintype.card G with hn
  have hn0 : 0 < n := Fintype.card_pos
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn0
  set L : ℕ := Nat.log 3 n with hL
  have hpowL : 3 ^ L ≤ n := Nat.pow_log_le_self 3 (by omega)
  have hLlog : (L : ℝ) * Real.log 3 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpowL)
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hLn : (L : ℝ) ≤ Real.log n := by nlinarith
  have hb' : (BabaiSeressConjectures.groupDiam G : ℝ) ≤ (L : ℝ) ^ C := by exact_mod_cast hb
  exact hb'.trans (pow_le_pow_left₀ hL0 hLn C)
