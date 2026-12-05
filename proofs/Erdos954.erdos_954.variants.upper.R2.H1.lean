import OMAReductions.R_Erdos954_erdos_954_variants_upper_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos954_erdos_954_variants_upper_R2.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hcore (m + 1) (Nat.succ_pos m)] with x hb
  have hk0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkε : 1 < ((m : ℝ) + 1) * ε := by
    have := (div_lt_iff₀ hk0).mp hm
    linarith
  have hb' : ((m : ℝ) + 1) * (Erdos954.solutionCount x : ℝ) ≤ ((m : ℝ) + 1 + 1) * x := by
    exact_mod_cast hb
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have h1 : ((m : ℝ) + 1) * (Erdos954.solutionCount x : ℝ) ≤ ((m : ℝ) + 1) * ((1 + ε) * x) := by
    nlinarith
  exact le_of_mul_le_mul_left h1 hk0
