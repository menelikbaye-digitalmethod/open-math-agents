import OMAReductions.R_Erdos78_erdos_78_variants_strongly_explicit_R2
import Mathlib

open Filter Real ComplexityTheory

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_strongly_explicit_R2.H1 := by
  rintro ⟨C, hC, adj, hpoly, N, hN⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCpos : (0:ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / (C * Real.log 2), by positivity, adj, hpoly, ?_⟩
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  apply hN n hnN
  have hL : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hceil := Nat.le_ceil (1 / (C * Real.log 2) * Real.log n)
  have h1 : ((Nat.log 2 n : ℕ) : ℝ) ≤ C * (1 / (C * Real.log 2) * Real.log n) := by
    have e : (C : ℝ) * (1 / (C * Real.log 2) * Real.log n) = Real.log n / Real.log 2 := by
      field_simp
    rw [e, le_div_iff₀ hl2]
    exact hL
  have h2 : ((Nat.log 2 n : ℕ) : ℝ) ≤ C * (⌈1 / (C * Real.log 2) * Real.log n⌉₊ : ℝ) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hceil hCpos.le)
  exact_mod_cast h2
