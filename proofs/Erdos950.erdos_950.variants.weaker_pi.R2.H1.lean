import OMAReductions.R_Erdos950_erdos_950_variants_weaker_pi_R2

/-! Given `ε > 0`, pick a natural `j > 1 / ε`. The integer core at `j` gives
`j π(x) < j π(y) + π(x - y)`; dividing by `j` and using `1 / j < ε` gives
`π(x) < π(y) + ε π(x - y)`. -/

open Filter
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_weaker_pi_R2.H1 := by
  intro h ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hjpos : (0 : ℝ) < j := lt_trans (by positivity) hj
  have hj0 : 0 < j := by exact_mod_cast hjpos
  have hinv : 1 < (j : ℝ) * ε := (div_lt_iff₀ hε).mp hj
  filter_upwards [h j hj0] with x ⟨y, hy, hlt⟩
  refine ⟨y, hy, ?_⟩
  have hlt' : (j : ℝ) * (π x : ℝ) < (j : ℝ) * (π y : ℝ) + (π (x - y) : ℝ) := by
    exact_mod_cast hlt
  have hz : (0 : ℝ) ≤ (π (x - y) : ℝ) := by positivity
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc hjpos.le, mul_nonneg (sub_nonneg.2 hinv.le) hz]
