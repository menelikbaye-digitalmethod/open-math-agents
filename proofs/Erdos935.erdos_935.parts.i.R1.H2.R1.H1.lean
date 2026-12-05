import OMAReductions.R_Erdos935_erdos_935_parts_i_R1_H2_R1
import Mathlib

/-!
# Step `Erdos935.erdos_935.parts.i.R1.H2.R1.H1`

Take `r ≥ 1` with `1/r < ε`. From `P ^ r < n ^ (2r+1)` we get
`P < n ^ ((2r+1)/r) = n ^ (2 + 1/r) ≤ n ^ (2 + ε)` for `n ≥ 1`.
-/

namespace OMAStepErdos935H1

theorem root_lt (P n r : ℕ) (hr : 1 ≤ r) (h : P ^ r < n ^ (2 * r + 1)) :
    (P : ℝ) < (n : ℝ) ^ (2 + 1 / (r : ℝ)) := by
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hP : (P : ℝ) = ((P : ℝ) ^ r) ^ ((1 : ℝ) / (r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hr0,
      Real.rpow_one]
  have hn : (n : ℝ) ^ (2 + 1 / (r : ℝ)) = ((n : ℝ) ^ (2 * r + 1)) ^ ((1 : ℝ) / (r : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    field_simp
  rw [hP, hn]
  apply Real.rpow_lt_rpow (by positivity) (by exact_mod_cast h) (by positivity)

end OMAStepErdos935H1

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R1_H2_R1.H1 := by
  intro h ε hε ℓ hℓ
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h (m0 + 1) (by omega) ℓ hℓ
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun n hn => ?_⟩
  have hlt := OMAStepErdos935H1.root_lt _ n (m0 + 1) (by omega) (hN n (le_of_max_le_left hn))
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hm : (0 : ℝ) < ((m0 + 1 : ℕ) : ℝ) := by positivity
  have hle : (2 : ℝ) + 1 / ((m0 + 1 : ℕ) : ℝ) ≤ 2 + ε := by
    have : 1 / ((m0 + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ hm]
      rw [div_lt_iff₀ hε] at hm0
      push_cast
      nlinarith
    linarith
  exact lt_of_lt_of_le hlt (Real.rpow_le_rpow_of_exponent_le hn1 hle)
