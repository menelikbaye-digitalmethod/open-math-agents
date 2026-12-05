import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos1029.erdos_1029.R1.H1.R1.H2.R1.H1: the parameter choice of the symmetric local lemma.
-- With m = D + 1 take x = 1 / (m + 1). Then x (1 - x) ^ D = (1 / m) ((1 + 1 / m) ^ (D + 1))⁻¹, and
-- (1 + 1 / m) ^ m <= exp (1 / m) ^ m = e, so x (1 - x) ^ D >= 1 / (e m) >= p.

namespace OMAStepE1029LLLParameter

theorem lll_parameter (D : ℕ) (p : ℝ) (h : Real.exp 1 * p * ((D : ℝ) + 1) ≤ 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ p ≤ x * (1 - x) ^ D := by
  have hn0 : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  have hn1 : (0 : ℝ) < (D : ℝ) + 1 + 1 := by positivity
  refine ⟨1 / ((D : ℝ) + 1 + 1), by positivity, ?_, ?_⟩
  · rw [div_lt_one hn1]
    linarith
  · have h1 : 1 + 1 / ((D : ℝ) + 1) ≤ Real.exp (1 / ((D : ℝ) + 1)) := by
      have := Real.add_one_le_exp (1 / ((D : ℝ) + 1))
      linarith
    have hkey : ((D + 1 : ℕ) : ℝ) * (1 / ((D : ℝ) + 1)) = 1 := by
      push_cast
      field_simp
    have h2 : (1 + 1 / ((D : ℝ) + 1)) ^ (D + 1) ≤ Real.exp 1 := by
      calc (1 + 1 / ((D : ℝ) + 1)) ^ (D + 1) ≤ Real.exp (1 / ((D : ℝ) + 1)) ^ (D + 1) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp (((D + 1 : ℕ) : ℝ) * (1 / ((D : ℝ) + 1))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by rw [hkey]
    have hA : 0 < (1 + 1 / ((D : ℝ) + 1)) ^ (D + 1) := by positivity
    have hx : 1 / ((D : ℝ) + 1 + 1) * (1 - 1 / ((D : ℝ) + 1 + 1)) ^ D =
        (1 / ((D : ℝ) + 1)) * ((1 + 1 / ((D : ℝ) + 1)) ^ (D + 1))⁻¹ := by
      have e1 : 1 - 1 / ((D : ℝ) + 1 + 1) = ((D : ℝ) + 1) / ((D : ℝ) + 1 + 1) := by
        field_simp
        ring
      have e2 : 1 + 1 / ((D : ℝ) + 1) = ((D : ℝ) + 1 + 1) / ((D : ℝ) + 1) := by
        field_simp
      rw [e1, e2, div_pow, div_pow, inv_div, pow_succ, pow_succ]
      field_simp
    rw [hx]
    have hem : 0 < Real.exp 1 * ((D : ℝ) + 1) := by positivity
    have hp' : p ≤ (1 / ((D : ℝ) + 1)) * (Real.exp 1)⁻¹ := by
      have e3 : (1 / ((D : ℝ) + 1)) * (Real.exp 1)⁻¹ = 1 / (Real.exp 1 * ((D : ℝ) + 1)) := by
        rw [one_div, one_div, mul_inv, mul_comm]
      rw [e3, le_div_iff₀ hem]
      linarith
    exact hp'.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hA h2) (by positivity))

end OMAStepE1029LLLParameter

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R1.H1 :=
  fun D p _ h => OMAStepE1029LLLParameter.lll_parameter D p h
