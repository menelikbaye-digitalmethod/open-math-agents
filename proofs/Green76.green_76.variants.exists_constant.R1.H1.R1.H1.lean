import OMAReductions.R_Green76_green_76_variants_exists_constant_R1_H1_R1

-- Credit: @DTitovAI

/-!
The natural cardinality inequality gives a uniform real factor by dividing
by the positive denominator `m + 1`.
-/

theorem OMA.solution : OMA.R_Green76_green_76_variants_exists_constant_R1_H1_R1.H1 := by
  intro h
  obtain ⟨m, k, hm⟩ := h
  have hden : 0 < (m : ℝ) + 1 := by positivity
  refine ⟨(m : ℝ) / ((m : ℝ) + 1), (div_lt_one hden).2 (by linarith), k, ?_⟩
  intro A
  obtain ⟨A', hcard, hhits⟩ := hm A
  refine ⟨A', ?_, hhits⟩
  have hcardReal : ((m : ℝ) + 1) * (A'.card : ℝ) ≤ (m : ℝ) * (A.card : ℝ) := by
    exact_mod_cast hcard
  calc
    (A'.card : ℝ) ≤ ((m : ℝ) * (A.card : ℝ)) / ((m : ℝ) + 1) :=
      (le_div_iff₀ hden).2 (by simpa only [mul_comm (A'.card : ℝ)] using hcardReal)
    _ = ((m : ℝ) / ((m : ℝ) + 1)) * (A.card : ℝ) := by ring
