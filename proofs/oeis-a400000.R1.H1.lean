import OMAReductions.R_oeis_a400000_R1

theorem OMA.solution : OMA.R_oeis_a400000_R1.H1 := by
  intro h a ha ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h a ha m] with n hn
  generalize hS : (∑ k ∈ Finset.range n, a k) = S at hn ⊢
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, div_zero]
    linarith
  · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hpos
    rw [div_le_iff₀ hnR]
    have hcast : ((m : ℝ) + 1) * (S : ℝ) ≤ (3 * ((m : ℝ) + 1) + 1) * (n : ℝ) := by
      exact_mod_cast hn
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hm1] at hm
    have h2 : 1 * (n : ℝ) < ε * ((m : ℝ) + 1) * (n : ℝ) := mul_lt_mul_of_pos_right hm hnR
    have h3 : ((m : ℝ) + 1) * (S : ℝ) ≤ ((m : ℝ) + 1) * ((3 + ε) * (n : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left h3 hm1
