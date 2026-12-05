import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R1

theorem OMA.solution : OMA.R_Green68_green_68_variants_f_four_polynomial_R1.H1 := by
  intro h ε hε
  obtain ⟨j0, hj0⟩ := exists_nat_gt (1 / ε)
  let j := max j0 1
  have hj1 : 0 < j := lt_of_lt_of_le (by decide : 0 < 1) (le_max_right j0 1)
  have hε_ge : (1 : ℝ) / (j : ℝ) ≤ ε := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    rw [div_le_iff₀ hj_pos]
    have h1 : 1 < ε * (j0 : ℝ) := by
      have := (div_lt_iff₀ hε).mp hj0
      linarith
    have h2 : (j0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_max_left j0 1
    nlinarith
  obtain ⟨C, hC⟩ := h j hj1
  refine ⟨(C : ℝ), fun p hp => ?_⟩
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hbn : (Green68.maxNoThreeCollinear 4 p : ℝ) ^ j ≤ (C : ℝ) ^ j * (p : ℝ) ^ (2 * j + 1) := by
    exact_mod_cast hC p
  have hpow : (Green68.maxNoThreeCollinear 4 p : ℝ) ^ j ≤
      ((C : ℝ) * (p : ℝ) ^ (2 + 1 / (j : ℝ))) ^ j := by
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (2 + 1 / (j : ℝ))), ← Real.rpow_mul hp_pos.le,
        add_mul, div_mul_cancel₀ _ hj_pos.ne']
    have heq : (2 : ℝ) * (j : ℝ) + 1 = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, Real.rpow_natCast]
    exact hbn
  have hroot : (Green68.maxNoThreeCollinear 4 p : ℝ) ≤ (C : ℝ) * (p : ℝ) ^ (2 + 1 / (j : ℝ)) :=
    le_of_pow_le_pow_left₀ hj1.ne' (by positivity) hpow
  have hexp : (p : ℝ) ^ (2 + 1 / (j : ℝ)) ≤ (p : ℝ) ^ (2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hp_ge1 (by linarith)
  exact hroot.trans (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg C))
