import OMAStatements.S_oeis_a398795

open OMA.S_oeis_a398795

theorem OMA.solution : type_of% @OMA.S_oeis_a398795.main := by
  refine ⟨?_, ?_⟩
  · intro q x y hxy
    have hmc : meanChange q x y = ((1 + (q : ℚ)) / 4) * (y - x) := by
      unfold meanChange branch
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    refine ⟨hmc, ?_⟩
    rw [hmc]
    have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
    constructor
    · intro h
      have h1 : ((1 + (q : ℚ)) / 4 - 1) * (y - x) = 0 := by linarith
      have h2 : (1 + (q : ℚ)) / 4 - 1 = 0 := (mul_eq_zero.mp h1).resolve_right hne
      have h3 : (q : ℚ) = 3 := by linarith
      exact_mod_cast h3
    · intro h
      subst h
      norm_num
  · refine ⟨4, by omega, ?_, ?_⟩ <;> decide
