import OMAStatements.S_mo_224329

/-!
In each case the cyclotomic relation gives `ζ⁻¹` as a polynomial in `ζ`, and an explicit inverse of
`1 + 2 (ζ + ζ⁻¹)` in `ℤ[ζ]` is checked by a polynomial identity modulo that relation.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_224329.main := by
  intro n hn ζ hζ
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · -- n = 3
    have h1 : ζ ^ 3 = 1 := hζ.pow_eq_one
    have hne : ζ ≠ 1 := hζ.ne_one (by norm_num)
    have hΦ : ζ ^ 2 + ζ + 1 = 0 := by
      have h2 : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact h
    have hinv : ζ⁻¹ = -1 - ζ := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination (-1 : ℂ) * hΦ
    refine ⟨-1, ?_⟩
    rw [hinv]
    simp only [map_neg, map_one]
    ring
  · -- n = 4
    have h1 : ζ ^ 4 = 1 := hζ.pow_eq_one
    have hne : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hΦ : ζ ^ 2 + 1 = 0 := by
      have h2 : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact h
    have hinv : ζ⁻¹ = -ζ := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination (-1 : ℂ) * hΦ
    refine ⟨1, ?_⟩
    rw [hinv]
    simp only [map_one]
    ring
  · -- n = 7
    have h1 : ζ ^ 7 = 1 := hζ.pow_eq_one
    have hne : ζ ≠ 1 := hζ.ne_one (by norm_num)
    have hΦ : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
      have h2 : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = 0 := by
        linear_combination h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (sub_eq_zero.mp h) hne
      · exact h
    have hinv : ζ⁻¹ = -(1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5) := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination (-1 : ℂ) * hΦ
    refine ⟨3 - 2 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 5, ?_⟩
    rw [hinv]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    linear_combination (-4 + 4 * ζ - 4 * ζ ^ 2 - 4 * ζ ^ 3 + 4 * ζ ^ 4) * hΦ
  · -- n = 10
    have h1 : ζ ^ 10 = 1 := hζ.pow_eq_one
    have hne5 : ζ ^ 5 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hne2 : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h5 : ζ ^ 5 + 1 = 0 := by
      have h2 : (ζ ^ 5 - 1) * (ζ ^ 5 + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (sub_eq_zero.mp h) hne5
      · exact h
    have hne : ζ + 1 ≠ 0 := by
      intro h
      apply hne2
      linear_combination (ζ - 1) * h
    have hΦ : 1 - ζ + ζ ^ 2 - ζ ^ 3 + ζ ^ 4 = 0 := by
      have h2 : (ζ + 1) * (1 - ζ + ζ ^ 2 - ζ ^ 3 + ζ ^ 4) = 0 := by linear_combination h5
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hne
      · exact h
    have hinv : ζ⁻¹ = 1 - ζ + ζ ^ 2 - ζ ^ 3 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination (-1 : ℂ) * hΦ
    refine ⟨-1 + 2 * X ^ 2 - 2 * X ^ 3, ?_⟩
    rw [hinv]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_neg, map_one]
    linear_combination (-4 - 4 * ζ + 4 * ζ ^ 2) * hΦ
  · -- n = 24
    have h1 : ζ ^ 24 = 1 := hζ.pow_eq_one
    have hne12 : ζ ^ 12 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hne8 : ζ ^ 8 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have h12 : ζ ^ 12 + 1 = 0 := by
      have h2 : (ζ ^ 12 - 1) * (ζ ^ 12 + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd (sub_eq_zero.mp h) hne12
      · exact h
    have hne : ζ ^ 4 + 1 ≠ 0 := by
      intro h
      apply hne8
      linear_combination (ζ ^ 4 - 1) * h
    have hΦ : ζ ^ 8 - ζ ^ 4 + 1 = 0 := by
      have h2 : (ζ ^ 4 + 1) * (ζ ^ 8 - ζ ^ 4 + 1) = 0 := by linear_combination h12
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hne
      · exact h
    have hinv : ζ⁻¹ = ζ ^ 3 - ζ ^ 7 := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination (-1 : ℂ) * hΦ
    refine ⟨-7 - 2 * X + 8 * X ^ 2 - 2 * X ^ 3 + 8 * X ^ 5 - 4 * X ^ 6 - 6 * X ^ 7, ?_⟩
    rw [hinv]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_neg]
    linear_combination (-8 - 16 * ζ + 4 * ζ ^ 2 - 16 * ζ ^ 4 + 8 * ζ ^ 5 + 12 * ζ ^ 6) * hΦ
