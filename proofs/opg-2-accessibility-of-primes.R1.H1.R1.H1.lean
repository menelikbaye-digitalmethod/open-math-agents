import OMAReductions.R_opg_2_accessibility_of_primes_R1_H1_R1

-- Step H1 of reduction opg-2-accessibility-of-primes.R1.H1.R1 (reductions/opg-2-accessibility-of-primes.R1.H1.R1.lean)
-- Credit: @julianibarz

theorem OMA.solution : OMA.R_opg_2_accessibility_of_primes_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) := lt_trans (by positivity) hk
  have hkNat : 0 < k := by exact_mod_cast hkpos
  have hkε : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  obtain ⟨F, w, hprime, hweight, hhalf⟩ := h k hkNat
  refine ⟨F, w, hprime, hweight, ?_⟩
  intro θ
  let m : ℤ := ⌊θ + 1 / 2⌋
  let x : ℝ := θ - (m : ℝ)
  have hxlo : -(1 / 2 : ℝ) ≤ x := by
    dsimp [x, m]
    linarith only [Int.floor_le (θ + 1 / 2)]
  have hxhi : x ≤ 1 / 2 := by
    dsimp [x, m]
    linarith only [Int.lt_floor_add_one (θ + 1 / 2)]
  have hcos (n : ℕ) :
      Real.cos (2 * Real.pi * (n : ℝ) * θ) =
        Real.cos (2 * Real.pi * (n : ℝ) * |x|) := by
    have harg : 2 * Real.pi * (n : ℝ) * θ =
        2 * Real.pi * (n : ℝ) * x + (((n : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      dsimp [x]
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, Real.cos_neg]
  have hbound := hhalf |x| (abs_nonneg x) (abs_le.mpr ⟨hxlo, hxhi⟩)
  have hsum :
      (∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ)) =
        ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * |x|) := by
    exact Finset.sum_congr rfl fun p _ => congrArg (w p * ·) (hcos (p - 1))
  apply le_of_mul_le_mul_left _ hkpos
  calc
    (k : ℝ) * -ε ≤ -1 := by
      rw [mul_neg, neg_le_neg_iff]
      exact hkε.le
    _ ≤ (k : ℝ) * ∑ p ∈ F, w p * Real.cos (2 * Real.pi * ((p - 1 : ℕ) : ℝ) * θ) := by
      rw [hsum]
      exact hbound
