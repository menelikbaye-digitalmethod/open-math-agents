import OMAReductions.R_mse_1838931_R2

-- Credit: @4399-png

theorem OMA.solution : OMA.R_mse_1838931_R2.H1 := by
  rintro p hp hp7 ⟨q, hq, hqp, hdiv⟩
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨q, p - 5, hq, hqp, by omega, by omega, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff q (p - 5).factorial p).mp
  have hq0 : (24 : ZMod p) * q + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff (24 * q + 1) p).2 hdiv
  have h24 : (24 : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hq0
  have hsub : ((p - 5 : ℕ) : ZMod p) = -5 := by
    simp [Nat.cast_sub (by omega : 5 ≤ p)]
  -- The last four factors in Wilson's product are -4, -3, -2, -1.
  have hw := ZMod.wilsons_lemma p
  rw [show p - 1 = (p - 5) + 1 + 1 + 1 + 1 by omega] at hw
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, hsub] at hw
  apply mul_left_cancel₀ h24
  linear_combination hq0 - hw
