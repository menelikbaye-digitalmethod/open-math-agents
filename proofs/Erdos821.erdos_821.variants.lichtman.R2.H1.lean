import OMAReductions.R_Erdos821_erdos_821_variants_lichtman_R2

/-!
Taking positive roots transfers the natural-power bound to the real exponent a / b.
-/

-- Credit: @deetilya
theorem OMA.solution : OMA.R_Erdos821_erdos_821_variants_lichtman_R2.H1 := by
  rintro ⟨a, b, hb, hab, hinf⟩
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  refine ⟨(a : ℝ) / b, (lt_div_iff₀ hbR).2 ?_, hinf.mono ?_⟩
  · have habR : (71568 : ℝ) * b < 100000 * a := by exact_mod_cast hab
    linarith
  · intro n hn
    have hpow : (n : ℝ) ^ (a : ℝ) < (Erdos821.g n : ℝ) ^ (b : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      exact_mod_cast (show n ^ a < Erdos821.g n ^ b from hn)
    have hroot := Real.rpow_lt_rpow (by positivity) hpow (one_div_pos.mpr hbR)
    simpa only [Set.mem_ofPred_eq, ← Real.rpow_mul (Nat.cast_nonneg n),
      ← Real.rpow_mul (Nat.cast_nonneg (Erdos821.g n)), mul_one_div, div_self hbR.ne',
      Real.rpow_one] using hroot
