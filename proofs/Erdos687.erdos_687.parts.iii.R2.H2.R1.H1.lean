import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  refine ⟨k, by exact_mod_cast (one_div_pos.mpr hε).trans hk, ?_⟩
  rintro (_ | x) B h
  · simp
  · suffices (x.succ : ℝ) ^ (k + 1) ≤ (B : ℝ) ^ k by exact_mod_cast this
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h k)
    rw [← Real.rpow_natCast (x.succ : ℝ) (k + 1), ← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast Nat.le_add_left 1 x
    · push_cast
      nlinarith [(div_lt_iff₀ hε).mp hk]
