import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1

-- Credit: @sntntHb

theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R1.H1 := by
  intro r d
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨h, k, hk⟩ => ⟨k, ?_⟩⟩
  · have hr : r = (z * d - 1 : ℤ) / (d : ℤ) := by
      rw [eq_div_iff (by positivity)]; push_cast; field_simp at hz; linarith
    have hc : (z * d - 1 : ℤ).natAbs.Coprime (d : ℤ).natAbs := by
      simpa [Int.gcd_eq_natAbs] using Int.isCoprime_iff_gcd_eq_one.1
        (show IsCoprime (z * d - 1 : ℤ) d from ⟨-1, z, by ring⟩)
    have h1 := Rat.den_div_eq_of_coprime (by exact_mod_cast d.pos) hc
    have h2 := Rat.num_div_eq_of_coprime (by exact_mod_cast d.pos) hc
    rw [← hr] at h1 h2
    exact ⟨by exact_mod_cast h1, z, by rw [h1, h2]; ring⟩
  · have : (r.num : ℚ) + 1 = d * k := by exact_mod_cast h ▸ hk
    rw [← r.num_div_den, h]; field_simp; linarith
