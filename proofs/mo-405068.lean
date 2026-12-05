import OMAStatements.S_mo_405068

theorem OMA.solution : type_of% @OMA.S_mo_405068.main := by
  intro p m _ f g hf
  obtain ⟨u, rfl⟩ : IsUnit f := MvPowerSeries.isUnit_iff_constantCoeff.mpr hf
  refine ⟨g * ↑u⁻¹, ?_, ?_⟩
  · dsimp only
    rw [mul_assoc, Units.inv_mul, mul_one]
  · intro q hq
    calc q = q * ↑u * ↑u⁻¹ := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ = g * ↑u⁻¹ := by rw [hq]
