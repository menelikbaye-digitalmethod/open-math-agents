import OMAStatements.S_oeis_a182151

open OMA.S_oeis_a182151

theorem OMA.solution : type_of% @OMA.S_oeis_a182151.main := by
  rintro C ⟨hC1, -, hferm⟩ h31
  have : NeZero C := ⟨by omega⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective h31 (ZMod.unitOfCoprime 3 (by norm_num))
  have hmod := (hferm _ (ZMod.val_coe_unit_coprime u)).of_dvd h31
  rw [← ZMod.natCast_eq_natCast_iff] at hmod
  push_cast at hmod
  rw [show (((u : ZMod C).val : ℕ) : ZMod 31) = 3 by
    rw [ZMod.natCast_val]; simpa [ZMod.unitsMap] using congrArg Units.val hu] at hmod
  have := orderOf_dvd_of_pow_eq_one hmod
  rw [show orderOf (3 : ZMod 31) = 30 from (orderOf_eq_iff (by norm_num)).2 ⟨by decide, by decide⟩] at this
  obtain ⟨m, rfl⟩ := h31
  obtain ⟨k, hk⟩ := this
  exact ⟨m / 90, by omega⟩
