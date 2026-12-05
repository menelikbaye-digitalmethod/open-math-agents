import OMAStatements.S_oeis_a253238

-- At n = 102^2 only 7^3 works: bound m < 102 and k < 14, then check every m^k by norm_num.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253238.main) := fun h => by
  refine (h 10404 (by decide)).not_ge ((Set.ncard_le_ncard ?_).trans_eq (Set.ncard_singleton 343))
  rintro _ ⟨hq, ⟨m, k, hm, hk, rfl⟩, hp⟩
  have : m < 102 := by nlinarith [Nat.pow_le_pow_right (by omega : 0 < m) hk]
  have : k < 14 := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by linarith [Nat.pow_le_pow_left hm k])
  revert hp
  interval_cases m <;> interval_cases k <;> norm_num
