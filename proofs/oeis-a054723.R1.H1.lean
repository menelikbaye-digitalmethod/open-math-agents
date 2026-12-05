import OMAReductions.R_oeis_a054723_R1

theorem OMA.solution : OMA.R_oeis_a054723_R1.H1 := by
  intro p hp _
  have := Fact.mk hp
  simp [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero]
  refine ⟨fun h => ?_, fun h => by_contra fun hq => ?_⟩
  · have := Fact.mk h
    convert (ZMod.euler_criterion (2*p+1) (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega))).1 ((ZMod.exists_sq_eq_two_iff (by omega)).2 (Or.inr (by omega))) using 2
    omega
  · have hr := Nat.minFac_prime (show 2*p+1 ≠ 1 by omega)
    have := Fact.mk hr
    have h2 := congrArg (ZMod.castHom (Nat.minFac_dvd _) (ZMod (2*p+1).minFac)) h
    simp [-ZMod.castHom_apply, map_ofNat] at h2
    nlinarith [Nat.minFac_sq_le_self (by omega) hq, hr.two_le, Nat.sub_add_cancel hr.one_le, Nat.le_of_dvd (by simp [hr.one_lt]) (orderOf_eq_prime h2 (fun h => one_ne_zero (by linear_combination h)) ▸ ZMod.orderOf_dvd_card_sub_one (by rintro h; simp [h, hp.ne_zero] at h2))]
