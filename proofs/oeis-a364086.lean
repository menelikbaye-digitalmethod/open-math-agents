import OMAStatements.S_oeis_a364086

-- If ord 2 = 2k then 2k divides phi(2k+1) < 2k+1, so phi(2k+1) = 2k and 2k+1 is prime.
open OMA.S_oeis_a364086 in
theorem OMA.solution : type_of% @OMA.S_oeis_a364086.main := fun k => by
  unfold A002326 HasPrimitiveRoot2
  rw [Nat.add_sub_cancel]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  have h4 : orderOf (2 : ZMod (2 * k + 1)) ∣ (2 * k + 1).totient := by
    simpa only [← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using
      orderOf_dvd_of_pow_eq_one (ZMod.pow_totient (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.2 ⟨k, rfl⟩)))
  rw [h] at h4
  have h5 := Nat.totient_pos.2 (by omega : 0 < 2 * k + 1)
  have := Nat.pos_of_dvd_of_pos h4 h5
  have := Nat.le_of_dvd h5 h4
  have := Nat.totient_lt (2 * k + 1) (by omega)
  exact (Nat.totient_eq_iff_prime (by omega)).1 (by omega)
