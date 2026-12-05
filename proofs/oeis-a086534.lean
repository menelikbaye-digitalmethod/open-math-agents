import OMAStatements.S_oeis_a086534

-- Dirichlet in ZMod (2^n*3^n) for the CRT preimage of the unit (1, -1): p = 1 mod 2^n and p = -1 mod 3^n.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a086534.main) := fun h =>
  Set.Ici_infinite 1 (h.subset fun n hn => by
    have ⟨p, _, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_eq_mod (a := (ZMod.chineseRemainder (Nat.Coprime.pow (k := 2) (l := 3) n n rfl)).symm (1, -1)) (by simp [Prod.isUnit_iff]) 0
    refine ⟨hn, p, hp, ⟨2, ?_⟩, 3, ?_⟩ <;> simp_all [← ZMod.natCast_eq_zero_iff, hp.one_le, RingEquiv.eq_symm_apply, Prod.ext_iff])
