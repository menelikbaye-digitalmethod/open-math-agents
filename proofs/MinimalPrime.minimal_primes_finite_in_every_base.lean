import FormalConjectures.Wikipedia.MinimalPrime

/-! Apply finite-antichain finiteness directly to the digit-sublist relation.
The original proof was submitted by @harshshah1618. -/
theorem OMA.solution : type_of% @MinimalPrime.minimal_primes_finite_in_every_base := by
  intro b
  refine IsAntichain.finite_of_partiallyWellOrderedOn (r := InvImage (List.SublistForall₂ Eq) (Nat.digits b)) ?_ fun f =>
    (Finset.range b).partiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ Eq
      (fun i => ⟨Nat.digits b (f i), fun d hd => Finset.mem_range.mpr (Nat.digits_lt_base (f i).2.1 hd)⟩)
  intro p hp q hq ne h
  exact hq.2.2 ⟨p, hp.2.1, ne, by simpa [InvImage, List.sublistForall₂_iff] using h⟩
