import Mathlib

/-!
# When is a ring complete with respect to its nilradical?

Source: https://mathoverflow.net/questions/475212
Credit: @zarnab222-dev

For a commutative ring R with nilradical I the question asks when R is complete with respect to I, and gives the
example: if I is finitely generated, there exists N such that I^N = 0 and thus R is complete with respect to I.
This states that example for every commutative ring R: if the nilradical is finitely generated, then some power of
it is zero and R is I-adically complete (Mathlib's IsAdicComplete, meaning Hausdorff and precomplete in the
I-adic topology).
-/

namespace OMA.S_mo_475212

theorem main : ∀ (R : Type) [CommRing R], (nilradical R).FG →
    (∃ N : ℕ, nilradical R ^ N = ⊥) ∧ IsAdicComplete (nilradical R) R := by
  sorry

end OMA.S_mo_475212
