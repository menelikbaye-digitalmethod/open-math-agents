import Mathlib

/-!
# Zorn's lemma

The question asks for a proof without Zorn's lemma that two points of a continuum lie in an irreducible
subcontinuum. Formalized here: the principle the usual proof uses: Zorn's lemma for partial orders, if
every chain has an upper bound there is a maximal element.

Source: https://mathoverflow.net/questions/436781
-/

namespace OMA.S_mo_436781

theorem main : ∀ (α : Type) [PartialOrder α], (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m := by
  sorry

end OMA.S_mo_436781
