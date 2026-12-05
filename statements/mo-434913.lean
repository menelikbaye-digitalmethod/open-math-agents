import Mathlib

/-!
# Zorn's lemma

The question asks whether Tychonoff's theorem implies Zorn's lemma directly. Formalized here: Zorn's lemma
itself, for partial orders: if every chain has an upper bound, there is a maximal element.

Source: https://mathoverflow.net/questions/434913
-/

namespace OMA.S_mo_434913

theorem main : ∀ (α : Type) [PartialOrder α], (∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) → ∃ m : α, IsMax m := by
  sorry

end OMA.S_mo_434913
