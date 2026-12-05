import Mathlib

/-!
# Does every group of order bigger than 2 have a non-trivial automorphism?

Source: https://mathoverflow.net/questions/80134
Credit: @yhay81

The question recalls the argument that every group with more than two elements has a non-trivial
automorphism: a non-abelian group has a non-trivial inner automorphism; an abelian group of
exponent bigger than `2` has inversion; and an abelian group of exponent `2` with more than two
elements is a vector space of dimension at least `2` over the field with two elements, where
swapping two basis vectors gives an automorphism. It notes that "this is fine in ZFC", and asks
whether the conclusion can fail without the axiom of choice.

Stated here: the ZFC statement, in Lean's classical foundations (which include choice). "Order
bigger than `2`" is expressed as having three distinct elements, so infinite groups are included.

Not stated here: the questions about models of ZF without choice (vector spaces with zero dual
space, or whose only automorphisms are scalars).
-/

namespace OMA.S_mo_80134

/-- Every group with at least three elements has an automorphism other than the identity. -/
theorem main :
    ∀ (G : Type) [Group G], (∃ a b c : G, a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      ∃ φ : G ≃* G, φ ≠ MulEquiv.refl G := by
  sorry

end OMA.S_mo_80134
