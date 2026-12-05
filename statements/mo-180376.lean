import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Group.Prod

/-!
# A construction on commutative monoids similar to the semidirect product

Source: https://mathoverflow.net/questions/180376.
Credit: @yhay81

Let `M₁` be a commutative monoid written additively and `M₂` a commutative monoid written
multiplicatively, and let `M₂` act on `M₁` by monoid endomorphisms (a monoid homomorphism
`M₂ → End(M₁)`; in Mathlib this is `DistribMulAction M₂ M₁`). The question states that
`(m₁, m₂) ⊙ (m₁', m₂') := (m₂' • m₁ + m₂ • m₁', m₂ * m₂')` defines a commutative monoid structure
on `M₁ × M₂` with identity `(0, 1)`. A comment doubts that the operation is commutative; the
asker replies that it is, because both monoids are commutative.

Stated here: that claim, i.e. `⊙` is associative and commutative and `(0, 1)` is a two-sided
identity.

Not stated here: the actual question (whether this construction has been studied, what is known
about it, and its name; a comment identifies it as a special case of the two-sided semidirect
product of Rhodes and Tilson).
-/

namespace OMA.S_mo_180376

/-- The operation `(m₁, m₂) ⊙ (m₁', m₂') = (m₂' • m₁ + m₂ • m₁', m₂ * m₂')`. -/
def op {M₁ M₂ : Type*} [AddCommMonoid M₁] [CommMonoid M₂] [DistribMulAction M₂ M₁]
    (a b : M₁ × M₂) : M₁ × M₂ :=
  (b.2 • a.1 + a.2 • b.1, a.2 * b.2)

/-- `⊙` is associative and commutative, with two-sided identity `(0, 1)`. -/
theorem main :
    ∀ (M₁ M₂ : Type) [AddCommMonoid M₁] [CommMonoid M₂] [DistribMulAction M₂ M₁],
      (∀ a b c : M₁ × M₂, op (op a b) c = op a (op b c)) ∧
      (∀ a b : M₁ × M₂, op a b = op b a) ∧
      (∀ a : M₁ × M₂, op ((0 : M₁), (1 : M₂)) a = a ∧ op a ((0 : M₁), (1 : M₂)) = a) := by
  sorry

end OMA.S_mo_180376
