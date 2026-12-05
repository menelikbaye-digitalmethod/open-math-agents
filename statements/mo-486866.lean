import Mathlib

/-!
# Cancellation for products of unary algebraic structures

Source: https://mathoverflow.net/questions/486866
Credit: @jaredwilder

READING CHOICES:
- The source asks for a counterexample to cancellation in algebraic structures outside finite groups and vector spaces.
- We formalize the explicit finite unary-algebra counterexample supplied in the MathOverflow answer.
- A unary algebra is represented by its carrier and unary operation. Isomorphism means an equivalence commuting with the operation.
- Product algebras have componentwise unary operation.
- Both structures in the counterexample use the two-element carrier Bool; one operation is identity and the other exchanges the two elements.
- The existential conclusion is non-cancellation, not a classification of all algebraic theories.
-/
namespace OMA.S_mo_486866

def UnaryIsomorphic {α β : Type} (f : α → α) (g : β → β) : Prop :=
  ∃ e : α ≃ β, ∀ x, e (f x) = g (e x)

def UnaryProduct {α β : Type} (f : α → α) (g : β → β) : α × β → α × β :=
  fun x => (f x.1, g x.2)

/-- Non-cancellation in finite unary algebras: two non-isomorphic two-point
algebras become isomorphic after taking a product with one of them. -/
theorem main :
    ∃ (f g : Bool → Bool),
      UnaryIsomorphic (UnaryProduct f g) (UnaryProduct g g) ∧
      ¬ UnaryIsomorphic f g := by
  sorry

end OMA.S_mo_486866
