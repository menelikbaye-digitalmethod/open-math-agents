import Mathlib

/-!
# The converse De Morgan law `¬(φ ∧ ψ) → ¬φ ∨ ¬ψ` fails intuitionistically

Source: https://mathoverflow.net/questions/34741
Credit: @yhay81

The question works in a topos and observes that complements of subobjects only satisfy
`(X ∖ U) ∪ (X ∖ V) ⊆ X ∖ (U ∩ V)`, explaining: in intuitionistic logic we only have
`(¬φ ∨ ¬ψ) → ¬(φ ∧ ψ)`, and the converse does not hold in general. It then asks how to obtain
an honest topology from a family of closed subobjects.

The claim that the converse `¬(φ ∧ ψ) → (¬φ ∨ ¬ψ)` does not hold intuitionistically is stated
here, through the algebraic semantics of intuitionistic propositional logic: a formula is
intuitionistically provable iff it evaluates to `⊤` in every Heyting algebra (soundness and
completeness for Heyting algebras; subobject lattices in a topos are Heyting algebras). So the
claim says that `(φ ⊓ ψ)ᶜ ⇨ φᶜ ⊔ ψᶜ` is not `⊤` in every Heyting algebra, where `ᶜ` is the
Heyting complement `a ⇨ ⊥`.

Not stated here: the question about constructing a topology from closed subobjects.
-/

namespace OMA.S_mo_34741

/-- `¬(φ ∧ ψ) → ¬φ ∨ ¬ψ` is not valid in every Heyting algebra. -/
theorem main :
    ¬ ∀ (H : Type) [HeytingAlgebra H] (a b : H), (a ⊓ b)ᶜ ⇨ aᶜ ⊔ bᶜ = ⊤ := by
  sorry

end OMA.S_mo_34741
