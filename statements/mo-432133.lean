import Mathlib

/-!
# A two-dimensional blocking set has diameter at most two
The question observes that a 1-blocking set in F₂ⁿ gives Cayley diameter
at most n. For n = 2, this checks the assertion explicitly. Every
codimension-one coset is represented by a nonzero linear equation u·x=b;
the conclusion writes every vector as a sum of at most two generators.

Source: https://mathoverflow.net/questions/432133
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_432133

abbrev V := Fin 2 → ZMod 2

theorem main : ∀ A : Finset V,
    (∀ u : V, u ≠ 0 → ∀ b : ZMod 2, ∃ x ∈ A, (∑ i, u i * x i) = b) →
    ∀ v : V, v = 0 ∨ v ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, x+y=v := by sorry

end OMA.S_mo_432133