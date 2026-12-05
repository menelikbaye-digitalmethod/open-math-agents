import Mathlib

/-! # Non-compact dynamical systems
https://mathoverflow.net/questions/361313

For a semigroup acting by continuous maps, characterize compactness of the pointwise enveloping semigroup; in particular, in the presence of a dense orbit it forces compactness of the phase space.
-/
namespace OMA.S_mo_361313

theorem main : ∀ (G X : Type*) [Semigroup G] [TopologicalSpace X] [T2Space X],
    ∀ (a : G → X → X), (∀ g, Continuous (a g)) →
    (∀ g h, a (g*h) = a g ∘ a h) →
    let E := closure (Set.range a)
    (∀ p ∈ E, ∀ q ∈ E, p ∘ q ∈ E) ∧
    (∀ q ∈ E, Continuous (fun p : X → X => p ∘ q)) ∧
    (IsCompact E ↔ ∀ x, IsCompact (closure (Set.range (fun g => a g x)))) ∧
    ((∃ x, DenseRange (fun g => a g x)) → (IsCompact E ↔ IsCompact (Set.univ : Set X))) := by sorry
end OMA.S_mo_361313
