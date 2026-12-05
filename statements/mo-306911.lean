import Mathlib

/-!
# Identification of ultrafilters with measures

Source: https://mathoverflow.net/questions/306911
Credit: @marcusbuffett
-/

namespace OMA.S_mo_306911

open scoped BigOperators

/-- The two-valued finitely additive probability attached to an ultrafilter. -/
noncomputable def probability {X : Type*} (u : Ultrafilter X) (s : Set X) : ℕ :=
  by classical exact if s ∈ u then 1 else 0

/-- The powerset probabilities recover ultrafilters. They can be read
unambiguously from their Stone–Čech points exactly for a discrete topology. -/
theorem main : ∀ (X : Type*) [TopologicalSpace X],
    Function.Injective (probability : Ultrafilter X → Set X → ℕ) ∧
    (∀ (u : Ultrafilter X), probability u ∅ = 0 ∧ probability u Set.univ = 1 ∧
      ∀ s t : Set X, Disjoint s t →
        probability u (s ∪ t) = probability u s + probability u t) ∧
    (Function.Injective (Ultrafilter.extend (stoneCechUnit : X → StoneCech X)) ↔
      DiscreteTopology X) := by
  sorry

end OMA.S_mo_306911
