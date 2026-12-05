import Mathlib
/-! # Internal-language criterion for Noetherianity
Source: https://mathoverflow.net/questions/386795

Sentences of Sh(X) have open truth values. Entailment is inclusion and
set-indexed disjunction is union. The criterion is that every entailment
from a sentence to a disjunction already entails a finite subdisjunction.
We express this in the open-truth-value semantics (not just global truth).
-/
namespace OMA.S_mo_386795
universe u
theorem main : ∀ (X : Type u) [TopologicalSpace X],
    TopologicalSpace.NoetherianSpace X ↔
    ∀ (P : TopologicalSpace.Opens X) (ι : Type u)
      (Q : ι → TopologicalSpace.Opens X),
      (P : Set X) ⊆ ⋃ i, (Q i : Set X) →
      ∃ t : Finset ι, (P : Set X) ⊆ ⋃ i ∈ t, (Q i : Set X) := by
  sorry
end OMA.S_mo_386795
