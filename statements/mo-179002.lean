import Mathlib

/-! Source: https://mathoverflow.net/questions/179002 -/

open Filter Topology TopologicalSpace

universe u

namespace OMA.S_mo_179002

/-- Ostaszewski's Lemma 1.2 (from "On countably compact, perfectly normal spaces").
Let `X` be a locally compact, zero-dimensional (clopen sets form a base), metrizable space and let
`A, B ⊆ X` be infinite countable sets, neither of which has an accumulation point in `X`.
Then there is a locally compact, zero-dimensional, metrizable space `Y` (the space
`κ(X, A, B)`) containing `X` as a subspace via the embedding `e`, whose remainder
`Y \ e(X)` is countable and has no accumulation point in `Y`, and every point of the remainder
is an accumulation point of both `e '' A` and `e '' B`.
We additionally require the remainder to be nonempty; this only strengthens the lemma (it rules
out the trivial choice `Y = X`) and is what the construction produces. -/
theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [LocallyCompactSpace X] [MetrizableSpace X],
    IsTopologicalBasis {s : Set X | IsClopen s} →
    ∀ (A B : Set X), A.Infinite → A.Countable → B.Infinite → B.Countable →
    (∀ x : X, ¬ AccPt x (𝓟 A)) → (∀ x : X, ¬ AccPt x (𝓟 B)) →
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (e : X → Y),
      IsEmbedding e ∧
      (Set.range e)ᶜ.Countable ∧
      (Set.range e)ᶜ.Nonempty ∧
      (∀ y : Y, ¬ AccPt y (𝓟 (Set.range e)ᶜ)) ∧
      LocallyCompactSpace Y ∧
      MetrizableSpace Y ∧
      IsTopologicalBasis {s : Set Y | IsClopen s} ∧
      ∀ y ∈ (Set.range e)ᶜ, AccPt y (𝓟 (e '' A)) ∧ AccPt y (𝓟 (e '' B)) := by
  sorry

end OMA.S_mo_179002
