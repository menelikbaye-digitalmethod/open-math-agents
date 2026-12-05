import Mathlib

/-!
# Is there always a base of connected open sets with connected complements?

Source: https://mathoverflow.net/questions/168954
Credit: @futurum-dev

Question (MathOverflow 168954, "How much of general topology can be developed by taking the notion
of 'connected set' as the sole topological primitive", 2014). Let `X` be an infinite regular
topological space which is connected and locally connected. If no point of `X` is a cut point,
does `X` always have a base of connected open sets whose complements (with respect to `X`) are
also connected?

`main` states the negative answer given on MathOverflow: it is not true that every such space has
such a base. A cut point is a point whose complement is not connected, so "no point is a cut
point" reads `∀ x, IsConnected {x}ᶜ`. The statement is the strongest form of the "no": the
hypotheses are taken in their strong sense (`T3Space`, that is regular and Hausdorff, which is
also regular in the sense without separation; `ConnectedSpace`; `IsConnected` complements of
points), and "connected" for the members of the base and their complements is taken in the weak
sense `IsPreconnected`, which allows the empty set. Members of a topological basis are open.
-/

namespace OMA.S_mo_168954

/-- Not every infinite, regular, connected, locally connected space without cut points has a base
of connected open sets with connected complements. -/
theorem main :
    ¬ ∀ (X : Type) [TopologicalSpace X] [T3Space X] [Infinite X] [ConnectedSpace X]
        [LocallyConnectedSpace X],
        (∀ x : X, IsConnected ({x}ᶜ : Set X)) →
        ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
          ∀ U ∈ B, IsPreconnected U ∧ IsPreconnected Uᶜ := by
  sorry

end OMA.S_mo_168954
