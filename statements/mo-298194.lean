import Mathlib

/-!
# A countable set of join generators suffices

Source: https://mathoverflow.net/questions/298194
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

If a countable family of join-irreducibles has supremum top, at least
one corresponding principal filter has probability less than one.
The hypothesis on singletons is used only for the top element.
-/

namespace OMA.S_mo_298194

open MeasureTheory

theorem main : ∀ {L : Type*} [CompleteLattice L] [MeasurableSpace L] (μ : Measure L) [IsProbabilityMeasure μ] (J : Set L) [Countable J] (hSup : sSup J = ⊤) (hTop : μ ({⊤} : Set L) = 0) (hm : ∀ a ∈ J, MeasurableSet (Set.Ici a)),
    ∃ a ∈ J, μ (Set.Ici a) < 1 := by
  sorry

end OMA.S_mo_298194
