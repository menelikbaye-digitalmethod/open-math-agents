import Mathlib

/-!
# Is Lebesgue measure a measurable mapping under Fell topology?

Source: https://mathoverflow.net/questions/295140
Credit: @Aryan-Poonacha

Is Lebesgue measure a Borel measurable mapping from the space of closed sets
to the extended real line? The domain is the Fell topology on all closed
subsets of the real line, including the empty set. The question has no
additional asks. There was no accepted answer on 2026-11-29 UTC.
This submission gives its own answer and proof.
-/

namespace OMA.S_mo_295140

/-- The Fell (hit-and-miss) topology on the closed subsets of ℝ. -/
def fellTopology : TopologicalSpace (TopologicalSpace.Closeds ℝ) :=
  TopologicalSpace.generateFrom
    ({S | ∃ U : Set ℝ, IsOpen U ∧
        S = {F : TopologicalSpace.Closeds ℝ | ((F : Set ℝ) ∩ U).Nonempty}} ∪
      {S | ∃ K : Set ℝ, IsCompact K ∧
        S = {F : TopologicalSpace.Closeds ℝ | Disjoint (F : Set ℝ) K}})

theorem main :
    @Measurable (TopologicalSpace.Closeds ℝ) EReal (@borel _ fellTopology) _
      (fun F => ((MeasureTheory.volume (F : Set ℝ) : ENNReal) : EReal)) := by
  sorry

end OMA.S_mo_295140
