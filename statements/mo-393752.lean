import Mathlib

/-!
# Meagre sets of bounded operators

Source: https://mathoverflow.net/questions/393752
Credit: @Aryan-Poonacha

‘Is a similar statement true for the $\sigma$-algebra of sets with the Baire property?’
The comparison is between the strong operator topology, meaning pointwise norm
convergence, and the operator norm topology. Use complex Hilbert spaces and
the standard Baire property, namely agreement with an open set off a meagre set.
The final question comparing the meagre ideals themselves is not separately stated.
The question had no accepted answer on 2026-11-29. The answer and proof here
are this submission's own and were not taken from the source.
-/

namespace OMA.S_mo_393752

def strong (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    TopologicalSpace (H →L[ℂ] H) :=
  TopologicalSpace.induced (fun A : H →L[ℂ] H => fun v : H => A v) inferInstance

theorem main : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    {s | @BaireMeasurableSet (H →L[ℂ] H) (strong H) s} ≠
      {s : Set (H →L[ℂ] H) | BaireMeasurableSet s} := by
  sorry

end OMA.S_mo_393752
