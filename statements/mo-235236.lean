import Mathlib

namespace OMA.S_mo_235236

abbrev Operators (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H

abbrev strongOperatorTopology (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    TopologicalSpace (Operators H) :=
  TopologicalSpace.induced (fun T : Operators H => fun x : H => T x) inferInstance

noncomputable abbrev weakOperatorTopology (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    TopologicalSpace (Operators H) :=
  TopologicalSpace.induced
    (fun T : Operators H => fun xy : H × H => inner ℂ (T xy.1) xy.2) inferInstance

def basisTest {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ι ℂ H) (J : Set ι) : Set (Operators H) :=
  {T | ∃ j ∈ J, ‖T (e j)‖ < 1}

/-- MathOverflow 235236, Question 1. The union of the strong-open basis tests
over an uncountable proper set of indices is conjectured to be non-Borel for
the weak operator topology. -/
theorem main :
    ∀ (ι H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (e : HilbertBasis ι ℂ H) (J : Set ι), ¬ J.Countable → J ≠ Set.univ →
        @IsOpen (Operators H) (strongOperatorTopology H) (basisTest e J) ∧
          ¬ @MeasurableSet (Operators H) (@borel (Operators H) (weakOperatorTopology H))
            (basisTest e J) := by
  sorry

end OMA.S_mo_235236
