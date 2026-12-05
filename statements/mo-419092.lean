import Mathlib

namespace OMA.S_mo_419092

/-- MathOverflow 419092 gives a bijection from the rationals to the naturals as a
counterexample to the implication from Baire class 1 to a point of continuity on
every nonempty closed set. As in the question, Baire class 1 means that each open
preimage is Fσ, or equivalently that its complement is Gδ. -/
theorem main :
    ∃ (X Y : Type) (mX : MetricSpace X) (mY : MetricSpace Y),
      letI := mX
      letI := mY
      TopologicalSpace.SeparableSpace X ∧ TopologicalSpace.SeparableSpace Y ∧
        ∃ f : X → Y, (∀ U : Set Y, IsOpen U → IsGδ (f ⁻¹' U)ᶜ) ∧
          ∃ F : Set X, F.Nonempty ∧ IsClosed F ∧
            ∀ x ∈ F, ¬ ContinuousWithinAt f F x := by sorry

end OMA.S_mo_419092
