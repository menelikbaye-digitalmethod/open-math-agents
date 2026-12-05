import Mathlib.Topology.MetricSpace.GromovHausdorff

open GromovHausdorff

namespace OMA.S_mo_161529

/-- A complete second-countable metric model of the isometry classes of
nonempty compact metric spaces, with exactly the Gromov–Hausdorff distance. -/
theorem main :
    ∃ (Y : Type) (mY : MetricSpace Y),
      letI : MetricSpace Y := mY
      CompleteSpace Y ∧ SecondCountableTopology Y ∧
      ∃ classify : ∀ (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X], Y,
        (∀ y : Y, ∃ (X : Type) (mX : MetricSpace X) (cX : @CompactSpace X mX.toUniformSpace.toTopologicalSpace)
            (nX : Nonempty X), @classify X mX cX nX = y) ∧
        (∀ (X Z : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
            [MetricSpace Z] [CompactSpace Z] [Nonempty Z],
          dist (classify X) (classify Z) = ghDist X Z ∧
          (classify X = classify Z ↔ Nonempty (X ≃ᵢ Z))) := by
  sorry

end OMA.S_mo_161529
