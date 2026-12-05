import Mathlib

/-!
# Completely metrizable vs Baire metric spaces

Source: https://mathoverflow.net/questions/372419
Credit: @artnoage

A metric space is Baire if every countable intersection of dense open subsets is dense.
The question asks whether every Baire metric space admits a complete metric inducing
the same topology.
-/

namespace OMA.S_mo_372419

theorem main :
    ∀ (X : Type) (d : MetricSpace X),
      letI : MetricSpace X := d
      BaireSpace X →
      ∃ D : MetricSpace X,
        D.toUniformSpace.toTopologicalSpace = d.toUniformSpace.toTopologicalSpace ∧
          @CompleteSpace X D.toUniformSpace := by
  sorry

end OMA.S_mo_372419
