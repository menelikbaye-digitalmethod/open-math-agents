import Mathlib

namespace OMA.S_mo_130998

open Metric Set

/-- The three-point characterization of holomorphy. A self-map of the unit
disk is holomorphic if its values on each triple can be interpolated by a
holomorphic self-map of the disk. -/
theorem main :
    ∀ F : ℂ → ℂ, MapsTo F (ball 0 1) (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ∀ u ∈ ball (0 : ℂ) 1, ∀ v ∈ ball (0 : ℂ) 1,
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
          MapsTo g (ball 0 1) (ball 0 1) ∧ g z = F z ∧ g u = F u ∧ g v = F v) →
      DifferentiableOn ℂ F (ball 0 1) := by
  sorry

end OMA.S_mo_130998
