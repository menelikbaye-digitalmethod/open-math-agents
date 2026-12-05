import Mathlib

/-!
# The irrational torus admits no orbifold chart

Source: https://mathoverflow.net/questions/328181

The D-topology of a Euclidean quotient with its quotient diffeology is the
ordinary quotient topology. A finite linear group quotient is a quotient map
with finite fibers. There is no homeomorphism from any nonempty open set in
the irrational torus to a subset of any such quotient, which rules out a
local diffeomorphism as well.
-/

namespace OMA.S_mo_328181

open Set Topology

def periods (α : ℝ) : AddSubgroup ℝ := AddSubgroup.closure {α, 1}

abbrev Torus (α : ℝ) := ℝ ⧸ periods α

theorem main : ∀ (α : ℝ), Irrational α →
    ∀ (n : ℕ) (X : Type) [TopologicalSpace X]
      (q : EuclideanSpace ℝ (Fin n) → X), IsQuotientMap q →
      (∀ x : X, (q ⁻¹' {x}).Finite) →
      ∀ (U : Set (Torus α)), IsOpen U → U.Nonempty →
        ∀ V : Set X, ¬ Nonempty (U ≃ₜ V) := by
  sorry

end OMA.S_mo_328181
