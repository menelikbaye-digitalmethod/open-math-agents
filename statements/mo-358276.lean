import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen

namespace OMA.S_mo_358276

open Set

abbrev Point (d : ℕ) := Fin d → ℝ

def openCube (n d : ℕ) : Set (Point d) :=
  univ.pi fun _ => Ioo (0 : ℝ) (n : ℝ)

def isBoundaryLatticePoint (n d : ℕ) (x : Point d) : Prop :=
  ∃ a : Fin d → ℕ, (∀ i, a i ≤ n ∧ x i = (a i : ℝ)) ∧ ∃ i, a i = 0 ∨ a i = n

-- Each affinely independent d-tuple spans one cutting hyperplane.
def uncutInterior (n d : ℕ) : Set (Point d) :=
  {x ∈ openCube n d | ∀ p : Fin d → Point d,
    (∀ i, isBoundaryLatticePoint n d (p i)) → AffineIndependent ℝ p →
    x ∉ affineSpan ℝ (range p)}

-- Each chamber is the interior of one full-dimensional piece of the cube.
noncomputable def regionCount (n d : ℕ) : ℕ :=
  Nat.card (ConnectedComponents (uncutInterior n d))

-- The divisibility assertion for the region count in the question.
theorem main : ∀ n d : ℕ, 1 ≤ n → 1 ≤ d → 2 ^ d ∣ regionCount n d := by
  sorry

end OMA.S_mo_358276
