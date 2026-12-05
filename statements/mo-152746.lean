/-
Joseph O'Rourke, "Reversing shortest paths among unit disks":
https://mathoverflow.net/questions/152746/reversing-shortest-paths-among-unit-disks

Q1 asks whether all shortest paths outside the open disks in a hexagonal penny
packing are monotone in the direction from their start to their end.
Q2 asks the same for regular lattices of disk centers. A negative answer for
the hexagonal packing also answers Q2. This statement says that there are two
points for which a finite-length shortest path exists, and that every shortest
path between them reverses direction.
-/
import Mathlib

namespace OMA.S_mo_152746

open scoped ENNReal

noncomputable section

abbrev Point := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Point :=
  WithLp.toLp 2 ![x, y]

/-- Centers have unit-disk spacing in the triangular lattice. -/
def center (i j : ℤ) : Point :=
  point (2*(i : ℝ)+(j : ℝ)) (Real.sqrt 3*(j : ℝ))

/-- Boundaries of the open obstacles belong to the space of permissible points. -/
def Free (x : Point) : Prop :=
  ∀ i j : ℤ, 1 ≤ dist x (center i j)

def interval : Set ℝ := Set.Icc 0 1

def AllowedPath (a b : Point) (f : ℝ → Point) : Prop :=
  ContinuousOn f interval ∧ f 0 = a ∧ f 1 = b ∧
    ∀ t ∈ interval, Free (f t)

/-- Euclidean curve length, defined as total metric variation. -/
def pathLength (f : ℝ → Point) : ℝ≥0∞ :=
  eVariationOn f interval

def Shortest (a b : Point) (f : ℝ → Point) : Prop :=
  AllowedPath a b f ∧ pathLength f < ∞ ∧
    ∀ g, AllowedPath a b g → pathLength f ≤ pathLength g

/-- The unnormalized scalar projection onto the oriented line from a to b. -/
def projection (a b x : Point) : ℝ :=
  (b 0 - a 0) * (x 0 - a 0) + (b 1 - a 1) * (x 1 - a 1)

theorem main :
    ∃ a b : Point, a ≠ b ∧ (∃ f, Shortest a b f) ∧
      ∀ f, Shortest a b f →
        ∃ s ∈ interval, ∃ t ∈ interval, s < t ∧
          projection a b (f t) < projection a b (f s) := by
  sorry

end
end OMA.S_mo_152746
