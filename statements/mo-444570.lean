import Mathlib

namespace OMA.S_mo_444570

open MeasureTheory

abbrev Plane := ℝ × ℝ

def qdist (c p : Plane) : ℝ := (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2

/-- A closed Euclidean circular disk with radius `r`. -/
def Disk (c : Plane) (r : ℝ) : Set Plane := {p | qdist c p ≤ r ^ 2}

def Lens (c₁ c₂ : Plane) (r₁ r₂ : ℝ) : Set Plane :=
  Disk c₁ r₁ ∩ Disk c₂ r₂

def Feasible (L : Set Plane) : Prop :=
  (-1, 0) ∈ L ∧ (1, 0) ∈ L ∧
    ∃ c₁ c₂ : Plane, ∃ r₁ r₂ : ℝ, 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ L = Lens c₁ c₂ r₁ r₂

/--
Title: Biconvex Lens - an 'oriented' convex container for planar point sets
Source: https://mathoverflow.net/questions/444570

The minimum-area lens requested for arbitrary finite inputs need not exist:
there is no such lens for the input consisting of `(-1,0)` and `(1,0)`.
Here volume is planar Lebesgue measure.
-/
theorem main :
    ¬ ∃ L : Set Plane, Feasible L ∧
      ∀ K : Set Plane, Feasible K → volume L ≤ volume K := by
  sorry

end OMA.S_mo_444570
