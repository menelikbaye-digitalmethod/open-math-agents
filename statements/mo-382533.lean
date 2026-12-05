import Mathlib

/-!
# Packing cylinders in a sphere: Phase transition?

Source: https://mathoverflow.net/questions/382533
Credit: @lozeio

O'Rourke conjectures that, at each length from √2 to 2, a parallel bundle
attains the optimal count for all sufficiently small positive radii. The
threshold may depend on the length. The bundle has coplanar centers in the
equatorial plane perpendicular to its axis, as in the source's disk packing.
-/

namespace OMA.S_mo_382533

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A closed right circular cylinder with midpoint `c` and unit axis `u`. -/
def cylinder (length radius : ℝ) (c u : Space) : Set Space :=
  {x | let axial := inner ℝ (x - c) u
       |axial| ≤ length / 2 ∧ ‖(x - c) - axial • u‖ ≤ radius}

/-- All cylinders lie inside the closed unit ball. Boundary contact is allowed. -/
def IsPacking {n : ℕ} (length radius : ℝ) (center axis : Fin n → Space) : Prop :=
  (∀ i, ‖axis i‖ = 1) ∧
  (∀ i, cylinder length radius (center i) (axis i) ⊆ Metric.closedBall 0 1) ∧
  (∀ i j, i ≠ j →
    Disjoint (interior (cylinder length radius (center i) (axis i)))
             (interior (cylinder length radius (center j) (axis j))))

/-- Every achievable finite count can be matched by a single parallel bundle. -/
theorem main : ∀ length : ℝ, Real.sqrt 2 ≤ length → length ≤ 2 →
    ∃ ε : ℝ, 0 < ε ∧ ∀ radius : ℝ, 0 < radius → radius < 2 → radius < ε →
      ∀ (n : ℕ) (center axis : Fin n → Space), IsPacking length radius center axis →
        ∃ (u : Space) (centers : Fin n → Space), ‖u‖ = 1 ∧
          (∀ i, inner ℝ (centers i) u = 0) ∧
          IsPacking length radius centers (fun _ => u) := by
  sorry

end OMA.S_mo_382533
