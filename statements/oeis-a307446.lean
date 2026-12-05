import Mathlib

/-!
# OEIS A307446

[Source](https://oeis.org/A307446)

Klaus Nagel's conjecture asks for a distance-limited matching between two square lattices.
In the entry's scaled coordinates one lattice consists of points with two odd coordinates.
The other consists of points with two even coordinates after rotation by `π / 6` about
the origin. The bound on the distance of each matched pair is `√2`.
-/

namespace OMA.S_oeis_a307446

/-- A lattice point with two odd coordinates. -/
def oddPoint (u : ℤ × ℤ) : ℝ × ℝ := (2 * (u.1 : ℝ) + 1, 2 * (u.2 : ℝ) + 1)

/-- A lattice point with two even coordinates after rotation by `π / 6`. -/
noncomputable def rotatedEvenPoint (v : ℤ × ℤ) : ℝ × ℝ :=
  (Real.sqrt 3 * (v.1 : ℝ) - v.2, (v.1 : ℝ) + Real.sqrt 3 * (v.2 : ℝ))

/-- The squared Euclidean distance between the two lattice points. -/
noncomputable def squaredDistance (u v : ℤ × ℤ) : ℝ :=
  ((oddPoint u).1 - (rotatedEvenPoint v).1) ^ 2 +
    ((oddPoint u).2 - (rotatedEvenPoint v).2) ^ 2

/-- Nagel's conjecture in the scaled lattice coordinates. -/
theorem main :
    ∃ matching : (ℤ × ℤ) ≃ (ℤ × ℤ), ∀ u : ℤ × ℤ, squaredDistance u (matching u) ≤ 2 := by
  sorry

end OMA.S_oeis_a307446
