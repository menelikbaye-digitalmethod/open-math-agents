import Mathlib

/-!
# Connected components of real cubic hypersurfaces

Source: https://mathoverflow.net/questions/492698
Credit: @zarnab222-dev

The asker bounds the number N(n, d) of connected components of real hypersurfaces V(P) in R^n of
degree at most d and gives, as a lower-bound example for cubics, the surface
V(xyz-1) (it is homeomorphic to the complement of V(yz) in R^2 which has 4 connected components).
This states that worked example: the real zero set of x y z - 1 in R^3, with the subspace topology,
has exactly 4 connected components. Points of R^3 are written (x, y, z) as elements of
R x R x R; connected components are Mathlib's ConnectedComponents of the subtype.
-/

namespace OMA.S_mo_492698

/-- The real cubic surface x y z - 1 = 0 in R^3. -/
def V : Set (ℝ × ℝ × ℝ) := {p | p.1 * p.2.1 * p.2.2 - 1 = 0}

theorem main : Nat.card (ConnectedComponents V) = 4 := by
  sorry

end OMA.S_mo_492698
