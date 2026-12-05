import Mathlib

/-!
# Cliques in the fixed-angle graph on the unit sphere from projective planes

Source: https://mathoverflow.net/questions/294898
Credit: @zarnab222-dev

The source considers the graph G(n, theta) on the unit vectors of R^n, two vectors adjacent when the
angle between them is exactly theta, and asserts: if you set n = N^2 + N + 1 and theta = arccos(1/(N+1)),
then you can get K_n by having the dimensions correspond to the points in a projective plane of size n,
and having the unit vectors correspond to the n lines with N+1 non-zero entries each 1/sqrt(N+1) for each
point in the line. This states that assertion for every finite projective plane (Mathlib's
Configuration.ProjectivePlane) of order N: there are N^2+N+1 points and N^2+N+1 lines, the vector of a
line (indexed by the points) has entry 1/sqrt(N+1) at the points of the line and 0 elsewhere, these
vectors are pairwise distinct unit vectors, and any two of them have inner product 1/(N+1), that is,
make the angle arccos(1/(N+1)). The inner product is the standard one, a sum over the points.
-/

namespace OMA.S_mo_294898

open Configuration

/-- The vector of the line l: entry 1/sqrt(N+1) at the points of l, 0 elsewhere. -/
noncomputable def vec (P L : Type) [Membership P L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)] (l : L) (p : P) : ℝ :=
  if p ∈ l then 1 / Real.sqrt ((ProjectivePlane.order P L : ℝ) + 1) else 0

theorem main : ∀ (P L : Type) [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
    [∀ (p : P) (l : L), Decidable (p ∈ l)],
    Fintype.card P = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 ∧
    Fintype.card L = ProjectivePlane.order P L ^ 2 + ProjectivePlane.order P L + 1 ∧
    Function.Injective (vec P L) ∧ (∀ l : L, ∑ p, vec P L l p ^ 2 = 1) ∧
    ∀ l l' : L, l ≠ l' →
      ∑ p, vec P L l p * vec P L l' p = 1 / ((ProjectivePlane.order P L : ℝ) + 1) := by
  sorry

end OMA.S_mo_294898
