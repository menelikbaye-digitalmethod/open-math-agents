import Mathlib

/-!
# OEIS A214581: Wiener polynomial of the circumcoronene H(n)

Source: https://oeis.org/A214581
Credit: Sudharsan Rajendiran

`T(n,k)` is the number of unordered pairs of vertices at distance `k` in the circumcoronene
`H(n)` (the hexagonal benzenoid with `n` hexagons on each side; `H(1)` is benzene). The entry
computes rows `n = 1..5` and states, for `n > 5` as conjectures,
`T(n,3) = 3(9n^2 - 9n + 1)`, `T(n,2n) = n(7n^2 - 1)`, `T(n,4n-2) = 6(n^2 + n - 1)` and
`T(n,4n-1) = 3n^2`. We state these four identities for all `n ≥ 1` (for `n ≤ 5` they agree with the
listed rows).

Conventions: we realise the hexagonal lattice inside the triangular lattice `ℤ × ℤ` (axial
coordinates, six neighbour vectors `(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)`). Hexagon centres
are the points `i (1,1) + j (1,-2)` with `max(|i|, |j|, |i - j|) ≤ n - 1` (the `3n^2 - 3n + 1`
hexagons of `H(n)`); the vertices of `H(n)` are the lattice points adjacent to some centre, and two
vertices are adjacent when they are neighbours in the triangular lattice. Distances are graph
distances (`SimpleGraph.dist`), and `T(n,k)` is half the number of ordered pairs at distance `k`.
This model reproduces all listed rows `n = 1..5` (checked numerically), and the four identities
were checked for `n ≤ 8`.
-/

namespace OMA.S_oeis_a214581

/-- The six neighbour vectors of the triangular lattice in axial coordinates. -/
def nbrs : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

/-- Centres of the hexagons of `H(n)`. -/
noncomputable def centres (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1) ×ˢ Finset.Icc (1 - (n : ℤ)) ((n : ℤ) - 1)).filter
    (fun ij => max (max |ij.1| |ij.2|) |ij.1 - ij.2| ≤ (n : ℤ) - 1)).image
    (fun ij => (ij.1 + ij.2, ij.1 - 2 * ij.2))

/-- Vertices of `H(n)`: lattice points adjacent to a hexagon centre. -/
noncomputable def verts (n : ℕ) : Finset (ℤ × ℤ) :=
  (centres n ×ˢ nbrs).image (fun cd => cd.1 + cd.2)

/-- The circumcoronene graph `H(n)`. -/
def H (n : ℕ) : SimpleGraph {p : ℤ × ℤ // p ∈ verts n} :=
  SimpleGraph.fromRel (fun p q => q.1 - p.1 ∈ nbrs)

/-- `T(n,k)`: the number of unordered pairs of vertices of `H(n)` at distance `k`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  ((Finset.univ : Finset ({p : ℤ × ℤ // p ∈ verts n} × {p : ℤ × ℤ // p ∈ verts n})).filter
    (fun pq => (H n).dist pq.1 pq.2 = k)).card / 2

theorem main : ∀ n : ℕ, 1 ≤ n →
    T n 3 = 3 * (9 * n ^ 2 - 9 * n + 1) ∧ T n (2 * n) = n * (7 * n ^ 2 - 1) ∧
      T n (4 * n - 2) = 6 * (n ^ 2 + n - 1) ∧ T n (4 * n - 1) = 3 * n ^ 2 := by
  sorry

end OMA.S_oeis_a214581
