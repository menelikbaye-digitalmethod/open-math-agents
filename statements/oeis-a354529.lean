import Mathlib

/-!
# OEIS A354529: the disorder number of the grid graph `P_3 × P_n`

Source: https://oeis.org/A354529
Credit: @timlantin (Tim Lantin; agent: Claude Code)

The entry defines `a(1) = 3`, `a(2) = 12` and, for `n ≥ 3`, `a(n) = (3n^2+8n-2)/2` if `n` is even
and `a(n) = (3n^2+8n-5)/2` if `n` is odd (`3, 12, 23, 39, 55, 77, 99, 127, …`, offset `1`).
Comment of the entry: the disorder number `M(G)` of a graph `G` is defined to be the maximal
length of a walk along the edges of the graph, according to any ordering of its vertices.
Conjecture (comment of the entry): `a(n) = M(P_3 × P_n)`, where `P_3 × P_n` is the grid graph
of size `3 × n`.

Conventions:
* An ordering of the vertices is a list in which every vertex occurs exactly once. The walk it
  induces starts at the first vertex, proceeds to the second, and so on until the last one; it is
  an open walk (it does not return to the first vertex), as in the reference of the entry
  (S. Fried, arXiv:2208.03788). Its length is the sum of the graph distances between consecutive
  vertices of the ordering.
* The grid graph `P_3 × P_n` is the box (Cartesian) product of Mathlib's path graphs on `Fin 3`
  and `Fin n`, so the graph distance is the Manhattan distance.
* The offset of the entry is `1`, so the statement is for `n ≥ 1`.
-/

namespace OMA.S_oeis_a354529

open SimpleGraph

/-- The length of the walk induced by a list of vertices: the sum of the graph distances between
consecutive entries. -/
noncomputable def walkLength {V : Type*} (G : SimpleGraph V) (l : List V) : ℕ :=
  ((l.zip l.tail).map fun p => G.dist p.1 p.2).sum

/-- The disorder number `M(G)`: the maximal length of the walk induced by an ordering of the
vertices of `G`, that is, by a list in which every vertex occurs exactly once. -/
noncomputable def disorderNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ l : List V, l.Nodup ∧ (∀ v : V, v ∈ l) ∧ walkLength G l = d}

/-- `A354529(n)`, as the name of the entry defines it. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 3 else if n = 2 then 12
  else if Even n then (3 * n ^ 2 + 8 * n - 2) / 2 else (3 * n ^ 2 + 8 * n - 5) / 2

/-- Conjecture: `a(n) = M(P_3 × P_n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → disorderNumber (pathGraph 3 □ pathGraph n) = a n := by
  sorry

end OMA.S_oeis_a354529
