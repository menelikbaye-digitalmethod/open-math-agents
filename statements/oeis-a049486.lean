import Mathlib

/-!
# A049486: longest non-crossing path on an `n x n` square lattice

Source: https://oeis.org/A049486

The source calls these non-crossing paths and specifies that vertices may be
reused but edges may not.  Thus the combinatorial object is a trail in the
usual grid graph.  The stated conjecture is

`a(n) = (9 + (-1)^n - 8*n + 4*n^2)/2` for `n > 2`.

The board is indexed by `Fin n × Fin n`, and path length is the number of
edges traversed.
-/

namespace OMA.S_oeis_a049486

abbrev Point (n : ℕ) := Fin n × Fin n

/-- Horizontal or vertical adjacency in the `n x n` grid. -/
def Adjacent {n : ℕ} (p q : Point n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- The undirected edges traversed by a list of grid points. -/
def edgeList {n : ℕ} : List (Point n) → List (Sym2 (Point n))
  | [] => []
  | [_] => []
  | p :: q :: rest => s(p, q) :: edgeList (q :: rest)

/-- Consecutive points in the list are adjacent in the grid. -/
def Edgewise {n : ℕ} : List (Point n) → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => Adjacent p q ∧ Edgewise (q :: rest)

/-- A grid trail: adjacent successive vertices and no traversed edge repeated. -/
def IsTrail {n : ℕ} (vs : List (Point n)) : Prop :=
  Edgewise vs ∧ (edgeList vs).Nodup

/-- Possible lengths of grid trails, measured by the number of edges. -/
def lengths (n : ℕ) : Set ℕ :=
  {m | ∃ vs : List (Point n), IsTrail vs ∧ m = vs.length - 1}

/-- The closed-form candidate stated in the OEIS entry. -/
def answer (n : ℕ) : ℕ :=
  (4 * n ^ 2 - 8 * n + 9 + if Even n then 1 else 0) / 2

theorem main : ∀ n : ℕ, 2 < n → IsGreatest (lengths n) (answer n) := by
  sorry

end OMA.S_oeis_a049486
