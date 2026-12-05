import Mathlib

/-!
# OEIS A389539: maximum number of edges blocked from infinity by n vertices of a hexagonal grid

Source: https://oeis.org/A389539
Credit: @max-otc

Claim: for n ≥ 0, a(n) = max(0, 2*n - 3 + 3*floor(((n - 3)^2 + 3)/12)).
Conventions: offset 0. The hexagonal grid is the brick-wall model on ℤ×ℤ. Horizontal edges join (x,y)-(x+1,y), and vertical edges join (x,y)-(x,y+1) when x+y is even.
An edge is blocked when both endpoints are cones or lie in a finite component of the complement of the cones. This means every path from the edge to infinity meets a cone.
a(n) is the maximum number of blocked edges over all sets of n cones. Edges are counted as ordered pairs and the count is halved.
-/

namespace OMA.S_oeis_a389539

/-- Adjacency in the hexagonal grid (brick-wall model). -/
def Adj (u v : ℤ × ℤ) : Prop :=
  (v.2 = u.2 ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1)) ∨
  (v.1 = u.1 ∧ ((v.2 = u.2 + 1 ∧ Even (u.1 + u.2)) ∨ (u.2 = v.2 + 1 ∧ Even (v.1 + v.2))))

/-- A vertex is enclosed by cones S if it is a cone, or the set of vertices reachable from it avoiding cones is finite. -/
def Enclosed (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : Prop :=
  v ∈ S ∨ Set.Finite {w | Relation.ReflTransGen (fun a b => Adj a b ∧ b ∉ S) v w}

/-- Ordered pairs (u,v) forming a blocked edge. Each blocked edge appears twice. -/
def blockedOrdered (S : Finset (ℤ × ℤ)) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {p | Adj p.1 p.2 ∧ Enclosed S p.1 ∧ Enclosed S p.2}

/-- Number of blocked edges for cone set S. -/
noncomputable def blockedCount (S : Finset (ℤ × ℤ)) : ℕ :=
  (blockedOrdered S).ncard / 2

/-- a(n): maximum number of blocked edges over all placements of n cones. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset (ℤ × ℤ), S.card = n ∧ blockedCount S = k}

theorem main : ∀ n : ℕ,
    (a n : ℤ) = max 0 (2 * (n : ℤ) - 3 + 3 * ((((n : ℤ) - 3) ^ 2 + 3) / 12)) := by
  sorry

end OMA.S_oeis_a389539
