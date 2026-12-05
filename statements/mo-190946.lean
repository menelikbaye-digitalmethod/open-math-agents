/-
Joseph O'Rourke, "Unbalanced equipartitions", question 2:
https://mathoverflow.net/questions/190946/unbalanced-equipartitions

The statement asks whether a greedy strategy for repeated perimeter-halving
cuts maximizes the retained area. This formulation asks for a two-step
counterexample among convex polygons. It uses real endpoints for all cuts.
-/
import Mathlib

namespace OMA.S_mo_190946

noncomputable section

abbrev Point := ℝ × ℝ
abbrev Polygon := List Point

def cross (p q : Point) : ℝ := p.1 * q.2 - p.2 * q.1

def interpolate (p q : Point) (t : ℝ) : Point :=
  ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)

def distance (p q : Point) : ℝ :=
  Real.sqrt ((q.1-p.1)^2 + (q.2-p.2)^2)

/-- Cyclic vertex lookup. All geometric operations on polygons use lists
with at least three vertices and positive signed area. -/
def vertex (P : Polygon) (i : ℕ) : Point :=
  P[i % P.length]?.getD (0, 0)

def edge (P : Polygon) (i : ℕ) : ℝ := distance (vertex P i) (vertex P (i+1))

def perimeter (P : Polygon) : ℝ :=
  ∑ i ∈ Finset.range P.length, edge P i

def area (P : Polygon) : ℝ :=
  (∑ i ∈ Finset.range P.length, cross (vertex P i) (vertex P (i+1))) / 2

def orient (a b c : Point) : ℝ := cross a b + cross b c + cross c a

/-- A counterclockwise listing of the boundary of a nondegenerate convex polygon.
Weak turns permit extra vertices on the sides. -/
def ConvexPolygon (P : Polygon) : Prop :=
  P.Nodup ∧ 0 < area P ∧
  ∀ i j k : ℕ, i < j → j < k → k < P.length →
    0 ≤ orient (vertex P i) (vertex P j) (vertex P k)

/-- A position given by an edge index and a fraction of that edge. -/
abbrev Position := ℕ × ℝ

def valid (P : Polygon) (a : Position) : Prop :=
  a.1 < P.length ∧ 0 ≤ a.2 ∧ a.2 < 1

def endpoint (P : Polygon) (a : Position) : Point :=
  interpolate (vertex P a.1) (vertex P (a.1+1)) a.2

def arclength (P : Polygon) (a : Position) : ℝ :=
  (∑ i ∈ Finset.range a.1, edge P i) + a.2 * edge P a.1

/-- The signed difference is either half of the perimeter or its negative,
so the complementary boundary arcs have equal length. -/
def Bisects (P : Polygon) (a b : Position) : Prop :=
  valid P a ∧ valid P b ∧ |arclength P b - arclength P a| = perimeter P / 2

/-- The counterclockwise boundary arc from `a` to `b`, closed by the chord.
The final vertex at `b` is included only once. With `Bisects`, the edge
indices are distinct on a nondegenerate convex polygon. -/
def piece (P : Polygon) (a b : Position) : Polygon :=
  let count := (b.1 + P.length - a.1) % P.length
  endpoint P a ::
    ((List.range (count - if b.2 = 0 then 1 else 0)).map
      (fun i => vertex P (a.1 + i + 1))) ++ [endpoint P b]

/-- Endpoint order selects the retained half. -/
def Step (P Q : Polygon) : Prop :=
  ∃ a b : Position, Bisects P a b ∧ Q = piece P a b

/-- For a fixed total area, maximizing the larger piece is equivalent
to maximizing the imbalance between the pieces. -/
def GreedyStep (P Q : Polygon) : Prop :=
  Step P Q ∧ ∀ R, Step P R → area R ≤ area Q

/-- Q2. Some two-step greedy process exists, but every two-step greedy result
from this polygon has less area than a particular two-step legal result. -/
theorem main :
    ∃ P Q R : Polygon, ConvexPolygon P ∧ Step P Q ∧ Step Q R ∧
      (∃ G H, GreedyStep P G ∧ GreedyStep G H) ∧
      ∀ G H, GreedyStep P G → GreedyStep G H → area H < area R := by
  sorry

end
end OMA.S_mo_190946
