import Mathlib

namespace OMA.S_oeis_a227036

open scoped BigOperators

/-- An undirected unit edge of the integer grid Z^2:
    `horiz x y` is the horizontal segment from `(x, y)` to `(x + 1, y)`,
    `vert x y` is the vertical segment from `(x, y)` to `(x, y + 1)`. -/
inductive GridEdge where
  | horiz (x y : ℤ) : GridEdge
  | vert (x y : ℤ) : GridEdge
  deriving DecidableEq

/-- Turn sequence of the n-th Harter-Heighway dragon curve
    (`true` = 90-degree counterclockwise turn, `false` = 90-degree clockwise turn). -/
def dragonTurns : ℕ → List Bool
  | 0 => []
  | n + 1 => dragonTurns n ++ [true] ++ (dragonTurns n).reverse.map (! ·)

/-- Convert a directed unit step from `p` in cardinal direction `d` to its `GridEdge`. -/
def stepEdge (p d : ℤ × ℤ) : GridEdge :=
  if d.1 = 1 then GridEdge.horiz p.1 p.2
  else if d.1 = -1 then GridEdge.horiz (p.1 - 1) p.2
  else if d.2 = 1 then GridEdge.vert p.1 p.2
  else GridEdge.vert p.1 (p.2 - 1)

/-- Trace a list of 90-degree turns starting from vertex `p` in direction `d`,
    returning the list of unit grid segments traversed. -/
def traceEdges (p d : ℤ × ℤ) : List Bool → List GridEdge
  | [] => [stepEdge p d]
  | t :: ts =>
    let e := stepEdge p d
    let p' := (p.1 + d.1, p.2 + d.2)
    let d' := if t then (-d.2, d.1) else (d.2, -d.1)
    e :: traceEdges p' d' ts

/-- The set of unit grid segments of the n-th iteration of the Harter-Heighway dragon curve. -/
def dragonEdges (n : ℕ) : Finset GridEdge :=
  (traceEdges (0, 0) (1, 0) (dragonTurns n)).toFinset

/-- The two unit squares `[x, x+1] x [y, y+1]` adjacent to a `GridEdge`. -/
def side1 : GridEdge → ℤ × ℤ
  | GridEdge.horiz x y => (x, y)
  | GridEdge.vert x y => (x, y)

def side2 : GridEdge → ℤ × ℤ
  | GridEdge.horiz x y => (x, y - 1)
  | GridEdge.vert x y => (x - 1, y)

/-- Two unit squares of Z^2 are dual-adjacent in Z^2 \ dragonEdges(n) iff they share
    a unit edge not belonging to the n-th dragon curve. -/
def DualAdj (n : ℕ) (s1 s2 : ℤ × ℤ) : Prop :=
  ∃ e : GridEdge, e ∉ dragonEdges n ∧
    ((side1 e = s1 ∧ side2 e = s2) ∨ (side1 e = s2 ∧ side2 e = s1))

/-- A unit square lies in the unbounded exterior region of Z^2 \ dragonEdges(n) iff
    it can reach unit squares arbitrarily far from the origin without crossing dragonEdges(n). -/
def IsExterior (n : ℕ) (s : ℤ × ℤ) : Prop :=
  ∀ R : ℕ, ∃ t : ℤ × ℤ, R ≤ t.1.natAbs + t.2.natAbs ∧ Relation.ReflTransGen (DualAdj n) s t

/-- The perimeter (in unit segments) of the n-th iteration of the Harter-Heighway dragon:
    the number of segment-sides of `dragonEdges n` facing the unbounded exterior region. -/
noncomputable def dragonPerimeter (n : ℕ) : ℕ :=
  ∑ e ∈ dragonEdges n,
    (@ite ℕ (IsExterior n (side1 e)) (Classical.propDecidable _) 1 0 +
     @ite ℕ (IsExterior n (side2 e)) (Classical.propDecidable _) 1 0)

/-- OEIS A227036: expansion of `2*(1 + x^2) / ((1 - x)*(1 - x - 2*x^3))`,
    with initial terms `2, 4, 8, 16` and recurrence `a(n+4) = 2*a(n+3) - a(n+2) + 2*a(n+1) - 2*a(n)`. -/
def a227036 : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => 8
  | 3 => 16
  | n + 4 => 2 * a227036 (n + 3) - a227036 (n + 2) + 2 * a227036 (n + 1) - 2 * a227036 n

/-- Conjecture (Roland Kneer, OEIS A227036):
    For every n >= 0, the perimeter of the n-th iteration of the Harter-Heighway dragon
    equals `a227036 n` unit segments. -/
theorem main : ∀ n : ℕ, (dragonPerimeter n : ℤ) = a227036 n := by
  sorry

end OMA.S_oeis_a227036
