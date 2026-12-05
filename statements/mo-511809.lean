import Mathlib.Analysis.Convex.Hull
import Mathlib.Computability.Partrec
import Mathlib.Data.Real.Basic

/-!
# Can a minimum-area enclosing quadrilateral be convex?

Source: https://mathoverflow.net/questions/511809
Credit: @davidNbreslauer

Use a boundary ordering a,c,b,d, with ab an internal diagonal. A proper simple
quadrilateral is the union of the two filled triangles on opposite sides of ab,
with no straight angles. The optional closed convention also admits flattened
triangles, including a triangular enclosure with a side extended. A convexity
query can request either kind of attained minimizer. This distinguishes ties
and nonattainment. Coordinates are exact real inputs: arithmetic and order
tests are allowed. The program for each input length and query must be generated
uniformly by a computable function.
-/

namespace OMA.S_mo_511809

abbrev Point := ℝ × ℝ

structure Quad where
  a : Point
  b : Point
  c : Point
  d : Point

def orient (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def admissible (closed : Bool) (q : Quad) : Prop :=
  if closed then orient q.a q.b q.c * orient q.a q.b q.d ≤ 0
  else orient q.a q.b q.c * orient q.a q.b q.d < 0 ∧
    orient q.c q.d q.a ≠ 0 ∧ orient q.c q.d q.b ≠ 0

def region (q : Quad) : Set Point :=
  convexHull ℝ {q.a, q.b, q.c} ∪ convexHull ℝ {q.a, q.b, q.d}

/-- Twice the enclosed area, obtained by triangulation along ab. -/
noncomputable def twiceArea (q : Quad) : ℝ :=
  |orient q.a q.b q.c| + |orient q.a q.b q.d|

def encloses (s : List Point) (closed : Bool) (q : Quad) : Prop :=
  admissible closed q ∧ ∀ p ∈ s, p ∈ region q

def hasMinimizer (s : List Point) (closed convexQuery : Bool) : Prop :=
  ∃ q, encloses s closed q ∧ (Convex ℝ (region q) ↔ convexQuery = true) ∧
    ∀ t, encloses s closed t → twiceArea q ≤ twiceArea t

/-- Straight-line instructions address previously computed real registers,
newest first. Opcodes provide zero, one, input coordinates, addition,
subtraction, multiplication and strict comparison (returning 1 or 0). -/
abbrev Program := List (ℕ × ℕ × ℕ)

noncomputable def run (s : List Point) (code : Program) : ℝ :=
  let step := fun (v : List ℝ) (i : ℕ × ℕ × ℕ) =>
    let a := v[i.2.1]?.getD 0
    let b := v[i.2.2]?.getD 0
    let p := s[i.2.1]?.getD (0,0)
    let t := match i.1 with
      | 0 => 0
      | 1 => 1
      | 2 => p.1
      | 3 => p.2
      | 4 => a+b
      | 5 => a-b
      | 6 => a*b
      | _ => if a < b then 1 else 0
    t :: v
  (code.foldl step []).headD 0

theorem main : ∃ compile : ℕ × Bool × Bool → Program, Computable compile ∧
    ∀ (s : List Point) (closed convexQuery : Bool),
      (run s (compile (s.length, closed, convexQuery)) = 1 ↔
        hasMinimizer s closed convexQuery) := by
  sorry

end OMA.S_mo_511809
