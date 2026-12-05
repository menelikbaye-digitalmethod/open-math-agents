import Mathlib

/-!
# Cover a polygon with a budget of freely oriented rectangles

PeterCrouch, MathOverflow 455284 (CC BY-SA).
https://mathoverflow.net/questions/455284

Given a filled polygon supplied by its triangulation, minimize the sum of the
areas of at most k+1 rectangles covering it. Rectangles may extend outside the
polygon, overlap, and rotate independently. Varying the budget gives the
area/count trade-off requested in the original question.

A rectangle uses a unit first axis, its perpendicular second axis and four
projection bounds. Zero widths are allowed as spare slots. For ordinary
filled polygons all zero-area slots can be discarded. Each triangle is the
image of the closed barycentric simplex. The union may include holes and the
triangles may overlap. Area charges each rectangle separately.

The finite test uses the zero lines of the side and simplex inequalities in
barycentric parameters. It samples line heights and their midpoints and then
samples the abscissas at roots and between roots. Zero denominators create
harmless extra probes under real field division. For rational or real
algebraic polygon coordinates the resulting bounded arithmetic feasibility
and minimization formulas can be solved by real quantifier elimination.

Formalization by @brownjasonlee.
-/
namespace OMA.S_mo_455284
open Set
noncomputable section
def samples (C : Finset ℝ) := C ∪ (C ×ˢ C).image (fun z => (z.1+z.2)/2)

abbrev Line := ℝ × ℝ

abbrev Plane := ℝ × ℝ × ℝ

def val (l : Line) (x : ℝ) := l.1*x+l.2

def eval (p : Plane) (x y : ℝ) := p.1*x+p.2.1*y+p.2.2

def root (l : Line) := -l.2 / l.1

def cuts (L : Finset Line) : Finset ℝ := insert 0 (insert 1 (L.image root))

def vertical (p : Plane) (x : ℝ) : Line := (p.2.1,p.1*x+p.2.2)

def edge (p : Plane) : Line := (-p.1/p.2.1,-p.2.2/p.2.1)

def boundaries (P : Finset Plane) : Finset Line := insert (0,0) (insert (0,1) (P.image edge))

def midpoint (a b : Line) : Line := ((a.1+b.1)/2,(a.2+b.2)/2)

def probes (P : Finset Plane) : Finset Line :=
  boundaries P ∪ ((boundaries P) ×ˢ (boundaries P)).image (fun z => midpoint z.1 z.2)

def along (p : Plane) (l : Line) : Line := (p.1+p.2.1*l.1,p.2.1*l.2+p.2.2)

def points (P : Finset Plane) : Finset (ℝ × ℝ) :=
  (probes P).biUnion fun l =>
    (samples (cuts (P.image (fun p => along p l)))).image (fun t => (t,val l t))

abbrev Pt := ℝ × ℝ

abbrev Triangle := Pt × Pt × Pt

abbrev Frame := Fin 6 → ℝ

def xAt (a b c x y : ℝ) := a + (b-a)*x + (c-a)*y

def locate (t : Triangle) (x y : ℝ) : Pt :=
  (xAt t.1.1 t.2.1.1 t.2.2.1 x y, xAt t.1.2 t.2.1.2 t.2.2.2 x y)

def bary (x y : ℝ) := 0≤x ∧ 0≤y ∧ x+y≤1

def polygon (T : Finset Triangle) : Set Pt :=
  {p | ∃ t ∈ T, ∃ x y, bary x y ∧ locate t x y = p}

def valid (r : Frame) := r 0 ^ 2 + r 1 ^ 2 = 1 ∧ r 2 ≤ r 3 ∧ r 4 ≤ r 5

def projX (r : Frame) (p : Pt) := r 0 * p.1 + r 1 * p.2

def projY (r : Frame) (p : Pt) := -r 1 * p.1 + r 0 * p.2

def inside (r : Frame) (p : Pt) :=
  r 2 ≤ projX r p ∧ projX r p ≤ r 3 ∧ r 4 ≤ projY r p ∧ projY r p ≤ r 5

def covers {k : ℕ} (T : Finset Triangle) (R : Fin k → Frame) :=
  ∀ p ∈ polygon T, ∃ i, inside (R i) p

def total {k : ℕ} (R : Fin k → Frame) := ∑ i, (R i 3 - R i 2)*(R i 5 - R i 4)

def wall (r : Frame) : Fin 4 → Plane :=
  ![(r 0,r 1,-r 2),(-r 0,-r 1,r 3),(-r 1,r 0,-r 4),(r 1,-r 0,r 5)]

def pull (t : Triangle) (p : Plane) : Plane :=
  let a := eval p t.1.1 t.1.2
  (eval p t.2.1.1 t.2.1.2 - a,eval p t.2.2.1 t.2.2.2 - a,a)

def sides : Finset Plane := {(1,0,0),(0,1,0),(-1,-1,1)}

def planes {k : ℕ} (t : Triangle) (R : Fin k → Frame) : Finset Plane :=
  sides ∪ Finset.univ.image (fun z : Fin k × Fin 4 => pull t (wall (R z.1) z.2))

def finiteCover {k : ℕ} (T : Finset Triangle) (R : Fin k → Frame) :=
  ∀ t ∈ T, ∀ z ∈ points (planes t R), bary z.1 z.2 → ∃ i, inside (R i) (locate t z.1 z.2)

def clip (M x : ℝ) := max (-M) (min M x)

def trim (M : ℝ) (r : Frame) : Frame :=
  ![r 0,r 1,clip M (r 2),clip M (r 3),clip M (r 4),clip M (r 5)]

def cutoff (D : ℝ) := max 1 (2*D)

def feasible {k : ℕ} (T : Finset Triangle) (R : Fin k → Frame) :=
  (∀ i, valid (R i)) ∧ covers T R

def bounded {k : ℕ} (M : ℝ) (R : Fin k → Frame) :=
  ∀ i j, |R i j| ≤ M

def solid (r : Frame) := r 2 < r 3 ∧ r 4 < r 5

def unionOf {k : ℕ} (R : Fin k → Frame) (I : Finset (Fin k)) := ⋃ i∈I, {p | inside (R i) p}

def size (t : Triangle) := |t.1.1|+|t.1.2|+|t.2.1.1|+|t.2.1.2|+|t.2.2.1|+|t.2.2.2|

def radius (T : Finset Triangle) := ∑ t∈T, size t

def admissible {k : ℕ} (T : Finset Triangle) (R : Fin k → Frame) :=
  (∀ i, valid (R i)) ∧ bounded (cutoff (radius T)) R ∧ finiteCover T R

theorem main : ∀ (T : Finset Triangle) (k : ℕ),
    (∀ R : Fin (k+1) → Frame, finiteCover T R ↔ covers T R) ∧
    (∀ A : ℝ, (∃ R : Fin (k+1) → Frame, admissible T R ∧ total R ≤ A) ↔
      ∃ S : Fin (k+1) → Frame, feasible T S ∧ total S ≤ A) ∧
    ∃ R : Fin (k+1) → Frame, admissible T R ∧
      (∀ S : Fin (k+1) → Frame, feasible T S → total R ≤ total S) ∧
      (polygon T ⊆ closure (interior (polygon T)) →
        ∀ p ∈ polygon T, ∃ i, solid (R i) ∧ inside (R i) p) := by
  sorry
end
end OMA.S_mo_455284
