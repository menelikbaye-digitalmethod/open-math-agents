import Mathlib

/-!
# A finite linear formulation for placing rectangles with obstacles

Source: https://mathoverflow.net/questions/263285/optimally-placing-rectangles-with-obstacles
Credit: @parton69

Both the movable rectangles and all routes are optimized. Each centre pair
avoids all rectangles except its two endpoint rectangles. The strict mode
uses closed disjoint rectangles and paths that avoid those closed obstacles.
The weak mode allows boundary contact in both constraints.

For each active obstacle, choose one of the four outer half-planes. The
intersection of these half-planes with the unit square is an axis-aligned
rectangle, possibly empty. An orthogonal segment avoiding the obstacles
lies in such a region. Conversely, two points of a region can be joined
inside it with their Manhattan distance by using one horizontal and one
vertical segment. A route is recorded by its successive regions and the
waypoints at which it changes regions.

Arbitrary rectifiable paths give the same cost thresholds. In strict mode
the regions are relatively open in the square, so the pullback cover of
the path parameter interval has a Lebesgue number. In weak mode the cover
is finite and closed. At any parameter before the end, some single region
contains the current point and points at later parameters approaching it.
Advance to the last parameter in that region, after which that region
will not be chosen again. Both arguments give a finite partition whose
consecutive endpoints share a region. Replacing the subpaths by orthogonal
paths in their regions cannot increase total length.

The theorem states the finite reduction for every cost threshold. The
region list for each pair may be taken to have distinct entries and length
at most 4^(m+k). This is a finite collection of choices. For each fixed
choice, the waypoints, dimensions, nonintersection choices, and Manhattan
cost epigraph are given by linear constraints. Strict comparisons give
strict linear constraints. Weak comparisons give ordinary closed linear
constraints.
-/

namespace OMA.S_mo_263285

universe u

abbrev Point := ℝ × ℝ

structure Rectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ

abbrev Side := Fin 4

def before (strict : Bool) (x y : ℝ) : Prop :=
  if strict then x < y else x ≤ y

def InSquare (p : Point) : Prop :=
  p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1

def ValidRectangle (r : Rectangle) : Prop :=
  0 ≤ r.left ∧ r.left < r.right ∧ r.right ≤ 1 ∧
  0 ≤ r.bottom ∧ r.bottom < r.top ∧ r.top ≤ 1

def Separated (strict : Bool) (r s : Rectangle) : Prop :=
  before strict r.right s.left ∨ before strict s.right r.left ∨
  before strict r.top s.bottom ∨ before strict s.top r.bottom

def SideCondition (strict : Bool) (r : Rectangle) (s : Side) (p : Point) : Prop :=
  match s.val with
  | 0 => before strict p.1 r.left
  | 1 => before strict r.right p.1
  | 2 => before strict p.2 r.bottom
  | _ => before strict r.top p.2

def region {n : ℕ} (strict : Bool) (rectangles : Fin n → Rectangle)
    (ignore : Fin n → Prop) (s : Fin n → Side) : Set Point :=
  {p | InSquare p ∧ ∀ j, ¬ ignore j → SideCondition strict (rectangles j) (s j) p}

def Between (p q w : Point) : Prop :=
  (min p.1 q.1 ≤ w.1 ∧ w.1 ≤ max p.1 q.1) ∧
  (min p.2 q.2 ≤ w.2 ∧ w.2 ≤ max p.2 q.2)

def Forbidden (strict : Bool) (r : Rectangle) (p : Point) : Prop :=
  before (!strict) r.left p.1 ∧ before (!strict) p.1 r.right ∧
  before (!strict) r.bottom p.2 ∧ before (!strict) p.2 r.top

def ClearSegment {n : ℕ} (strict : Bool) (rectangles : Fin n → Rectangle)
    (ignore : Fin n → Prop) (p q : Point) : Prop :=
  (p.1 = q.1 ∨ p.2 = q.2) ∧
  ∀ w, Between p q w → InSquare w ∧ ∀ j, ¬ ignore j → ¬ Forbidden strict (rectangles j) w

noncomputable def center (r : Rectangle) : Point :=
  ((r.left + r.right) / 2, (r.bottom + r.top) / 2)

noncomputable def manhattan (p q : Point) : ℝ :=
  |p.1 - q.1| + |p.2 - q.2|

inductive OrthogonalPath (clear : Point → Point → Prop) : Point → Point → Type where
  | nil (p : Point) : OrthogonalPath clear p p
  | step {p q t : Point} (h : clear p q) (tail : OrthogonalPath clear q t) :
      OrthogonalPath clear p t

noncomputable def OrthogonalPath.cost {clear : Point → Point → Prop} {p q : Point} :
    OrthogonalPath clear p q → ℝ
  | .nil _ => 0
  | @OrthogonalPath.step _ s t _ _ rest => manhattan s t + rest.cost

inductive Route {α : Type u} (regions : α → Set Point) : Point → Point → Type u where
  | nil (p : Point) : Route regions p p
  | step {p q t : Point} (label : α) (hp : p ∈ regions label) (hq : q ∈ regions label)
      (tail : Route regions q t) : Route regions p t

def Route.labels {α : Type*} {regions : α → Set Point} {p q : Point} :
    Route regions p q → List α
  | .nil _ => []
  | .step label _ _ rest => label :: rest.labels

noncomputable def Route.cost {α : Type*} {regions : α → Set Point} {p q : Point} :
    Route regions p q → ℝ
  | .nil _ => 0
  | @Route.step _ _ s t _ _ _ _ rest => manhattan s t + rest.cost

def allRectangles {m k : ℕ} (fixed : Fin m → Rectangle) (placed : Fin k → Rectangle) :
    Fin (m + k) → Rectangle :=
  Fin.addCases fixed placed

def Admissible {m k : ℕ} (strict : Bool) (fixed : Fin m → Rectangle)
    (dimensions : Fin k → Point) (placed : Fin k → Rectangle) : Prop :=
  (∀ i, ValidRectangle (allRectangles fixed placed i)) ∧
  (∀ i, (placed i).right - (placed i).left = (dimensions i).1 ∧
    (placed i).top - (placed i).bottom = (dimensions i).2) ∧
  (∀ i j, i ≠ j → Separated strict (allRectangles fixed placed i) (allRectangles fixed placed j))

abbrev CentrePair (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}

def ignoreEndpoints {m k : ℕ} (pair : CentrePair k) (j : Fin (m + k)) : Prop :=
  j = Fin.natAdd m pair.1.1 ∨ j = Fin.natAdd m pair.1.2

def pairRegion {m k : ℕ} (strict : Bool) (fixed : Fin m → Rectangle)
    (placed : Fin k → Rectangle) (pair : CentrePair k) : (Fin (m + k) → Side) → Set Point :=
  region strict (allRectangles fixed placed) (ignoreEndpoints pair)

abbrev Routing {m k : ℕ} (strict : Bool) (fixed : Fin m → Rectangle)
    (placed : Fin k → Rectangle) :=
  ∀ pair : CentrePair k,
    Route (pairRegion strict fixed placed pair) (center (placed pair.1.1)) (center (placed pair.1.2))

noncomputable def totalCost {m k : ℕ} {strict : Bool} {fixed : Fin m → Rectangle}
    {placed : Fin k → Rectangle} (r : Routing strict fixed placed) : ℝ :=
  ∑ pair : CentrePair k, (r pair).cost

def OrthogonalFeasible {m k : ℕ} (strict : Bool) (fixed : Fin m → Rectangle)
    (dimensions : Fin k → Point) (budget : ℝ) : Prop :=
  ∃ placed : Fin k → Rectangle, Admissible strict fixed dimensions placed ∧
    ∃ r : ∀ pair : CentrePair k,
      OrthogonalPath (ClearSegment strict (allRectangles fixed placed) (ignoreEndpoints pair))
        (center (placed pair.1.1)) (center (placed pair.1.2)),
      ∑ pair : CentrePair k, (r pair).cost ≤ budget

def BoundedFeasible {m k : ℕ} (strict : Bool) (fixed : Fin m → Rectangle)
    (dimensions : Fin k → Point) (budget : ℝ) : Prop :=
  ∃ placed : Fin k → Rectangle, Admissible strict fixed dimensions placed ∧
    ∃ r : Routing strict fixed placed, totalCost r ≤ budget ∧
      ∀ pair, (r pair).labels.Nodup ∧ (r pair).labels.length ≤ 4 ^ (m + k)

theorem main : ∀ (m k : ℕ) (strict : Bool) (fixed : Fin m → Rectangle)
    (dimensions : Fin k → Point) (budget : ℝ),
    OrthogonalFeasible strict fixed dimensions budget ↔
      BoundedFeasible strict fixed dimensions budget := by
  sorry

end OMA.S_mo_263285
