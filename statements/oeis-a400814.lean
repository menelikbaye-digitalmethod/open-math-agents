import Mathlib

/-!
# Minor star triples in a Spectre supertile (OEIS A400814)

Source: https://oeis.org/A400814
Credit: @ShadowAlzazel. The marked-hexagon model and its tables are copied unchanged from
the merged A400813 statement by @darylmartis; only the star predicate and the
generating function differ.

The nine marked hexagons encode the single-Spectre and Mystic substitution of
Smith, Myers, Kaplan and Goodman-Strauss (arXiv:2305.17743, §§4–5, Figs. 5.1
and 5.3). Side and child indices follow Simon Tatham's Spectre transition
tables in the Portable Puzzle Collection, commit
8291b0109dbc5d67042dea5b280dbb9905466bc1, file spectre-tables-auto.h.
D, F, G, J, L, P, S, X, Y denote Delta, Phi, Gamma, Theta, Lambda, Pi, Sigma,
Xi, Psi. A Gamma contains two physical tiles. The other types contain one.

Face, edge and vertex subdivisions below enumerate the fine cells in the
relative interior of a coarse cell. Thus a patch generated from one face
contains precisely its complete, interior edges and vertices. The minor
star marks are at corner 4 of each ordinary physical tile in the marked
hexagon representation, the 120-degree corner at vertex 7 in Kaplan's
generator (the major marks of A400813 are corner 3, Kaplan vertex 5).
Three such corners fill the full turn. Their triple has squared
circumradius 10 + 3√3, versus 10 + 5√3 for the major star. Checks: with
corner 4 this model gives the twelve OEIS terms a(0)..a(11) exactly, and an
exact construction of the supertiles in Z[ζ₁₂] (Kaplan's generator) puts
the centre of every minor star triple at vertex 7 of all three tiles.
No vertex type containing a Gamma sector matches the minor counts.
See also https://oeis.org/history?seq=A400814 and Tatham's numbered diagrams:
https://www.chiark.greenend.org.uk/~sgtatham/quasiblog/aperiodic-spectre/
-/

namespace OMA.S_oeis_a400814

inductive Hex where
  | D | F | G | J | L | P | S | X | Y
  deriving DecidableEq, Repr

abbrev Sector := Hex × ℕ
abbrev HalfEdge := ℕ × ℕ

inductive Cell where
  | face (tile : Hex)
  | edge (left right : Sector)
  | vertex (sectors : List Sector)
  deriving DecidableEq, Repr

def hexIndex : Hex → ℕ
  | .D => 0 | .F => 1 | .G => 2 | .J => 3 | .L => 4
  | .P => 5 | .S => 6 | .X => 7 | .Y => 8

def sectorLE (a b : Sector) : Bool :=
  hexIndex a.1 < hexIndex b.1 || (a.1 == b.1 && a.2 ≤ b.2)

def pairEdge (a b : Sector) : Cell :=
  if sectorLE a b then .edge a b else .edge b a

def insertSector (a : Sector) : List Sector → List Sector
  | [] => [a]
  | b :: bs => if sectorLE a b then a :: b :: bs else b :: insertSector a bs

def joinVertex (sectors : List Sector) : Cell :=
  .vertex (sectors.foldr insertSector [])

/-- The child marks in Tatham's position order from 0 through 7. -/
def children : Hex → List Hex
  | .D => [.F,.P,.G,.S,.X,.D,.F,.X]
  | .F => [.F,.P,.G,.S,.Y,.D,.F,.Y]
  | .G => [.F,.X,.G,.S,.P,.D,.J]
  | .J => [.F,.P,.G,.S,.Y,.D,.F,.P]
  | .L => [.F,.P,.G,.S,.Y,.D,.F,.X]
  | .P => [.F,.Y,.G,.S,.Y,.D,.F,.X]
  | .S => [.L,.P,.G,.S,.X,.D,.F,.X]
  | .X => [.F,.Y,.G,.S,.Y,.D,.F,.P]
  | .Y => [.F,.Y,.G,.S,.Y,.D,.F,.Y]

/-- Paired sides between children, omitting the eighth position in Gamma. -/
def adjacencies (t : Hex) : List (HalfEdge × HalfEdge) :=
  let pairs : List (HalfEdge × HalfEdge) :=
    [((0,0),(2,5)), ((0,1),(3,5)), ((0,2),(1,0)), ((1,1),(3,4)),
     ((2,2),(4,1)), ((2,3),(5,1)), ((2,4),(3,0)), ((3,1),(5,0)),
     ((3,2),(6,0)), ((4,0),(5,2)), ((5,4),(7,1)), ((5,5),(6,1)),
     ((6,2),(7,0))]
  pairs.filter (fun p => p.2.1 < (children t).length)

def across (t : Hex) (h : HalfEdge) : Option HalfEdge :=
  (adjacencies t).findSome? fun (a,b) =>
    if a == h then some b else if b == h then some a else none

def nextCorner (i : ℕ) := (i+1) % 6
def prevSide (i : ℕ) := (i+5) % 6

/-- The vertex at corner v of child i and all its other sectors within the
same coarse face. In a honeycomb vertex the other two incident hexagons
lie across the two sides ending at that corner. -/
def localVertex (t : Hex) (i v : ℕ) : List HalfEdge :=
  [(i,v)] ++ (across t (i,prevSide v)).toList ++
    ((across t (i,v)).map (fun (j,f) => (j,nextCorner f))).toList

def mark (t : Hex) (h : HalfEdge) : Sector :=
  ((children t)[h.1]?.getD .D, h.2)

/-- Child half-edges along the boundary, oriented in the parent direction.
The inflation reflects handedness. Cycles start at corner zero of the
parent. Removing position 7 changes the boundary of Gamma. -/
def boundary (t : Hex) : List HalfEdge :=
  if t == .G then
    [(4,2),(2,1),(2,0),(0,5),(0,4),(0,3),(1,5),(1,4),(1,3),(1,2),
     (3,3),(6,5),(6,4),(6,3),(6,2),(5,4),(5,3),(4,5),(4,4),(4,3)]
  else
    let cycle : List HalfEdge :=
      [(4,3),(4,2),(2,1),(2,0),(0,5),(0,4),(0,3),(1,5),(1,4),(1,3),(1,2),
       (3,3),(6,5),(6,4),(6,3),(7,5),(7,4),(7,3),(7,2),(5,3),(4,5),(4,4)]
    if t == .D || t == .S then cycle else cycle.drop 1 ++ cycle.take 1

def sideLengths : Hex → List ℕ
  | .D => [3,5,2,4,3,5] | .F => [2,5,2,4,4,5] | .G => [2,3,3,5,5,2]
  | .J => [2,5,2,6,2,5] | .L => [2,5,2,4,3,6] | .P => [2,3,4,4,3,6]
  | .S => [5,3,2,4,3,5] | .X => [2,3,4,6,2,5] | .Y => [2,3,4,4,4,5]

def sides (t : Hex) (i : ℕ) : List HalfEdge :=
  let lengths := sideLengths t
  ((boundary t).drop (lengths.take i).sum).take (lengths[i]?.getD 0)

/-- The sectors at the start of a child half-edge along a coarse boundary.
The start of a reflected subedge is its local vertex e+1. -/
def startSectors (t : Hex) (h : HalfEdge) : List Sector :=
  (localVertex t h.1 (nextCorner h.2)).map (mark t)

def cornerSectors (s : Sector) : List Sector :=
  ((sides s.1 s.2).head?.map (startSectors s.1)).getD []

def insideFace (t : Hex) : List Cell :=
  let tiles := children t
  let edges := (adjacencies t).map (fun (a,b) => pairEdge (mark t a) (mark t b))
  let vertices := (List.range tiles.length).flatMap fun i =>
    (List.range 6).filterMap fun v =>
      let ss := localVertex t i v
      -- The smallest child index contributes each complete vertex once.
      if ss.length == 3 && ss.all (fun s => i ≤ s.1)
      then some (joinVertex (ss.map (mark t))) else none
  tiles.map Cell.face ++ edges ++ vertices

def insideEdge (a b : Sector) : List Cell :=
  let left := sides a.1 a.2
  let right := sides b.1 b.2
  let pairs := left.zip right.reverse
  let edges := pairs.map (fun (u,v) => pairEdge (mark a.1 u) (mark b.1 v))
  -- Omit both endpoints of the coarse edge from its vertex contribution.
  let lp := left.tail.map (startSectors a.1)
  let rp := (right.tail.map (startSectors b.1)).reverse
  edges ++ (lp.zip rp).map (fun (x,y) => joinVertex (x ++ y))

def expand : Cell → List Cell
  | .face t => insideFace t
  | .edge a b => insideEdge a b
  | .vertex ss => [joinVertex (ss.flatMap cornerSectors)]

/-- A vertex at which three ordinary hexagons meet at their minor marked corners. -/
def minor : Cell → Bool
  | .vertex ss => ss.length == 3 && ss.all (fun (t,i) => t != .G && i == 4)
  | _ => false

/-- Enumerate all relative-interior cells after n applications of the marked substitution. -/
def descendants : ℕ → Cell → List Cell
  | 0, c => [c]
  | n+1, c => (expand c).flatMap (descendants n)

/-- Number of minor star triples in the n-fold inflation of one Delta Spectre. -/
def a (n : ℕ) : ℕ := (descendants n (.face .D)).countP minor

/-- The OEIS recurrence and ordinary generating function, with the denominator
cleared in the formal power series ring over the integers. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n →
      (a n : ℤ) = 13 * (a (n - 1) : ℤ) - 44 * (a (n - 2) : ℤ)
        + 28 * (a (n - 3) : ℤ) + 5 * (a (n - 4) : ℤ) - (a (n - 5) : ℤ)) ∧
    (let x := (PowerSeries.X : PowerSeries ℤ)
     PowerSeries.mk (fun n => (a n : ℤ)) *
       ((1 - x) * (1 - 8 * x + x ^ 2) * (1 - 4 * x - x ^ 2)) =
       2 * x ^ 3 * (5 + 3 * x)) := by
  sorry

end OMA.S_oeis_a400814
