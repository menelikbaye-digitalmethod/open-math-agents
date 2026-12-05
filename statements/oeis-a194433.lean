import Mathlib

/-!
# A194433: Toothpicks and D-toothpicks added at stage n to A194432

Source: https://oeis.org/A194433
-- Credit: @julianibarz

Statement:
Conjecture: a(2^k + 1) = 16, if k >= 1.

Conventions:
- Offset is 0 (OEIS %O 0,2): a(0) = 0, a(1) = 4, a(2) = 8, a(3) = 16, a(4) = 16,
  a(5) = 16, a(6) = 28, a(7) = 48, a(8) = 32, a(9) = 16, a(10) = 32, ...
- A194432 is the D-toothpick cellular automaton on Z x Z starting with no segments
  at stage 0 and, at stage 1, a cross centered at the origin formed by 4 unit
  toothpicks joining (0, 0) to (1, 0), (-1, 0), (0, 1), and (0, -1).
- Each segment is an undirected grid edge: either a unit horizontal/vertical
  toothpick (length 1) or a diagonal D-toothpick across a unit grid cell (length
  sqrt(2)), canonically ordered as an Edge = Point x Point.
- An endpoint in the current structure S is exposed iff it has degree 1 in S.
  At stage n >= 2, from each exposed endpoint v with unique neighbor u, two
  candidate segments branch at 135 degrees to the incoming segment (turning +-45
  degrees from v - u): orthogonal segments branch into D-toothpicks and vice versa.
- Following the D-toothpick (second kind) non-overlapping and non-crossing rules
  shared with A194270, A194434, and A212008: segments may meet at endpoints
  (including existing vertices of degree >= 2), a segment proposed mutually from
  both of its exposed endpoints is placed once, and candidate segments that would
  duplicate an existing segment or cross an existing or same-stage diagonal in
  their interior are not placed (no half-D-toothpicks of length sqrt(2)/2).
- a(n) is the number of segments added at stage n (first differences of A194432).
-/

namespace OMA.S_oeis_a194433

/-- A point of the infinite square lattice Z x Z. -/
abbrev Point := ℤ × ℤ

/-- An undirected segment represented with its endpoints in canonical order. -/
abbrev Edge := Point × Point

/-- Lexicographic comparison on grid points used to canonicalize undirected edges. -/
def ptLe (u v : Point) : Bool :=
  u.1 < v.1 || (u.1 == v.1 && u.2 ≤ v.2)

/-- Canonical undirected edge joining u and v. -/
def mkEdge (u v : Point) : Edge :=
  if ptLe u v then (u, v) else (v, u)

/-- True iff e is a diagonal D-toothpick (both coordinates change). -/
def isDiag (e : Edge) : Bool :=
  e.1.1 != e.2.1 && e.1.2 != e.2.2

/-- For a diagonal D-toothpick across a unit cell, the unique crossing diagonal of that cell. -/
def oppDiag (e : Edge) : Edge :=
  mkEdge (e.1.1, e.2.2) (e.2.1, e.1.2)

/-- The two 45-degree forward turns from step direction d (135 degrees from the incoming edge). -/
def branchDirs (d : ℤ × ℤ) : List (ℤ × ℤ) :=
  if d.1 = 0 then [(1, d.2), (-1, d.2)]
  else if d.2 = 0 then [(d.1, 1), (d.1, -1)]
  else [(d.1, 0), (0, d.2)]

/-- All grid points appearing as endpoints of segments in S. -/
def vertices (S : Finset Edge) : Finset Point :=
  S.biUnion fun e => {e.1, e.2}

/-- Neighbors of v in the segment structure S. -/
def neighbors (S : Finset Edge) (v : Point) : Finset Point :=
  (S.filter fun e => e.1 = v ∨ e.2 = v).image fun e =>
    if e.1 = v then e.2 else e.1

/-- Candidate segments proposed from all exposed (degree-1) endpoints of S. -/
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 then
      nbrs.biUnion fun u =>
        let d := (v.1 - u.1, v.2 - u.2)
        (branchDirs d).toFinset.image fun nd =>
          mkEdge v (v.1 + nd.1, v.2 + nd.2)
    else ∅

/-- Candidates that neither duplicate an existing segment nor cross an existing diagonal. -/
def freeCandidates (S : Finset Edge) : Finset Edge :=
  (rawCandidates S).filter fun e =>
    e ∉ S ∧ ¬ (isDiag e = true ∧ oppDiag e ∈ S)

/-- New segments added in one stage (also rejecting pairs of same-stage crossing diagonals). -/
def addedEdges (S : Finset Edge) : Finset Edge :=
  let cands := freeCandidates S
  cands.filter fun e => ¬ (isDiag e = true ∧ oppDiag e ∈ cands)

/-- Advance the toothpick structure by one stage. -/
def step (S : Finset Edge) : Finset Edge :=
  S ∪ addedEdges S

/-- Stage-1 seed of A194432: cross of 4 unit toothpicks centered at the origin. -/
def initialCross : Finset Edge :=
  { mkEdge (0, 0) (1, 0),
    mkEdge (0, 0) (-1, 0),
    mkEdge (0, 0) (0, 1),
    mkEdge (0, 0) (0, -1) }

/-- The A194432 structure of toothpicks and D-toothpicks after stage n. -/
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => initialCross
  | n + 2 => step (structureAt (n + 1))

/-- A194433(n): number of toothpicks and D-toothpicks added at stage n. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => initialCross.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card

theorem main : ∀ k : ℕ, 1 ≤ k → a (2 ^ k + 1) = 16 := by
  sorry

end OMA.S_oeis_a194433
