import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

/-!
# OEIS A194435: growth of the diagonal-seeded toothpick automaton

Omar E. Pol conjectures that stage 2^k + 1 adds exactly 16 segments for every k ≥ 1.
Stage zero is empty. At stage one four diagonals of length √2 run out from the
origin to (±1, ±1). The A194434 counts are cumulative, and A194435 counts additions.

Each exposed endpoint branches at 135 degrees from its incoming edge. Horizontal
and vertical unit segments alternate with unit-square diagonals. Meeting at a
lattice point is allowed. Crossing in the interiors of two diagonals is forbidden.
Competing proposals for the same undirected segment contribute a single segment.

The common growth rules below are adapted from @julianibarz’s A194433
formalization. That entry starts from four axial segments; its stages already
differ at n = 6, when A194433 adds 28 segments and A194435 adds 32.

The corresponding one-quadrant conjecture is recorded in A194445, with one
quarter of the additions made by the four-arm automaton.

Source: https://oeis.org/A194435 (Omar E. Pol; OEIS Foundation, CC BY-SA 4.0)
Seed and growth rules: https://oeis.org/A194434 and https://oeis.org/A194270
Prior Lean source: https://github.com/lefttosolve2/open-math-agents/blob/c0dc967b78dcc5eda23b12df513ac139c764d423/statements/oeis-a194433.lean
Credit: @sturdy4days
-/

namespace OMA.S_oeis_a194435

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

/-- Stage-1 seed of A194434: X of four diagonal toothpicks centered at the origin. -/
def initialCross : Finset Edge :=
  { mkEdge (0, 0) (1, 1),
    mkEdge (0, 0) (-1, 1),
    mkEdge (0, 0) (1, -1),
    mkEdge (0, 0) (-1, -1) }

/-- The A194434 structure of toothpicks and D-toothpicks after stage n. -/
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => initialCross
  | n + 2 => step (structureAt (n + 1))

/-- A194435(n): number of toothpicks and D-toothpicks added at stage n. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => initialCross.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card

theorem main : ∀ k : ℕ, 1 ≤ k → a (2 ^ k + 1) = 16 := by
  sorry

end OMA.S_oeis_a194435
