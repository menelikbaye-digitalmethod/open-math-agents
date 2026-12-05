import Mathlib

/-!
# A194443 — D-toothpicks in the narrow triangle

Omar E. Pol's conjectures give the number of new segments in the thirteen
generations surrounding each power of two. A194442 counts the cumulative
structure. A194443 starts with zero segments at stage zero.

The seed is the forward diagonal from (0,0) to (1,1). The boundary convention
is reconstructed from Pol's stage-32 and stage-64 drawings. The active wedge
about the diagonal satisfies x ≤ 2y and y ≤ 2x. Its initial backward endpoint stays fixed.
A branch from a boundary point may end outside the active wedge. Such a tip
cannot branch farther. Exposed eligible tips use the simultaneous 135-degree
branching and non-crossing rules of A194270. The edge representation and
intersection tests are shared with the registered model in upstream PR #53783.

Sources: https://oeis.org/A194443 and https://oeis.org/A194442
Growth rules: https://oeis.org/A194270
Stage illustrations: http://www.polprimos.com/imagenespub/poltp064.jpg
and http://www.polprimos.com/imagenespub/poltp066.jpg.
-- Credit: @sturdy4days
-/

namespace OMA.S_oeis_a194443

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

/-- Candidates from exposed endpoints in the active part of the narrow wedge.
The backward end of the initial diagonal stays fixed. -/
def rawCandidates (S : Finset Edge) : Finset Edge :=
  (vertices S).biUnion fun v =>
    let nbrs := neighbors S v
    if nbrs.card = 1 ∧ v ≠ (0, 0) ∧ v.1 ≤ 2*v.2 ∧ v.2 ≤ 2*v.1 then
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

/-- The initial forward diagonal of the narrow triangle. -/
def seed : Finset Edge := { mkEdge (0,0) (1,1) }

/-- The accumulated structure after the given number of stages. -/
def structureAt : ℕ → Finset Edge
  | 0 => ∅
  | 1 => seed
  | n + 2 => step (structureAt (n + 1))

/-- The number of segments added at a stage, with OEIS offset zero. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => seed.card
  | n + 2 => (addedEdges (structureAt (n + 1))).card

/-- The thirteen conjectures of A194443 in increasing order of the offset.
The lower bound on k in each clause is the bound given in the sequence entry. -/
theorem main :
    (∀ k : ℕ, 3 ≤ k → a (2^k - 6) = 2^(k-2)) ∧
    (∀ k : ℕ, 3 ≤ k → a (2^k - 5) = 2^(k-1)) ∧
    (∀ k : ℕ, 2 ≤ k → a (2^k - 4) = 2^k-4) ∧
    (∀ k : ℕ, 3 ≤ k → a (2^k - 3) = 2^(k-1)) ∧
    (∀ k : ℕ, 2 ≤ k → a (2^k - 2) = 2^(k-1)) ∧
    (∀ k : ℕ, 2 ≤ k → a (2^k - 1) = 3*2^(k-2)+1) ∧
    (∀ k : ℕ, a (2^k) = 2^k) ∧
    (∀ k : ℕ, 1 ≤ k → a (2^k + 1) = 4) ∧
    (∀ k : ℕ, 1 ≤ k → a (2^k + 2) = 4) ∧
    (∀ k : ℕ, 3 ≤ k → a (2^k + 3) = 8) ∧
    (∀ k : ℕ, 3 ≤ k → a (2^k + 4) = 12) ∧
    (∀ k : ℕ, 4 ≤ k → a (2^k + 5) = 16) ∧
    (∀ k : ℕ, 4 ≤ k → a (2^k + 6) = 16) := by
  sorry

end OMA.S_oeis_a194443
