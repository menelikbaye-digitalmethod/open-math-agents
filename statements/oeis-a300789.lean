import Mathlib

/-!
# A300789: Heinz numbers of integer partitions whose Young diagram can be tiled by dominos.

Source: https://oeis.org/A300789
Credit: @xor2k

Gus Wiseman (Mar 12 2018), in the comments of A300789:
  This sequence is conjectured to be the Heinz numbers of integer partitions in which the odd
  parts appear as many times in even as in odd positions.

Conventions:
* An integer partition is a list y = [y_1, ..., y_k] of positive integers in nonincreasing order
  (`IsPartition`); the empty list is the empty partition. Its Heinz number is
  prime(y_1) * ... * prime(y_k) (comment of the entry), with prime(1) = 2, i.e.
  prime(m) = `Nat.nth Nat.Prime (m - 1)`.
* The Young diagram of y is the set of cells (i, j) with i < k and j < y_(i+1) (rows and columns
  counted from 0; row i has y_(i+1) cells). Two cells are adjacent when they differ by one in
  exactly one coordinate. A tiling by dominos is a partition of the diagram into two-cell sets of
  adjacent cells; it is encoded as a map f sending every cell of the diagram to an adjacent cell of
  the diagram with f (f c) = c (f c is the other cell of the domino of c; adjacency forces
  f c ≠ c, and the orbits {c, f c} are exactly the dominos).
* A300789 is the set of Heinz numbers of partitions whose Young diagram has a domino tiling; the
  sequence lists this set in increasing order (offset 1), so the conjecture is the equality of
  this set with the set of Heinz numbers of the balanced partitions.
* Positions are counted 1, ..., k along the list y in nonincreasing order. The programs of the
  entry list the parts in increasing order; reversing a list of length k maps position p to
  k + 1 - p, which either keeps or swaps the parity of every position, so the balance condition
  (equal numbers of odd parts at even and at odd positions) does not depend on this choice.

Numerical check: a Python copy of the definitions (tilings found by exhaustive search) gives
1, 3, 4, 7, 9, 10, 12, 13, 16, 19, 21, 22, 25, 27, 28, 29, 34, 36, 37, 39, ...;
compared with DATA: identical for all 63 terms of the entry, both for the tiling definition and
for the balanced-partition set; the two sets agree for all n < 1500.
-/

namespace OMA.S_oeis_a300789

/-- An integer partition: a nonincreasing list of positive integers. -/
def IsPartition (y : List ℕ) : Prop := y.Pairwise (· ≥ ·) ∧ ∀ m ∈ y, 0 < m

/-- The Heinz number prime(y_1) * ... * prime(y_k), with prime(1) = 2. -/
noncomputable def heinz (y : List ℕ) : ℕ := (y.map fun m => Nat.nth Nat.Prime (m - 1)).prod

/-- The Young diagram of y: the cells (i, j) with i < k and j < y_(i+1). -/
def youngDiagram (y : List ℕ) : Set (ℕ × ℕ) := {c | c.1 < y.length ∧ c.2 < y.getD c.1 0}

/-- Two cells of the grid are adjacent (share an edge). -/
def Adjacent (c d : ℕ × ℕ) : Prop :=
  (c.1 = d.1 ∧ (c.2 + 1 = d.2 ∨ d.2 + 1 = c.2)) ∨ (c.2 = d.2 ∧ (c.1 + 1 = d.1 ∨ d.1 + 1 = c.1))

/-- A set of cells can be tiled by dominos: it is a disjoint union of pairs of adjacent cells,
encoded by the map sending each cell to the other cell of its domino. -/
def DominoTileable (D : Set (ℕ × ℕ)) : Prop :=
  ∃ f : ℕ × ℕ → ℕ × ℕ, ∀ c ∈ D, f c ∈ D ∧ f (f c) = c ∧ Adjacent c (f c)

/-- A300789: Heinz numbers of integer partitions whose Young diagram can be tiled by dominos. -/
def A300789 : Set ℕ :=
  {n | ∃ y : List ℕ, IsPartition y ∧ heinz y = n ∧ DominoTileable (youngDiagram y)}

/-- The odd parts appear as many times in even as in odd positions (positions 1, ..., k;
the part at position i + 1 is `y.getD i 0`). -/
def OddPartsBalanced (y : List ℕ) : Prop :=
  ((Finset.range y.length).filter (fun i => Odd (y.getD i 0) ∧ Even (i + 1))).card =
    ((Finset.range y.length).filter (fun i => Odd (y.getD i 0) ∧ Odd (i + 1))).card

/-- Wiseman's conjecture: A300789 is the set of Heinz numbers of integer partitions in which the
odd parts appear as many times in even as in odd positions. -/
theorem main : A300789 = {n | ∃ y : List ℕ, IsPartition y ∧ heinz y = n ∧ OddPartsBalanced y} := by
  sorry

end OMA.S_oeis_a300789
