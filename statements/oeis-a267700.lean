import Mathlib

/-!
# A267700: "Tree" sequence in a 90-degree sector of the cellular automaton of A160720.

Source: https://oeis.org/A267700

The conjecture formalized here, in the formula section of A267700 (Gus Wiseman, Mar 31 2019):
  (Conjecture) a(n) = A267610(n) + n.
The same relation is recorded in A267610 as "Conjecture: a(n) = A267700(n) - n". The other
conjectures in the entry (the 120-degree sector of A266532, partial sums of A038573, and
Conjectures 1 and 2 of the formula section) are not formalized here.

Conventions:
* The cellular automaton of A160720 works on the cells (vertices) of the square grid ℤ × ℤ; the
  neighbors of a cell are the four closest cells along the diagonals. At stage 0 all cells are
  OFF; at stage 1 the single cell at the origin is turned ON; ON cells stay ON; at each later
  stage a cell is turned ON if exactly one of its neighbors that are no further from the origin
  (squared Euclidean distance at most its own) is ON. Such a cell has an ON neighbor, so it is
  a neighbor of an ON cell: `step` only examines the neighbors of the ON cells, which gives the
  same new cells as examining all of ℤ × ℤ. `on k` is the set of ON cells at stage k, and
  `(on k).card` reproduces the terms of A160720 (0, 1, 5, 9, 21, 25, 37, 49, 77, ...).
* The four trees (one per diagonal spoke at the origin) lie in the four open quadrants (cells on
  the axes other than the origin never turn ON, by symmetry). Offset 0: a(n) is the number of
  ON cells with both coordinates positive at stage n + 1 of the automaton (the tree after its
  n-th stage), which equals (A160720(n+1) - 1)/4, the formula given in the entry; it reproduces
  the DATA 0, 1, 2, 5, 6, 9, 12, 19, 20, ...
* A267610(n) is the total number of OFF cells after n iterations of the Rule 182 elementary
  cellular automaton started from a single ON cell: the number of OFF cells among positions
  -k..k after k steps, summed over 0 ≤ k ≤ n (Wolfram's convention, as in the merged statement
  of oeis-a267610, whose definitions are reused here). It reproduces the DATA of A267610
  (0, 0, 2, 2, 4, 6, 12, 12, 14, ...).
* The conjecture is stated in ℤ for every n ≥ 0.
-/

namespace OMA.S_oeis_a267700

/-- The four diagonal neighbors of a cell of the square grid. -/
def nbrs (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(c.1 + 1, c.2 + 1), (c.1 + 1, c.2 - 1), (c.1 - 1, c.2 + 1), (c.1 - 1, c.2 - 1)}

/-- Squared Euclidean distance from the origin. -/
def dist2 (c : ℤ × ℤ) : ℤ := c.1 ^ 2 + c.2 ^ 2

/-- One stage of the automaton of A160720: a cell turns ON if exactly one of its neighbors that
are no further from the origin is ON. -/
def step (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S ∪ (S.biUnion nbrs).filter
    (fun c => ((nbrs c).filter (fun d => dist2 d ≤ dist2 c ∧ d ∈ S)).card = 1)

/-- The set of ON cells at stage `k` of the automaton of A160720. -/
def on : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | k + 2 => step (on (k + 1))

/-- A267700(n): the number of ON cells of the tree in the open first quadrant after its n-th
stage (stage n + 1 of the automaton). -/
def a (n : ℕ) : ℤ :=
  ((on (n + 1)).filter (fun c => 0 < c.1 ∧ 0 < c.2)).card

/-- The new value of a cell under the elementary cellular automaton with Wolfram rule number
`rule`, given the old values of its left neighbour, itself and its right neighbour. -/
def ruleOut (rule : ℕ) (l c r : Bool) : Bool :=
  rule.testBit (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- `cell rule t i` is the value of the cell at position `i` after `t` steps, starting from a
single ON cell at position 0 on an all-OFF background. -/
def cell (rule : ℕ) : ℕ → ℤ → Bool
  | 0 => fun i => decide (i = 0)
  | t + 1 => fun i => ruleOut rule (cell rule t (i - 1)) (cell rule t i) (cell rule t (i + 1))

/-- The number of ON cells among positions `-t..t` after `t` steps. -/
def onCount (rule t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * t + 1), if cell rule t ((j : ℤ) - t) then 1 else 0

/-- A267610(n): the total number of OFF cells among positions -k..k after k steps of Rule 182,
summed over 0 ≤ k ≤ n. -/
def A267610 (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), ((2 * k + 1 : ℤ) - onCount 182 k)

/-- Wiseman's conjecture: a(n) = A267610(n) + n for every n. -/
theorem main : ∀ n : ℕ, a n = A267610 n + n := by
  sorry

end OMA.S_oeis_a267700
