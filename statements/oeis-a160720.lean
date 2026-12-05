import Mathlib

/-!
# A160720: Number of ON cells at n-th stage in 2-dimensional cellular automaton

Source: https://oeis.org/A160720
Related: https://oeis.org/A159912, https://oeis.org/A267700, https://oeis.org/A266532

The cellular automaton of A160720 works on the vertices of the square grid `ℤ × ℤ`; the
neighbors of a cell are the four closest cells along the diagonals. At stage 0 all cells are
OFF; at stage 1 the single cell at the origin is turned ON; ON cells stay ON; at each later
stage a cell is turned ON if exactly one of its neighbors that are no further from the origin
(squared Euclidean distance at most its own) is ON.

The entry gives Omar E. Pol's formula (Jan 24 2016):
  `a(n) = 1 + 4 * A267700(n - 1) = 1 + 2 * (A159912(n) - n)` for `n ≥ 1`,
where `A159912(n) = sum_{i = 0}^{n - 1} 2^(A000120(i) + 1) - n`, and `A000120(i)` is the binary
weight of `i`. Equivalently, `a(n) = 1 + 4 * sum_{m = 1}^{n - 1} (2^wt(m) - 1)` for `n ≥ 1`.
Evaluated, `a(0..9) = 0, 1, 5, 9, 21, 25, 37, 49, 77, 81`.

Conventions: offset 0. `step` only examines neighbors of currently ON cells, which produces the
same new cells as examining all of `ℤ × ℤ` since a newly ON cell has at least one ON neighbor.
-/

namespace OMA.S_oeis_a160720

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

/-- A160720(n): total number of ON cells at stage `n`. -/
def a (n : ℕ) : ℕ := (on n).card

/-- A000120(n): binary weight (number of ones in the binary expansion of `n`). -/
def wt (n : ℕ) : ℕ := (Nat.digits 2 n).sum

/-- A159912(n): `2 * sum_{i < n} 2^wt(i) - n`. -/
def A159912 (n : ℕ) : ℕ :=
  2 * (∑ i ∈ Finset.range n, 2 ^ wt i) - n

/-- Omar E. Pol's formula for A160720: `a(n) = 1 + 2 * (A159912(n) - n)` for all `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 1 + 2 * (A159912 n - n) := by
  sorry

end OMA.S_oeis_a160720
