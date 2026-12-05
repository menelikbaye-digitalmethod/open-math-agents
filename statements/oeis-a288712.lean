import Mathlib

/-!
# OEIS A288712: positions of 0 in the 1-limiting word of the mapping 00 -> 1000, 10 -> 00

Source: https://oeis.org/A288712 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

Entry (Clark Kimberling, Jun 2017), offset 1: Positions of 0 in A288711; complement of A288713.
Comment: Conjecture: a(n)/n -> -1 + sqrt(5), and if m denotes this number, then
-1 < m - a(n)/n < 1 for n >= 1.
A288711 (offset 1) is the 1-limiting word of the mapping 00 -> 1000, 10 -> 00, starting with 00.

Formalization notes:
* `step` is one application of the mapping, as in the entry's Mathematica program
  `StringReplace[w, {"00" -> "1000", "10" -> "00"}]`: the word is scanned from the left; at each
  position the factor 0,0 is replaced by 1,0,0,0 and the factor 1,0 by 0,0 (the scan then goes on
  after that factor), and a letter that starts neither factor is copied.
* `w k` is the k-th iterate, starting with w 0 = 00: 00, 1000, 001000, 1000001000, ... (the
  entry's list of iterates). The odd iterates 1000, 1000001000, ... start with 1 and each one
  extends the one before; their limit is the 1-limiting word A288711.
* `A288711 i` (i >= 1) is the i-th letter of that limit, read off the odd iterate `w (2 * i + 1)`,
  which has more than i letters. The first terms are 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, ...,
  the entry's data.
* `a n` is the n-th (n >= 1) position i >= 1 with A288711(i) = 0, counted from 1 as in the entry:
  `Nat.nth` of that set of positions at index n - 1. The first terms are
  2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, ..., the entry's data.
* `main` states both parts in the reals: a(n)/n tends to m = -1 + sqrt 5, and
  -1 < m - a(n)/n < 1 for every n >= 1.
-/

namespace OMA.S_oeis_a288712

open Filter Topology

/-- One application of the mapping 00 -> 1000, 10 -> 00, scanning from the left. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: t => 1 :: 0 :: 0 :: 0 :: step t
  | 1 :: 0 :: t => 0 :: 0 :: step t
  | x :: t => x :: step t
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def w : ℕ → List ℕ
  | 0 => [0, 0]
  | k + 1 => step (w k)

/-- A288711(i) for i >= 1: the i-th letter of the 1-limiting word, read off `w (2 * i + 1)`. -/
def A288711 (i : ℕ) : ℕ := (w (2 * i + 1)).getD (i - 1) 0

/-- A288712(n) for n >= 1: the position of the n-th 0 in A288711. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A288711 i = 0) (n - 1)

/-- Kimberling's conjecture. -/
theorem main :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (-1 + Real.sqrt 5)) ∧
      ∀ n : ℕ, 1 ≤ n →
        -1 < (-1 + Real.sqrt 5) - (a n : ℝ) / n ∧ (-1 + Real.sqrt 5) - (a n : ℝ) / n < 1 := by
  sorry

end OMA.S_oeis_a288712
