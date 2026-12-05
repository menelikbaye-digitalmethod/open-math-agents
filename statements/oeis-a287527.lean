import Mathlib

/-!
# A287527: a(n)/n -> m = 1.20..., and -1 < m - a(n)/n < 1

Source: https://oeis.org/A287527 (and https://oeis.org/A287372)
Credit: @xor2k

Entry (Clark Kimberling, Jun 17 2017), offset 1: Positions of 0 in A287372; complement of A287402.
Clark Kimberling, in the comment section of A287527:
  Conjecture: a(n)/n -> 1.20..., and if m denotes this number, then -1 < m - a(n)/n < 1 for n >= 1.
This one-sentence conjecture is the only claim of the entry; both linked parts are formalized.
A287372 (Clark Kimberling, Jun 17 2017), offset 1: 0-limiting word of the mapping 00->1000, 10->000,
starting with 00. Iterates of the mapping, starting with 00: 00, 1000, 0001000, 100000001000, ...
The 0-limiting word is the limit of the n-th iterates for even n.
Its program: w[n_] := StringReplace[w[n - 1], {00 -> 1000, 10 -> 000}] with w[0] = 00.

Formalization notes (same form as the merged sibling statements A287440 and A287551):
* `step` is one pass of StringReplace with the rules 00 -> 1000 and 10 -> 000 over a finite word:
  read from the left, where 00 starts it is replaced by 1000, where 10 starts it is replaced by 000,
  and any other letter is copied. The two left sides start with different letters, so the order in
  which the rules are tried does not matter.
* `iter n` is the n-th iterate, starting with 00 as in the entry. The 0-limiting word is the limit
  of `iter (2k)`: iterate 2k is a prefix of iterate 2(k + 1) and has more than k letters, so letter
  i is the same in every iterate 2k with k >= i + 1 (shown in the proof), and `W i`, letter i of
  iterate 2(i + 1), is letter i of the 0-limiting word: `W` is A287372, indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th 0 of `W`, so positions count from 1 as in the entry;
  `Nat.nth` counts its argument from 0.
* The entry gives the limit only as 1.20..., so `main` asks for a real number m with
  1.20 <= m < 1.21, the numbers whose decimal expansion starts 1.20, such that a(n)/n tends to m as
  a limit of real numbers and -1 < m - a(n)/n < 1 for every n >= 1, with a(n)/n a real quotient.
  This is the conjunction of both parts of the conjecture.

Numerical check: a Python copy of the definitions gives
W = 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, ... and
a = 1, 2, 3, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, ...
(compared with DATA of A287372, A287527, A287402: identical for all 86, 66, 55 terms). Over the
first 10^6 terms a(n)/n lies in [1, 1.3] and |1.2040946 n - a(n)| < 4.7.
-/

namespace OMA.S_oeis_a287527

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 1000 and 10 -> 000 over a finite word, read
from the left: where 00 starts it is replaced by 1000, where 10 starts it is replaced by 000,
and any other letter is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 1 :: 0 :: 0 :: 0 :: step l
  | 1 :: 0 :: l => 0 :: 0 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A287372 (0-indexed): the 0-limiting word, the limit of the iterates whose index is even.
Letter i is the same in every iterate 2k with k >= i + 1, and it is read off iterate
2(i + 1). -/
def W (i : ℕ) : ℕ := (iter (2 * (i + 1))).getD i 0

/-- A287527(n): the position, counted from 1 as in the entry, of the n-th 0 of A287372. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 0) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n tends to a number m = 1.20..., and -1 < m - a(n)/n < 1
for n >= 1. -/
theorem main : ∃ m : ℝ, (1.20 ≤ m ∧ m < 1.21) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  sorry

end OMA.S_oeis_a287527
