import Mathlib

/-!
# A288222: Kimberling's bounds 0 < m - a(n)/n < 0, an empty range

Source: https://oeis.org/A288222
Credit: @ivillar

Status: false as stated (counterexample n = 1: no real number x satisfies 0 < x < 0), kept as the
target of a disproof.

A288222 (Clark Kimberling, Jun 19 2017), offset 1: positions of 1 in A288220; complement of
A288221; data 1, 6, 10, 13, 15, 20, 22, 28, 32, 35, 37, 41, ...
A288220: 1-limiting word of the mapping 00->1000, 10->010, starting with 00; data
1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, ...

Conjecture (as printed in the entry): a(n)/n -> 3.61..., and if m denotes this number, then
0 < m - a(n)/n < 0 for n >= 1.

Formalization: the word and its iterates are defined as in the statement of A288221 on main.
`step` is one pass of StringReplace with the rules 00 -> 1000 and 10 -> 010, `iter n` is the n-th
iterate starting with 00, and `W i`, letter i (0-indexed) of iterate 3(i + 1) + 1, is A288220
(the 1-limiting word is the limit of the iterates whose index is 1 more than a multiple of 3).
`a n` adds 1 to the 0-based index of the n-th 1 of `W`, so positions count from 1 as in the
entry. The limit is given only as 3.61..., so `main` asks for a real number m with
3.61 <= m < 3.62 such that a(n)/n tends to m and 0 < m - a(n)/n < 0 for every n >= 1, exactly as
printed. The range 0 < x < 0 is empty, so the statement fails already at n = 1, whatever the word
is; the printed upper bound is presumably a typo.
-/

namespace OMA.S_oeis_a288222

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 1000 and 10 -> 010 over a finite word, read
from the left: where 00 starts it is replaced by 1000, where 10 starts it is replaced by 010,
and any other letter is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 1 :: 0 :: 0 :: 0 :: step l
  | 1 :: 0 :: l => 0 :: 1 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A288220 (0-indexed): the 1-limiting word; letter i is read off iterate 3(i + 1) + 1. -/
def W (i : ℕ) : ℕ := (iter (3 * (i + 1) + 1)).getD i 0

/-- A288222(n): the position, counted from 1 as in the entry, of the n-th 1 of A288220. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Kimberling's conjecture as printed: a(n)/n tends to m = 3.61..., and 0 < m - a(n)/n < 0 for
n >= 1. -/
theorem main : ∃ m : ℝ, (3.61 ≤ m ∧ m < 3.62) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → 0 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 0 := by
  sorry

end OMA.S_oeis_a288222
