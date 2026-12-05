import Mathlib

/-!
# OEIS A288225: a(n)/n -> m = 3.61..., and -1 < m - a(n)/n < 1

Source: https://oeis.org/A288225 (OEIS Foundation, CC BY-SA 4.0).

Entry (Clark Kimberling, Jun 22 2017), offset 1: Positions of 1 in A288223; complement of A288224.
Conjecture: a(n)/n -> 3.61..., and if m denotes this number, then -1 < m - a(n)/n < 1 for n >= 1.
Data: 2, 4, 10, 12, 17, 21, 24, 26, 32, 35, 37, 41, ...
A288223 (Clark Kimberling, Jun 19 2017): 2-limiting word of the mapping 00->1000, 10->010, starting
with 00.
Data: 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, ...

Formalization notes:
* `step` is one pass of StringReplace with the rules 00 -> 1000, 10 -> 010 over a finite word: read
  from the left, where a left side starts it is replaced by its right side, and any other letter (a 0
  before a 1, a 1 before a 1, or a final letter) is copied. The two left sides start with different
  letters, so the order in which the rules are tried does not matter.
* `iter n` is the n-th iterate, starting with 00 as in the entry. The 2-limiting word is the limit
  of the iterates n with n = 2 mod 3 (entry A288223). Along these iterates letter i no longer changes
  from iterate 3 i + 2 on, so `W i`, letter i of iterate 3 i + 2, is letter i of the limiting word:
  `W` is A288223 indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th 1 of `W`, so positions count from 1 as in the entry;
  `Nat.nth` counts its argument from 0.
* The entry gives the limit only as 3.61..., so `main` asks for a real number m with 3.61 <= m <
  3.62, the numbers whose decimal expansion starts 3.61, such that a(n)/n tends to m as a limit of
  real numbers and the bound holds with the entry's strictness for every n >= 1, with a(n)/n a real
  quotient. This is the conjunction of both parts of the conjecture.
-/

namespace OMA.S_oeis_a288225

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 1000, 10 -> 010 over a finite word, read from the
left; any letter at which no left side starts is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 1 :: 0 :: 0 :: 0 :: step l
  | 1 :: 0 :: l => 0 :: 1 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A288223 (0-indexed): letter i of iterate 3 i + 2. -/
def W (i : ℕ) : ℕ := (iter (3 * i + 2)).getD i 0

/-- A288225(n): the position, counted from 1 as in the entry, of the n-th 1 of A288223. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n -> m = 3.61..., and -1 < m - a(n)/n < 1. -/
theorem main : ∃ m : ℝ, (3.61 ≤ m ∧ m < 3.62) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  sorry

end OMA.S_oeis_a288225
