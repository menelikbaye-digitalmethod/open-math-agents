import Mathlib

/-!
# OEIS A289130: a(n)/n -> 5/3, and -4/3 < 5/3 - a(n)/n < 0

Source: https://oeis.org/A289130 (OEIS Foundation, CC BY-SA 4.0).

Entry (Clark Kimberling, Jun 28 2017), offset 1: Positions of 1 in A289128; complement of A289129.
Conjecture: a(n)/n -> 5/3..., and -4/3 < 5/3 - a(n)/n < 0 for n >= 1.
Data: 3, 6, 9, 10, 13, 15, 17, 20, 21, 23, 24, 26, ...
A289128 (Clark Kimberling, Jun 28 2017): Fixed point of the mapping 00->0010, 01->011, 10->010,
starting with 00.
Data: 0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, ...

Formalization notes:
* `step` is one pass of StringReplace with the rules 00 -> 0010, 01 -> 011, 10 -> 010 over a finite
  word: read from the left, where a left side starts it is replaced by its right side, and any other
  letter (a 1 before a 1, or a final letter) is copied. The three left sides are the three pairs other
  than 11, so the order in which the rules are tried does not matter.
* `iter n` is the n-th iterate, starting with 00 as in the entry. Letter i of the fixed point no
  longer changes from iterate i + 1 on (the longest common prefix of iterate k and the limit word has
  more than k letters), so `W i`, letter i of iterate i + 1, is letter i of the fixed point: `W` is
  A289128 indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th 1 of `W`, so positions count from 1 as in the entry;
  `Nat.nth` counts its argument from 0.
* The entry writes the limit as 5/3 followed by dots; the bound in the same sentence uses the exact
  fraction 5/3, so the limit is read as that fraction.
* `main` says that a(n)/n tends to the stated limit as a limit of real numbers, and gives the bound
  with the entry's strictness for every n >= 1, with a(n)/n a real quotient.
-/

namespace OMA.S_oeis_a289130

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 0010, 01 -> 011, 10 -> 010 over a finite word,
read from the left; any letter at which no left side starts is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: 0 :: step l
  | 0 :: 1 :: l => 0 :: 1 :: 1 :: step l
  | 1 :: 0 :: l => 0 :: 1 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A289128 (0-indexed): letter i of iterate i + 1. -/
def W (i : ℕ) : ℕ := (iter (i + 1)).getD i 0

/-- A289130(n): the position, counted from 1 as in the entry, of the n-th 1 of A289128. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n -> 5/3, and -4/3 < 5/3 - a(n)/n < 0. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (5 / 3)) ∧
    ∀ n : ℕ, 1 ≤ n →
      -4 / 3 < 5 / 3 - (a n : ℝ) / n ∧ 5 / 3 - (a n : ℝ) / n < 0 := by
  sorry

end OMA.S_oeis_a289130
