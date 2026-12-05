import Mathlib

/-!
# OEIS A289012: a(n)/n -> sqrt 2, and -1 < sqrt 2 - a(n)/n < -1 + sqrt 2

Source: https://oeis.org/A289012 (OEIS Foundation, CC BY-SA 4.0).

Entry (Clark Kimberling, Jun 26 2017), offset 1: Positions of 0 in A289011; complement of A289013.
Conjecture: a(n)/n -> sqrt(2), and -1 < sqrt(2) - a(n)/n < -1 + sqrt(2) for n >= 1.
Data: 1, 2, 4, 6, 7, 9, 10, 11, 12, 14, 15, 17, ...
A289011 (Clark Kimberling, Jun 26 2017): Fixed point of the mapping 00->0010, 01->001, 10->100,
starting with 00.
Data: 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, ...

Formalization notes:
* `step` is one pass of StringReplace with the rules 00 -> 0010, 01 -> 001, 10 -> 100 over a finite
  word: read from the left, where a left side starts it is replaced by its right side, and any other
  letter (a 1 before a 1, or a final letter) is copied. The three left sides are the three pairs other
  than 11, so the order in which the rules are tried does not matter.
* `iter n` is the n-th iterate, starting with 00 as in the entry. Letter i of the fixed point no
  longer changes from iterate i + 1 on (the longest common prefix of iterate k and the limit word has
  more than k letters), so `W i`, letter i of iterate i + 1, is letter i of the fixed point: `W` is
  A289011 indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th 0 of `W`, so positions count from 1 as in the entry;
  `Nat.nth` counts its argument from 0.
* `main` says that a(n)/n tends to the stated limit as a limit of real numbers, and gives the bound
  with the entry's strictness for every n >= 1, with a(n)/n a real quotient.
-/

namespace OMA.S_oeis_a289012

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 0010, 01 -> 001, 10 -> 100 over a finite word,
read from the left; any letter at which no left side starts is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: 0 :: step l
  | 0 :: 1 :: l => 0 :: 0 :: 1 :: step l
  | 1 :: 0 :: l => 1 :: 0 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A289011 (0-indexed): letter i of iterate i + 1. -/
def W (i : ℕ) : ℕ := (iter (i + 1)).getD i 0

/-- A289012(n): the position, counted from 1 as in the entry, of the n-th 0 of A289011. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 0) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n -> sqrt 2, and -1 < sqrt 2 - a(n)/n < -1 + sqrt 2. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (Real.sqrt 2)) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < Real.sqrt 2 - (a n : ℝ) / n ∧ Real.sqrt 2 - (a n : ℝ) / n < -1 + Real.sqrt 2 := by
  sorry

end OMA.S_oeis_a289012
