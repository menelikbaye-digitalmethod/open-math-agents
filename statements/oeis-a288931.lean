import Mathlib

/-!
# OEIS A288931: a(n)/n -> 3/2, and -1/2 < 3/2 - a(n)/n < 3/2

Source: https://oeis.org/A288931 (OEIS Foundation, CC BY-SA 4.0).

Entry (Clark Kimberling, Jun 25 2017), offset 1: Positions of 1 in A288929; complement of A288930.
Conjecture: a(n)/n -> 3/2, and -1/2 < m - a(n)/n < 3/2 for n >= 1.
Data: 1, 4, 5, 7, 8, 11, 12, 13, 14, 17, 18, 20, ...
A288929 (Clark Kimberling, Jun 25 2017): Fixed point of the mapping 00->1000, 10->10011, starting
with 00.
Data: 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1, ...

Formalization notes:
* `step` is one pass of StringReplace with the rules 00 -> 1000, 10 -> 10011 over a finite word:
  read from the left, where a left side starts it is replaced by its right side, and any other letter
  (a 0 before a 1, a 1 before a 1, or a final letter) is copied. The two left sides start with
  different letters, so the order in which the rules are tried does not matter.
* `iter n` is the n-th iterate, starting with 00 as in the entry. Letter i of the fixed point no
  longer changes from iterate i + 1 on (the longest common prefix of iterate k and the limit word has
  more than k letters), so `W i`, letter i of iterate i + 1, is letter i of the fixed point: `W` is
  A288929 indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th 1 of `W`, so positions count from 1 as in the entry;
  `Nat.nth` counts its argument from 0.
* The entry writes m in the bound without defining it; m is the limit just named, 3/2.
* `main` says that a(n)/n tends to the stated limit as a limit of real numbers, and gives the bound
  with the entry's strictness for every n >= 1, with a(n)/n a real quotient.
-/

namespace OMA.S_oeis_a288931

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 1000, 10 -> 10011 over a finite word, read from
the left; any letter at which no left side starts is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 1 :: 0 :: 0 :: 0 :: step l
  | 1 :: 0 :: l => 1 :: 0 :: 0 :: 1 :: 1 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A288929 (0-indexed): letter i of iterate i + 1. -/
def W (i : ℕ) : ℕ := (iter (i + 1)).getD i 0

/-- A288931(n): the position, counted from 1 as in the entry, of the n-th 1 of A288929. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n -> 3/2, and -1/2 < 3/2 - a(n)/n < 3/2. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (3 / 2)) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 / 2 < 3 / 2 - (a n : ℝ) / n ∧ 3 / 2 - (a n : ℝ) / n < 3 / 2 := by
  sorry

end OMA.S_oeis_a288931
