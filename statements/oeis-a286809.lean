import Mathlib

/-!
# A286809: a(n)/n -> 2 and -2 < 2 - a(n)/n < 3 for the positions of 1 in A286807

Source: https://oeis.org/A286809
Credit: @ivillar

Status: open conjecture (Clark Kimberling, Jun 06 2017), as listed in the entry.

A286809 (offset 1, Clark Kimberling, Jun 06 2017): positions of 1 in A286807; complement of
A286808; data 3, 4, 6, 7, 9, 11, 13, 14, 16, 18, 20, ...

Comment of the entry: Conjecture: a(n)/n -> 2, and -2 < 2 - a(n)/n < 3 for n >= 1.

A286807 (offset 1, Clark Kimberling, Jun 05 2017): fixed point of the mapping 00->001, 1->101,
starting with 00. The program of A286809: w[n_] := StringReplace[w[n - 1], {00 -> 001, 1 -> 101}]
with w[0] = 00, and the word is read off w[11]; positions are counted from 1.

Formalization notes:
* `step` is one pass of StringReplace with the rules 00 -> 001 and 1 -> 101 over a finite word:
  read from the left, where 00 starts it is replaced by 001, a letter 1 is replaced by 101, and any
  other letter (a 0 not followed by 0, or a final 0) is copied. The two left sides start with
  different letters, so the order in which the rules are tried does not matter.
* `iter n` is the n-th iterate, starting with 00. Each iterate is a prefix of the next, and
  iterate i + 1 has more than i letters, so `W i`, letter i of iterate i + 1 (0 beyond the end), is
  letter i of the fixed point: `W` is A286807 indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th letter 1 of `W` (`Nat.nth` counts from 0), so
  positions count from 1 as in the entry.
* `main` is the conjunction of both parts of the conjecture: a(n)/n tends to 2 (as real numbers),
  and -2 < 2 - a(n)/n < 3 for every n >= 1, with a(n)/n a real quotient.
-/

namespace OMA.S_oeis_a286809

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 001 and 1 -> 101, read from the left. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: step l
  | 1 :: l => 1 :: 0 :: 1 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A286807, indexed from 0: letter i of iterate i + 1. -/
def W (i : ℕ) : ℕ := (iter (i + 1)).getD i 0

/-- A286809(n): the position, counted from 1, of the n-th letter 1 of A286807. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n -> 2, and -2 < 2 - a(n)/n < 3 for n >= 1. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 2) ∧
    ∀ n : ℕ, 1 ≤ n → -2 < 2 - (a n : ℝ) / n ∧ 2 - (a n : ℝ) / n < 3 := by
  sorry

end OMA.S_oeis_a286809
