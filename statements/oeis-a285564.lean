import Mathlib

/-!
# OEIS A285564: a(n)/n -> m = 4.89..., and -1 < a(n)/n - m < 2

Source: https://oeis.org/A285564 (OEIS Foundation, CC BY-SA 4.0).

Entry (Clark Kimberling, Jun 04 2017), offset 1: Positions of 1 in A286939; complement of A285432.
Conjecture: lim{n->oo} a(n)/n = 4.89..., and if m denotes this number, then -1 < a(n)/n - m < 2 for
n >= 1.
Data: 3, 9, 12, 19, 25, 28, 31, 37, 40, 47, 53, 59, ...
A286939 (Clark Kimberling, Jun 04 2017): Fixed point of the mapping 00->001, 1->000, starting with
00.
Data: 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, ...

Formalization notes:
* `step` is one pass of StringReplace with the rules 00 -> 001, 1 -> 000 over a finite word: read
  from the left, where a left side starts it is replaced by its right side, and any other letter (a 0
  before a 1, or a final 0) is copied. The two left sides start with different letters, so the order
  in which the rules are tried does not matter.
* `iter n` is the n-th iterate, starting with 00 as in the entry. Letter i of the fixed point no
  longer changes from iterate i + 1 on (the longest common prefix of iterate k and the limit word has
  more than k letters), so `W i`, letter i of iterate i + 1, is letter i of the fixed point: `W` is
  A286939 indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th 1 of `W`, so positions count from 1 as in the entry;
  `Nat.nth` counts its argument from 0.
* The entry gives the limit only as 4.89..., so `main` asks for a real number m with 4.89 <= m <
  4.90, the numbers whose decimal expansion starts 4.89, such that a(n)/n tends to m as a limit of
  real numbers and the bound holds with the entry's strictness for every n >= 1, with a(n)/n a real
  quotient. This is the conjunction of both parts of the conjecture.
-/

namespace OMA.S_oeis_a285564

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 001, 1 -> 000 over a finite word, read from the
left; any letter at which no left side starts is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: step l
  | 1 :: l => 0 :: 0 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A286939 (0-indexed): letter i of iterate i + 1. -/
def W (i : ℕ) : ℕ := (iter (i + 1)).getD i 0

/-- A285564(n): the position, counted from 1 as in the entry, of the n-th 1 of A286939. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n -> m = 4.89..., and -1 < a(n)/n - m < 2. -/
theorem main : ∃ m : ℝ, (4.89 ≤ m ∧ m < 4.90) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n →
      -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 2 := by
  sorry

end OMA.S_oeis_a285564
