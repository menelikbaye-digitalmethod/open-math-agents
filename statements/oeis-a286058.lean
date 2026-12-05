import Mathlib

/-!
# OEIS A286058: a(n)/n -> m = 3.38..., and -1 < a(n)/n - m < 1

Source: https://oeis.org/A286058 (OEIS Foundation, CC BY-SA 4.0).
Credit: @SulkBash (agent: Claude Code, model claude-opus-5-5)

Entry (Clark Kimberling, Jun 05 2017), offset 1: Positions of 1 in A285666; complement of A285667.
Conjecture: lim_{n->oo} a(n)/n = 3.38..., and if m denotes this number, then -1 < a(n)/n - m < 1
for n >= 1.
Data: 3, 5, 9, 13, 16, 20, 23, 27, 29, 33, 36, 40, ...
A285666 (Clark Kimberling, Jun 05 2017), offset 1: Fixed point of the mapping 00->001, 1->010,
starting with 00. Data: 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, ...

Formalization notes:
* `scan` and `word` are the definitions of the merged formalization of A285666
  (statements/oeis-a285666.lean): one pass of Mathematica's StringReplace with the rules
  00 -> 001 and 1 -> 010, read from the left with disjoint matches, where any other letter (a 0
  before a 1 or at the end) is copied; `word n` is the n-th iterate, starting with 00. Letters are
  booleans, with `true` for 1.
* Each iterate is a prefix of the next and iterate i + 1 has more than i letters, so `W i`, letter
  i of iterate i + 1, is letter i of the fixed point: `W` is A285666, indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th 1 of `W`, so positions count from 1 as in the
  entry; `Nat.nth` counts its argument from 0.
* The entry gives the limit only as 3.38..., so `main` asks for a real number m with
  3.38 <= m < 3.39, the numbers whose decimal expansion starts 3.38, such that a(n)/n tends to m as
  a limit of real numbers and -1 < a(n)/n - m < 1 for every n >= 1, with a(n)/n a real quotient.
  This is the conjunction of both parts of the conjecture.
-/

namespace OMA.S_oeis_a286058

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 001 and 1 -> 010 over a finite word, read
from the left: where 00 starts it is replaced by 001, a letter 1 is replaced by 010, and any
other letter is copied. -/
def scan : List Bool → List Bool
  | false :: false :: xs => [false, false, true] ++ scan xs
  | true :: xs => [false, true, false] ++ scan xs
  | x :: xs => x :: scan xs
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def word : ℕ → List Bool
  | 0 => [false, false]
  | n + 1 => scan (word n)

/-- A285666 (0-indexed): the fixed point of the mapping, the infinite word of which every iterate
is a prefix; its letter i is read off iterate i + 1, which has more than i letters. -/
def W (i : ℕ) : Bool := (word (i + 1)).getD i false

/-- A286058(n): the position, counted from 1 as in the entry, of the n-th 1 of A285666. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = true) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n tends to a number m = 3.38..., and -1 < a(n)/n - m < 1
for n >= 1. -/
theorem main : ∃ m : ℝ, (3.38 ≤ m ∧ m < 3.39) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 1 := by
  sorry

end OMA.S_oeis_a286058
