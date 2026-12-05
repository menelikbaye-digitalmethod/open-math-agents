import Mathlib

/-!
# A288468: Kimberling's limit 1.76... for the positions of 1 in A288466

Source: https://oeis.org/A288468
Credit: @ivillar

Status: false as stated (no two 1's of A288466 are adjacent, so a(n) >= 2n - 1 and a(n)/n cannot
tend to a number below 1.77), kept as the target of a disproof.

A288468 (Clark Kimberling, Jun 13 2017), offset 1: positions of 1 in A288466; complement of
A288467; data 2, 4, 6, 9, 11, 14, 17, 19, 22, 25, 27, 29, 33, 37, 40, 42, 45, 48, 50, 52, ...
A288466 (offset 1): fixed point of the mapping 00->0101, 1->010, starting with 00; data
0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, ... Its program: w[n] = StringReplace[w[n-1],
{00 -> 0101, 1 -> 010}] with w[0] = 00, and the word is read off w[11].

Conjecture (in the entry): lim_{n->inf} a(n)/n = 1.76..., and if m denotes this number, then
-1 < m - a(n)/n < 1 for n >= 1.

Formalization notes:
* `step` is one pass of StringReplace with the rules 00 -> 0101 and 1 -> 010 over a finite word:
  read from the left, where 00 starts it is replaced by 0101, a letter 1 is replaced by 010, and
  any other letter (a 0 before a 1, or a final 0) is copied. `iter n` is the n-th iterate,
  starting with 00.
* The iterates of even and of odd index form two different chains (iterate 1 is 0101, iterate 2
  is 00100010), and each iterate of odd index extends the previous one (checked up to iterate 13);
  the entry reads the word off the odd iterate w[11], and its data agree with them. So `W i`
  (0-indexed) is the value that letter i of the odd iterates takes for all large indices (0 if
  there is none); `getD` gives 0 beyond the end of an iterate.
* `a n` adds 1 to the 0-based index of the n-th 1 of `W`, so positions count from 1 as in the
  entry. The limit is given only as 1.76..., so `main` asks for a real number m with
  1.76 <= m < 1.77, the numbers whose decimal expansion starts 1.76, such that a(n)/n tends to m
  and -1 < m - a(n)/n < 1 for every n >= 1. This is the conjunction of both parts of the conjecture.
-/

namespace OMA.S_oeis_a288468

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 0101 and 1 -> 010 over a finite word, read
from the left: where 00 starts it is replaced by 0101, a letter 1 is replaced by 010, and any
other letter is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 1 :: 0 :: 1 :: step l
  | 1 :: l => 0 :: 1 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A288466 (0-indexed): letter i is the value that letter i of the iterates of odd index takes
from some odd iterate on (0 if there is no such value). -/
noncomputable def W (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ v K : ℕ, ∀ k : ℕ, K ≤ k → (iter (2 * k + 1)).getD i 0 = v then
    Classical.choose h else 0

/-- A288468(n): the position, counted from 1 as in the entry, of the n-th 1 of A288466. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n tends to a number m = 1.76..., and -1 < m - a(n)/n < 1 for
n >= 1. -/
theorem main : ∃ m : ℝ, (1.76 ≤ m ∧ m < 1.77) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - (a n : ℝ) / n ∧ m - (a n : ℝ) / n < 1 := by
  sorry

end OMA.S_oeis_a288468
