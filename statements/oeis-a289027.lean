import Mathlib

/-!
# A289027: Kimberling's bounds for the positions of 1 in A289025 fail at n = 1

Source: https://oeis.org/A289027
Credit: @ivillar

Status: false as stated (counterexample n = 1: a(1) = 3, and 2 + sqrt(2) - 3 = -1 + sqrt(2) is not
less than -1 + sqrt(2)), kept as the target of a disproof.

A289027 (Clark Kimberling, Jun 27 2017), offset 1: positions of 1 in A289025; complement of
A289026; data 3, 7, 10, 14, 16, 20, 23, 26, 30, 33, ...
A289025 (offset 1): fixed point of the mapping 00->0010, 01->010, 10->001, starting with 00; data
0, 0, 1, 0, 0, 0, 1, 0, 0, 1, ... Its program: w[n] = StringReplace[w[n-1], {00 -> 0010,
01 -> 010, 10 -> 001}] with w[0] = 00, and the word is read off w[11].

Conjecture (in the entry): a(n)/n -> 2 + sqrt(2), and -1 < 2 + sqrt(2) - a(n)/n < -1 + sqrt(2) for
n >= 1.

Formalization notes:
* `step` is one pass of StringReplace with the three rules over a finite word: read from the
  left, where 00, 01 or 10 starts it is replaced by 0010, 010 or 001, and any other letter (a 1
  before a 1, or a final letter) is copied. `iter n` is the n-th iterate, starting with 00.
* Here an iterate is not always a prefix of the next one (iterate 3 is 001000100101 and iterate 4
  starts 001000100100), but each letter of the iterates is eventually constant (letter i is
  constant from iterate i on, at least for i < 60), and the word A289025 is the word of these
  eventual letters. `W i` (0-indexed) is the eventual value of letter i of the iterates (and 0 if
  it had none); `getD` gives 0 beyond the end of an iterate.
* `a n` adds 1 to the 0-based index of the n-th 1 of `W`, so positions count from 1 as in the
  entry. `main` is the conjecture as printed: a(n)/n tends to 2 + sqrt 2 and
  -1 < 2 + sqrt 2 - a(n)/n < -1 + sqrt 2 for every n >= 1, with real quotients.
* The word starts 0, 0, 1 (every iterate from the first on starts 0010), so a(1) = 3, and the strict
  upper bound fails at n = 1, where 2 + sqrt 2 - a(1)/1 = -1 + sqrt 2.
-/

namespace OMA.S_oeis_a289027

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 0010, 01 -> 010 and 10 -> 001 over a finite
word, read from the left. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: 0 :: step l
  | 0 :: 1 :: l => 0 :: 1 :: 0 :: step l
  | 1 :: 0 :: l => 0 :: 0 :: 1 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A289025 (0-indexed): letter i is the value that letter i of the iterates takes from some
iterate on (0 if there is no such value). -/
noncomputable def W (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ v K : ℕ, ∀ k : ℕ, K ≤ k → (iter k).getD i 0 = v then Classical.choose h else 0

/-- A289027(n): the position, counted from 1 as in the entry, of the n-th 1 of A289025. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

/-- Kimberling's conjecture as printed: a(n)/n -> 2 + sqrt 2 and
-1 < 2 + sqrt 2 - a(n)/n < -1 + sqrt 2 for n >= 1. -/
theorem main : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (2 + Real.sqrt 2)) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < 2 + Real.sqrt 2 - (a n : ℝ) / n ∧
      2 + Real.sqrt 2 - (a n : ℝ) / n < -1 + Real.sqrt 2 := by
  sorry

end OMA.S_oeis_a289027
