import Mathlib

/-!
# A065056: Partial sums of Recamán's sequence A005132

Source: https://oeis.org/A065056
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

Recamán's sequence: `R(0) = 0`; for `n > 0`, `R(n) = R(n-1) - n` if that number is nonnegative
and not already in the sequence, otherwise `R(n) = R(n-1) + n`
(0, 1, 3, 6, 2, 7, 13, 20, 12, 21, 11, ...). `a(n) = R(0) + ... + R(n)` (offset 0):
0, 1, 4, 10, 12, 19, 32, 52, 64, 85, 96, 118, ...

Conjecture (Benoit Cloitre, May 04 2020): `lim n-->oo a(n)/n^2` exists and is about 0.8...

Formalization notes:
* Recamán's sequence is built as a list: `recaman k = [R(0), ..., R(k)]`, each step appending
  the next term (membership in the list is the test "already in the sequence").
* The source gives the value of the limit only approximately, so the statement is the
  existence of the limit of `a(n)/n^2`.
-/

namespace OMA.S_oeis_a065056

/-- From `[R(0), ..., R(n-1)]` build `[R(0), ..., R(n)]`. -/
def step (l : List ℕ) : List ℕ :=
  let n := l.length
  let last := l.getLastD 0
  l ++ [if n ≤ last ∧ (last - n) ∉ l then last - n else last + n]

/-- `recaman k = [R(0), ..., R(k)]`. -/
def recaman : ℕ → List ℕ
  | 0 => [0]
  | (k + 1) => step (recaman k)

/-- Recamán's sequence A005132. -/
def R (n : ℕ) : ℕ :=
  (recaman n).getD n 0

/-- A065056(n) = `R(0) + ... + R(n)`. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), R k

/-- `a(n)/n^2` converges. -/
theorem main :
    ∃ c : ℝ, Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a065056
