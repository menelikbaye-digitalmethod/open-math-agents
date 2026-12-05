import Mathlib

/-!
# OEIS A073645: a self-generating sequence of runs of consecutive integers

Source: https://oeis.org/A073645
Credit: Sudharsan Rajendiran

A073645 (offset 1): a(1) = 2 and, for all n ≥ 1, a(n) is the length of the n-th run of increasing
consecutive integers, with each run after the first starting with 1. So the sequence is
`2, 3 | 1, 2, 3 | 1 | 1, 2 | 1, 2, 3 | ...`: the first run is `2, 3` (of length a(1) = 2) and the
n-th run, for n ≥ 2, is `1, 2, ..., a(n)`.

Conjecture (stated on the OEIS page): let `P(k) = 1 + k/3 + k^2/2 + k^3/6`. Then a(n) = 3 if
n = P(k) for some k, a(n) = 2 if P(k-1) < n < P(k) for some k and P(k) - n = m(m+1)/2 for some m,
else a(n) = 1.

Formalization conventions: the sequence is built as a list: start from `[2, 3]` and at step `i`
(counting from 0) append the run `1, 2, ..., L[i+1]`, where `L[i+1]` (0-indexed) is a(i+2), the
length of run i+2; after `n` steps the list contains at least the first `n + 2` terms, and
`a n` is its entry at 0-indexed position `n - 1`. `P` is evaluated over `ℚ`, `k` and `m` range over
the natural numbers. The conjecture is stated for n ≥ 2: a(1) = 2 is the initial term fixed by the
definition (the formula with k = 0 would give 3 there); for all n ≥ 2 the three cases are stated as
a conjunction of implications.
-/

namespace OMA.S_oeis_a073645

/-- The list of terms after `k` generation steps: `[2, 3]`, then at step `i` append the run
`1, 2, ..., L[i+1]`. -/
def gen : ℕ → List ℕ
  | 0 => [2, 3]
  | k + 1 => gen k ++ List.range' 1 ((gen k).getD (k + 1) 0)

/-- A073645(n) for n ≥ 1 (offset 1). -/
def a (n : ℕ) : ℕ := (gen n).getD (n - 1) 0

/-- `P(k) = 1 + k/3 + k^2/2 + k^3/6`. -/
def P (k : ℕ) : ℚ := 1 + (k : ℚ) / 3 + (k : ℚ) ^ 2 / 2 + (k : ℚ) ^ 3 / 6

/-- The case a(n) = 2 of the conjecture: P(k-1) < n < P(k) for some k and P(k) - n = m(m+1)/2
for some m. -/
def caseTwo (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ P (k - 1) < n ∧ (n : ℚ) < P k ∧
    ∃ m : ℕ, P k - n = (m : ℚ) * (m + 1) / 2

theorem main :
    (∀ n : ℕ, 2 ≤ n → (∃ k : ℕ, (n : ℚ) = P k) → a n = 3) ∧
    (∀ n : ℕ, 2 ≤ n → caseTwo n → a n = 2) ∧
    (∀ n : ℕ, 2 ≤ n → (¬ ∃ k : ℕ, (n : ℚ) = P k) → ¬ caseTwo n → a n = 1) := by
  sorry

end OMA.S_oeis_a073645
