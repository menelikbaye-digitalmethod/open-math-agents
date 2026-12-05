import Mathlib

/-!
# OEIS A329415: lexicographically earliest distinct sequence with exactly two prime sums in every seven consecutive terms

Source: https://oeis.org/A329415
Credit: Sudharsan Rajendiran

A329415 is the lexicographically earliest sequence of distinct positive numbers such that among the
pairwise sums of any seven consecutive terms there are exactly two prime sums (Eric Angelini and
Jean-Marc Falcoz, Nov 2019). M. F. Hasler conjectured (Nov 2019) that it is a permutation of the
positive integers.

Conventions: the OEIS offset is 1; here a sequence is `s : ℕ → ℕ` with `s 0 = a(1)`. The window
condition says that for every start `i`, exactly two of the pairs `x < y` in `[0, 7)` have
`s (i + x) + s (i + y)` prime. Lexicographic order: `t` is smaller than `s` if they agree below
some index `k` and `t k < s k`. The conjecture is stated for every lexicographically least valid
sequence (there is at most one, and the OEIS sequence is it): every positive integer occurs.
Distinctness is part of validity, so this is the permutation claim.
-/

namespace OMA.S_oeis_a329415

/-- The number of prime pairwise sums among the 7 consecutive terms `s i, ..., s (i + 6)`. -/
def primeSums (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.range 7 ×ˢ Finset.range 7).filter
    (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)).card

/-- `s` is a sequence of distinct positive numbers with exactly two prime pairwise sums in every
window of 7 consecutive terms. -/
def IsValid (s : ℕ → ℕ) : Prop :=
  (∀ n, 0 < s n) ∧ Function.Injective s ∧ ∀ i, primeSums s i = 2

/-- Strict lexicographic order on sequences. -/
def LexLt (t s : ℕ → ℕ) : Prop :=
  ∃ k, (∀ i < k, t i = s i) ∧ t k < s k

/-- `s` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (s : ℕ → ℕ) : Prop :=
  IsValid s ∧ ∀ t, IsValid t → ¬ LexLt t s

theorem main : ∀ s : ℕ → ℕ, IsLexEarliest s → ∀ m : ℕ, 0 < m → ∃ n, s n = m := by
  sorry

end OMA.S_oeis_a329415
