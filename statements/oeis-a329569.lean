import Mathlib

/-!
# OEIS A329569: lexicographically earliest distinct sequence with nine prime sums in every six consecutive terms

Source: https://oeis.org/A329569
Credit: Sudharsan Rajendiran

A329569 is the lexicographically earliest sequence of distinct nonnegative numbers such that for all
`n >= 0`, exactly 9 of the sums `a(n+i) + a(n+j)`, `0 <= i < j < 6`, are prime. M. F. Hasler
conjectured (Feb 2020) that it is a permutation of the nonnegative integers.

Conventions: the OEIS offset is 0, so a sequence is `s : ℕ → ℕ` with `s n = a(n)`. The window
condition says that for every start `i`, exactly nine of the pairs `x < y` in `[0, 6)` have
`s (i + x) + s (i + y)` prime. Lexicographically earliest is taken among all infinite valid
sequences (the entry notes that the greedy choice must be corrected at `a(3)` and `a(4)` for the
sequence to continue, which this formulation builds in). Lexicographic order: `t` is smaller than
`s` if they agree below some index `k` and `t k < s k`. The conjecture is stated for every
lexicographically least valid sequence (there is at most one): it is a bijection of `ℕ`.
-/

namespace OMA.S_oeis_a329569

/-- The number of prime pairwise sums among the 6 consecutive terms `s i, ..., s (i + 5)`. -/
def primeSums (s : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.range 6 ×ˢ Finset.range 6).filter
    (fun p => p.1 < p.2 ∧ (s (i + p.1) + s (i + p.2)).Prime)).card

/-- `s` is a sequence of distinct nonnegative numbers with exactly nine prime pairwise sums in
every window of 6 consecutive terms. -/
def IsValid (s : ℕ → ℕ) : Prop :=
  Function.Injective s ∧ ∀ i, primeSums s i = 9

/-- Strict lexicographic order on sequences. -/
def LexLt (t s : ℕ → ℕ) : Prop :=
  ∃ k, (∀ i < k, t i = s i) ∧ t k < s k

/-- `s` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (s : ℕ → ℕ) : Prop :=
  IsValid s ∧ ∀ t, IsValid t → ¬ LexLt t s

theorem main : ∀ s : ℕ → ℕ, IsLexEarliest s → Function.Bijective s := by
  sorry

end OMA.S_oeis_a329569
