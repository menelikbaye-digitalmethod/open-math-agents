import Mathlib

/-!
# A387232: lexicographically earliest coprime up-down sequence

Source: https://oeis.org/A387232
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: lexicographically earliest infinite sequence of distinct positive numbers such that
`a(2*n) > a(2*n-1)` and `a(2*n) > a(2*n+1)` and all neighboring terms are coprime.
Data (offset 1): `1, 3, 2, 5, 4, 7, 6, 11, 8, 13, 9, 16, 15, 17, 10, 19, 12, 23, 14, 25, ...`

Conjecture (S. R. Shannon, comment in the entry): the sequence is a permutation of the positive
integers.

Formalization. Sequences are indexed from 0 here, so the OEIS term `a(n)` is `a (n - 1)` and the
peaks `a(2n)` of the entry sit at the odd indices `2 * i + 1`. `Valid a` collects the conditions
of the name (positive, distinct, every odd-indexed term larger than both neighbors, neighbors
coprime). `LexEarliest a` says that `a` is valid and precedes every other valid sequence in the
lexicographic order: at the first index where they differ, `a` is smaller. As the entry stresses,
the minimum is taken among infinite sequences. The terms are distinct by definition, so the
content of the conjecture is that every positive integer occurs. The first part of `main` states
that the lexicographically earliest sequence exists, so that the second part is not vacuous.
-/

namespace OMA.S_oeis_a387232

/-- The conditions of the name of A387232, for a sequence indexed from 0. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Function.Injective a ∧
  (∀ i, a (2 * i) < a (2 * i + 1) ∧ a (2 * i + 2) < a (2 * i + 1)) ∧
  ∀ n, Nat.Coprime (a n) (a (n + 1))

/-- `a` is the lexicographically earliest valid sequence. -/
def LexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b : ℕ → ℕ, Valid b → b ≠ a → ∃ n, (∀ i, i < n → a i = b i) ∧ a n < b n

/-- The lexicographically earliest valid sequence exists, and every positive integer occurs in
it. -/
theorem main : (∃ a, LexEarliest a) ∧
    ∀ a, LexEarliest a → ∀ m : ℕ, 0 < m → ∃ n, a n = m := by sorry

end OMA.S_oeis_a387232
