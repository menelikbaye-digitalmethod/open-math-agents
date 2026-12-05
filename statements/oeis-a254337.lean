import Mathlib

/-!
# A254337: Lexicographically earliest distinct sequence with no prime consecutive sum

Source: https://oeis.org/A254337
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

Title: A254337: Lexicographically earliest sequence of distinct numbers such that no sum of
consecutive terms is prime.

Statement:
I conjecture that the sequence contains all even numbers > 2 and no odd number beyond 1.

Conventions:
- Sequences are 0-indexed (`a : ℕ → ℕ`) of natural numbers; as in the OEIS entry (offset 0,
  data 0, 1, 8, 6, 10, ...), `0` is allowed and is the first term. "Beyond 1" means the only
  odd term is `1`, so the conjectured set of terms is `{0, 1}` together with the even numbers `> 2`.
- Sums of consecutive terms include single-term sums (`i ≤ j`), so no term itself is prime
  (in particular `2` does not appear).
-/

namespace OMA.S_oeis_a254337

/-- A sequence of distinct natural numbers with no prime sum of consecutive terms. -/
def IsValid (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧
  ∀ i j : ℕ, i ≤ j → ¬ Nat.Prime (∑ k ∈ Finset.Icc i j, a k)

/-- `a` is the lexicographically earliest valid sequence. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  IsValid a ∧
  ∀ n m : ℕ, m < a n →
    (∃ k < n, a k = m) ∨ ∃ i ≤ n, Nat.Prime ((∑ k ∈ Finset.Ico i n, a k) + m)

theorem main :
    ∀ a : ℕ → ℕ, IsLexEarliest a → Set.range a = {0, 1} ∪ {m : ℕ | 2 < m ∧ Even m} := by
  sorry

end OMA.S_oeis_a254337
