import Mathlib

/-!
# OEIS A372127: lexicographically earliest sequence with a(2n+2) = lcm(a(2n+1), a(n+1))

Source: https://oeis.org/A372127
Credit: @max-otc

Claim: the lexicographically earliest sequence of distinct positive integers with
a(2n+2) = lcm(a(2n+1), a(n+1)) for all n > 0 is a permutation of the positive integers.
Conventions: offset 1, so a 0 is unused and all constraints concern indices ≥ 1.
'Lexicographically earliest' is encoded as: at the first index where a sequence b differs
from a, a is smaller. Injectivity is part of validity, so a permutation means surjective onto positives.
Not stated here: existence of the lexicographically earliest sequence (the claim is about any such sequence).
-/

namespace OMA.S_oeis_a372127

/-- Valid sequences: positive, distinct on indices ≥ 1, with a(2n+2) = lcm(a(2n+1), a(n+1)) for n ≥ 1. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < a n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → a m = a n → m = n) ∧
  (∀ n, 1 ≤ n → a (2 * n + 2) = Nat.lcm (a (2 * n + 1)) (a (n + 1)))

/-- `a` is valid and lexicographically least among all valid sequences. -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b → ∀ k, 1 ≤ k → (∀ i, 1 ≤ i → i < k → a i = b i) → a k ≤ b k

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ m, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a372127
