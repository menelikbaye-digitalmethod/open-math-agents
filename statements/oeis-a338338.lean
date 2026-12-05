import Mathlib

/-!
# OEIS A338338: lexicographically earliest sequence with all prime-multiple runs of length exactly 3

Source: https://oeis.org/A338338
Credit: @max-otc

Claim: the lexicographically earliest infinite sequence of distinct positive integers in which, for every prime p, every maximal run of consecutive multiples of p has length exactly 3, is a permutation of the positive integers.
Conventions: offset 1, so only indices n ≥ 1 matter. The sequence is characterized as the lexicographically least valid sequence, and the statement is about any such sequence. If none existed, the statement would be vacuous.
-/

namespace OMA.S_oeis_a338338

/-- `a` (indexed from 1) is a sequence of distinct positive integers where, for every prime p,
every maximal run of consecutive multiples of p has length exactly 3. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < a n) ∧ Set.InjOn a (Set.Ici 1) ∧
  ∀ p : ℕ, p.Prime → ∀ n, 1 ≤ n → p ∣ a n →
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ n ≤ m + 2 ∧ p ∣ a m ∧ p ∣ a (m + 1) ∧ p ∣ a (m + 2) ∧
      (m = 1 ∨ ¬ p ∣ a (m - 1)) ∧ ¬ p ∣ a (m + 3)

/-- `a` is the lexicographically least valid sequence (comparison on indices ≥ 1). -/
def LexLeast (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b →
    (∀ i, 1 ≤ i → a i = b i) ∨
    ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k

theorem main : ∀ a : ℕ → ℕ, LexLeast a → Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a338338
