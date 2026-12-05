import Mathlib

/-!
# OEIS A338619: lexicographically earliest sequence, exactly one non-coprime pair among three consecutive terms

Source: https://oeis.org/A338619
Credit: @max-otc

Claim: the lexicographically earliest sequence of distinct positive integers such that every three consecutive terms contain exactly one non-coprime pair is a permutation of the positive integers.
Conventions: offset 1, sequences are indexed by n ≥ 1 (the value at index 0 is ignored). The statement asserts that a lexicographically earliest valid sequence exists and that every such sequence is a bijection from the positive integers to themselves.
-/

namespace OMA.S_oeis_a338619

/-- `Valid a`: terms at indices ≥ 1 are positive and distinct, and for every n ≥ 1 exactly one of
the three pairs among a n, a (n+1), a (n+2) is not coprime. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < a n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → a m = a n → m = n) ∧
  (∀ n, 1 ≤ n →
    (if Nat.gcd (a n) (a (n+1)) ≠ 1 then 1 else 0) +
    (if Nat.gcd (a n) (a (n+2)) ≠ 1 then 1 else 0) +
    (if Nat.gcd (a (n+1)) (a (n+2)) ≠ 1 then 1 else 0) = 1)

/-- `LexMin a`: `a` is valid and lexicographically least (on indices ≥ 1) among valid sequences. -/
def LexMin (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b →
    (∀ i, 1 ≤ i → a i = b i) ∨
    ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k

theorem main : (∃ a, LexMin a) ∧
    ∀ a, LexMin a → Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a338619
