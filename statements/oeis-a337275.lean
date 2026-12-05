import Mathlib

/-!
# OEIS A337275: 2*prime(n) appears in the Enots Wolley sequence A336957 for all n > 1, and 4 does not appear

Source: https://oeis.org/A337275

Credit: @max-otc

Claim: in the Enots Wolley sequence A336957, every 2*prime(n) with n > 1 appears, and 4 never appears.
Conventions: A336957 is the lexicographically earliest sequence (indices from 1) of distinct positive integers with
gcd(a(k), a(k-1)) > 1 and gcd(a(k), a(k-2)) = 1 for k > 2. It is formalized by the property `IsEarliest`
(valid, and lexicographically at most any other valid sequence). The value `a 0` is ignored.
prime(n) is `Nat.nth Nat.Prime (n-1)`.
Not stated here: the exact values of A337275 (the indices of appearance).
-/

namespace OMA.S_oeis_a337275

/-- Validity of a candidate sequence, indexed from 1. -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ k, 1 ≤ k → 0 < a k) ∧
  (∀ i j, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
  (∀ k, 3 ≤ k → 1 < Nat.gcd (a k) (a (k-1)) ∧ Nat.gcd (a k) (a (k-2)) = 1)

/-- `a` is valid and lexicographically earliest among valid sequences. -/
def IsEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b →
    (∀ k, 1 ≤ k → a k = b k) ∨
    ∃ m, 1 ≤ m ∧ (∀ j, 1 ≤ j → j < m → a j = b j) ∧ a m < b m

theorem main : ∀ a : ℕ → ℕ, IsEarliest a →
    (∀ n, 2 ≤ n → ∃ k, 1 ≤ k ∧ a k = 2 * Nat.nth Nat.Prime (n-1)) ∧
    (∀ k, 1 ≤ k → a k ≠ 4) := by
  sorry

end OMA.S_oeis_a337275
