import Mathlib

/-!
# OEIS A362623: a(n) < 3n for n > 68

Source: https://oeis.org/A362623
Credit: @max-otc

A362623 is the lexicographically earliest sequence of distinct positive terms (offset 1) such that for every n > 0, the initial decimal digit d of a(n) divides a(n+d).
Conjecture (Greathouse): for n > 68, a(n) < 3*n.
Conventions: the sequence is indexed from 1, and only values at indices n ≥ 1 matter. 'Lexicographically earliest' is expressed as minimality among all valid sequences, so the claim is made for any sequence that is lexicographically earliest.
-/

namespace OMA.S_oeis_a362623

/-- Leading decimal digit of a natural number (0 for 0). -/
def lead (x : ℕ) : ℕ := (Nat.digits 10 x).getLastD 0

/-- Validity: positive, distinct terms at indices ≥ 1, and the leading digit d of a(n) divides a(n+d). -/
def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < a n) ∧
  (∀ m n, 1 ≤ m → 1 ≤ n → m ≠ n → a m ≠ a n) ∧
  (∀ n, 1 ≤ n → lead (a n) ∣ a (n + lead (a n)))

/-- `a` is valid and lexicographically no larger than any valid sequence (on indices ≥ 1). -/
def LexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ b, Valid b →
    (∀ n, 1 ≤ n → a n = b n) ∨
    ∃ k, 1 ≤ k ∧ (∀ i, 1 ≤ i → i < k → a i = b i) ∧ a k < b k

theorem main : ∀ a : ℕ → ℕ, LexEarliest a → ∀ n, 68 < n → a n < 3 * n := by
  sorry

end OMA.S_oeis_a362623
