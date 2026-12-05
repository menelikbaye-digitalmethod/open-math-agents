import Mathlib

/-!
# OEIS A381658: positions of 1 are given by A092482

Source: https://oeis.org/A381658

Credit: @max-otc

Claim: for the lexicographically earliest sequence a (offset 1) of positive integers such that for each value t there is only one k with t = a(n) = a(n+k) = a(n+2k), a(n) = 1 exactly when n lies in A092482.
Conventions: a is indexed from 1 (index 0 is ignored). A092482 is the greedy set containing 1, 2, 3 and then each n with no x < y < n in the set with x + n = 2y, given as a characterizing property of a set S.
Lexicographic minimality is stated against all other valid sequences.
-/

namespace OMA.S_oeis_a381658

/-- A valid sequence (indices ≥ 1): positive terms, and every value has at most one common difference k of a 3-term progression of equal terms. -/
def Good (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → 0 < f n) ∧
  ∀ n m k k' : ℕ, 1 ≤ n → 1 ≤ m → 0 < k → 0 < k' →
    f n = f (n + k) → f (n + k) = f (n + 2 * k) →
    f m = f (m + k') → f (m + k') = f (m + 2 * k') →
    f n = f m → k = k'

/-- Lexicographically earliest valid sequence. -/
def LexEarliest (a : ℕ → ℕ) : Prop :=
  Good a ∧ ∀ b : ℕ → ℕ, Good b → ∀ n, 1 ≤ n → (∀ i, 1 ≤ i → i < n → b i = a i) → a n ≤ b n

/-- S is the set of A092482: greedy, containing 1,2,3, then n with no 3-term AP x<y<n in S. -/
def IsA092482 (S : Set ℕ) : Prop :=
  ∀ n, n ∈ S ↔ (1 ≤ n ∧ (n ≤ 3 ∨ ¬ ∃ x y, x ∈ S ∧ y ∈ S ∧ x < y ∧ y < n ∧ x + n = 2 * y))

theorem main : ∀ (a : ℕ → ℕ) (S : Set ℕ), LexEarliest a → IsA092482 S →
    ∀ n, 1 ≤ n → (a n = 1 ↔ n ∈ S) := by
  sorry

end OMA.S_oeis_a381658
