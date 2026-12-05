import Mathlib

/-!
# OEIS A363011: indices of record highs in A362816

Source: https://oeis.org/A363011
Credit: Sudharsan Rajendiran

A362816 is the lexicographically earliest sequence (of positive integers) such that nowhere is a
term a(n) contained in an arithmetic progression of length greater than a(n); progressions are
terms at indices in arithmetic progression whose values form an arithmetic progression too
(possibly constant or decreasing). A362815 starts with 2, and a number is added if it does not
form any arithmetic progression p with numbers already in the sequence such that
length(p) > min(p). A363011 lists the indices of record highs in A362816.

The entry conjectures: only terms of A362815 appear in A362816, and the novel terms of A362816
(first occurrences) appear in ascending order. We state both, as a conjunction.

Conventions: sequences are 0-indexed (f 0 = a(1)). A progression in f is given by a start i,
an index step d >= 1 and a length L, with f (i + t d) = f i + t (f (i + d) - f i) over ℤ for
all t < L. A362815 is given by its greedy characterization (IsA362815 T determines T uniquely by
strong induction): x is in T iff x = 2, or x >= 3 and every progression x, x - e, ..., x - (L - 1) e
(e >= 1, L >= 2) whose other members lie in T has L <= x - (L - 1) e. The theorem is stated for
every lexicographically earliest valid sequence and every set with this characterization.
-/

namespace OMA.S_oeis_a363011

/-- f is valid: positive terms, and every term lies only in progressions of length at most
itself. -/
def Valid (f : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ f n) ∧
    ∀ i d L : ℕ, 1 ≤ d →
      (∀ t < L, (f (i + t * d) : ℤ) = f i + t * ((f (i + d) : ℤ) - f i)) →
        ∀ t < L, L ≤ f (i + t * d)

/-- a is the lexicographically earliest valid sequence (A362816). -/
def IsLexEarliest (a : ℕ → ℕ) : Prop :=
  Valid a ∧ ∀ c : ℕ → ℕ, Valid c → ∀ n, (∀ i < n, c i = a i) → a n ≤ c n

/-- The greedy characterization of the set of terms of A362815. -/
def IsA362815 (T : Set ℕ) : Prop :=
  ∀ x : ℕ, x ∈ T ↔
    (x = 2 ∨ (3 ≤ x ∧ ∀ e L : ℕ, 1 ≤ e → 2 ≤ L → (L - 1) * e < x →
      (∀ t, 1 ≤ t → t < L → x - t * e ∈ T) → L ≤ x - (L - 1) * e))

theorem main : ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ T : Set ℕ, IsA362815 T →
    (∀ n, a n ∈ T) ∧
      ∀ n m : ℕ, n < m → (∀ i < n, a i ≠ a n) → (∀ i < m, a i ≠ a m) → a n < a m := by
  sorry

end OMA.S_oeis_a363011
