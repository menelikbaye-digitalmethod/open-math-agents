import Mathlib

/-!
# A084761: primes with unique integer successive-gap ratios.

Source: https://oeis.org/A084761
Credit: @prbuckley

The sequence is the lexicographically earliest strictly increasing sequence of primes
a(1) = 2, a(2) = 3, a(3) = 5, … such that each successive difference ratio
`(a(n) - a(n-1)) / (a(n-1) - a(n-2))` (for n ≥ 3) is a positive integer, and these
ratios are all distinct. Equivalently, for n ≥ 3 the term a(n) is the smallest
prime greater than a(n-1) that makes that ratio a positive integer not already
attained at an earlier index.

A comment of Amarnath Murthy and Meenakshi Srikanth (the authors of the entry)
conjectures that every positive integer occurs as one of these ratios: for every
r ≥ 1 there is some k ≥ 3 with
`(a(k) - a(k-1)) / (a(k-1) - a(k-2)) = r`.
-/

namespace OMA.S_oeis_a084761

/-- The successive-gap ratio at index `n ≥ 3`. -/
def gapRatio (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (a n - a (n - 1)) / (a (n - 1) - a (n - 2))

/-- The gap `a (n-1) - a (n-2)` divides the next gap, so `gapRatio` is a positive integer. -/
def IntegerRatio (a : ℕ → ℕ) (n : ℕ) : Prop :=
  3 ≤ n ∧ (a (n - 1) - a (n - 2)) ∣ (a n - a (n - 1)) ∧ 0 < a (n - 1) - a (n - 2)

/-- The lexicographically earliest prime sequence with distinct integer gap ratios. -/
def IsA084761 (a : ℕ → ℕ) : Prop :=
  a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 5 ∧
  (∀ n, 0 < n → (a n).Prime) ∧
  (∀ n, 0 < n → a n < a (n + 1)) ∧
  (∀ n, 3 ≤ n → IntegerRatio a n) ∧
  (∀ n m, 3 ≤ n → 3 ≤ m → n ≠ m → gapRatio a n ≠ gapRatio a m) ∧
  ∀ n q, 4 ≤ n → q.Prime → a (n - 1) < q → q < a n →
    ¬ ((a (n - 1) - a (n - 2)) ∣ (q - a (n - 1)) ∧
      0 < a (n - 1) - a (n - 2) ∧
      ∀ k, 3 ≤ k → k < n →
        (q - a (n - 1)) / (a (n - 1) - a (n - 2)) ≠ gapRatio a k)

/-- Every positive integer occurs as a successive-gap ratio of this sequence. -/
theorem main :
    ∀ (a : ℕ → ℕ), IsA084761 a → ∀ r : ℕ, 0 < r → ∃ k, IntegerRatio a k ∧ gapRatio a k = r := by
  sorry

end OMA.S_oeis_a084761
