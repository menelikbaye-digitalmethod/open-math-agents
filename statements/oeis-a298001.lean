import Mathlib

/-!
# A298001: Solution of the complementary equation a(n) = a(1)*b(n) - a(0)*b(n-1) + 3*n

Source: https://oeis.org/A298001
Credit: @VestigeClub

## The conjecture

OEIS A298001 (offset 0, data `1, 2, 12, 16, 20, 24, 28, 32, 36, 42, ...`) is the sequence `a(n)` from the complementary
equation `Solution of the complementary equation a(n) = a(1)*b(n) - a(0)*b(n-1) + 3*n`, with initial values `a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, b(2) = 5`, where `(b(n))` is the increasing sequence
of positive integers not in `(a(n))`.

Conjecture: a(n) - n*L < 4 for n >= 1, where L = (5 + sqrt(13))/2.

## Formalization notes

* Complementary sequences are two strictly increasing sequences `a, b : ℕ → ℕ` of positive
  integers partitioning the positive integers: for every `m > 0`, `m ∈ Set.range a ↔ m ∉ Set.range b`.
  Following the convention of sister complementary-equation entries, `theorem main` quantifies
  over every pair `(a, b)` satisfying the complementarity condition, initial values, and
  recurrence for `n ≥ 2`.
* The recurrence is stated in `ℤ` so that all subtractions are exact with no `ℕ` truncation.
-/

namespace OMA.S_oeis_a298001

theorem main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 2 → b 0 = 3 → b 1 = 4 → b 2 = 5 →
    (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = (a 1 : ℤ) * (b n : ℤ) - (a 0 : ℤ) * (b (n - 1) : ℤ) + 3 * (n : ℤ)) →
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) - (n : ℝ) * ((5 + Real.sqrt 13) / 2) < 4 := by
  sorry

end OMA.S_oeis_a298001
