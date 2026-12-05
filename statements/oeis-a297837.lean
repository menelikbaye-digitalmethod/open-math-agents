import Mathlib

/-!
# A297837: Solution of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 4*n

Source: https://oeis.org/A297837
Credit: @VestigeClub

## The conjecture

OEIS A297837 (offset 0, data `1, 2, 13, 18, 23, 28, 33, 38, 43, 48, ...`) is the sequence `a(n)` from the complementary
equation `Solution of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 4*n`, with initial values `a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4`, where `(b(n))` is the increasing sequence
of positive integers not in `(a(n))`.

Conjecture: a(n) - (3 + sqrt(5))*n < 3 for n >= 1.

## Formalization notes

* Complementary sequences are two strictly increasing sequences `a, b : ℕ → ℕ` of positive
  integers partitioning the positive integers: for every `m > 0`, `m ∈ Set.range a ↔ m ∉ Set.range b`.
  Following the convention of sister complementary-equation entries, `theorem main` quantifies
  over every pair `(a, b)` satisfying the complementarity condition, initial values, and
  recurrence for `n ≥ 2`.
* The recurrence is stated in `ℤ` so that all subtractions are exact with no `ℕ` truncation.
-/

namespace OMA.S_oeis_a297837

theorem main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 2 → b 0 = 3 → b 1 = 4 →
    (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = (a 1 : ℤ) * (b (n - 1) : ℤ) - (a 0 : ℤ) * (b (n - 2) : ℤ) + 4 * (n : ℤ)) →
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) - (3 + Real.sqrt 5) * (n : ℝ) < 3 := by
  sorry

end OMA.S_oeis_a297837
