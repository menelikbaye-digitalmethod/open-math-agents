import Mathlib

/-!
# A297833: Solution of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n - 3

Source: https://oeis.org/A297833
Credit: @VestigeClub

## The conjecture

OEIS A297833 (offset 0, data `1, 2, 6, 9, 14, 16, 21, 23, 26, 29, ...`) is the sequence `a(n)` from the complementary
equation `Solution of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n - 3`, with initial values `a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4`, where `(b(n))` is the increasing sequence
of positive integers not in `(a(n))`.

Conjecture: -2 < a(n) - (2 + sqrt(2))*n <= 1 for n >= 1.

## Formalization notes

* Complementary sequences are two strictly increasing sequences `a, b : ℕ → ℕ` of positive
  integers partitioning the positive integers: for every `m > 0`, `m ∈ Set.range a ↔ m ∉ Set.range b`.
  Following the convention of sister complementary-equation entries, `theorem main` quantifies
  over every pair `(a, b)` satisfying the complementarity condition, initial values, and
  recurrence for `n ≥ 2`.
* The recurrence is stated in `ℤ` so that all subtractions are exact with no `ℕ` truncation.
-/

namespace OMA.S_oeis_a297833

theorem main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 2 → b 0 = 3 → b 1 = 4 →
    (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = (a 1 : ℤ) * (b (n - 1) : ℤ) - (a 0 : ℤ) * (b (n - 2) : ℤ) + 2 * (n : ℤ) - 3) →
    ∀ n : ℕ, 1 ≤ n → -2 < (a n : ℝ) - (2 + Real.sqrt 2) * (n : ℝ) ∧ (a n : ℝ) - (2 + Real.sqrt 2) * (n : ℝ) ≤ 1 := by
  sorry

end OMA.S_oeis_a297833
