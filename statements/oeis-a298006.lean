import Mathlib

/-!
# A298006: solution b( ) of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n - 1

Source: https://oeis.org/A298006
Credit: @kristianstoyl

NAME: Solution b( ) of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n - 1,
where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, and (b(n)) is the increasing sequence of positive
integers not in (a(n)). Offset 0.
Data: 3, 4, 5, 6, 7, 9, 10, 12, 13, 15, 16, 18, 19, 20, 21, 23, 25, 26, 27, 28, 30, 32, 33, 34, 35, ...
(The solution a( ) is A297831: 1, 2, 8, 11, 14, 17, 22, 24, 29, 31, ...)

The conjecture stated here, from the comments of the entry (Clark Kimberling, Feb 09 2018):

  "Conjecture: 9/10 < a(n) - n*sqrt(2) < 3 for n >= 1."

Formalization notes.
* In the comment, "a(n)" is the n-th term of the entry A298006 itself, that is, the sequence called
  b( ) in the NAME (this is the only reading consistent with the data: b(n) grows like n*sqrt(2),
  while the solution a( ) of the equation grows like (2 + sqrt(2))*n). So the statement is
  9/10 < b(n) - n*sqrt(2) < 3 for every n >= 1.
* Complementary sequences are two strictly increasing sequences `a, b : ℕ → ℕ` of positive
  integers partitioning the positive integers: for every `m > 0`, `m ∈ Set.range a ↔ m ∉ Set.range b`.
  As in the statement of the sister entry A297831 (the solution a( ) of the same equation),
  `theorem main` quantifies over every pair `(a, b)` satisfying the complementarity condition, the
  initial values, and the equation for `n ≥ 2`; the entry notes that these determine the pair.
* The equation is stated in `ℤ` so that the subtractions are exact.

Data check: generating the pair from the equation (as in the Mathematica program of the entry)
reproduces the 25 DATA terms listed above, and 0.914 < b(n) - n*sqrt(2) < 2.622 for 1 <= n < 500000.
-/

namespace OMA.S_oeis_a298006

/-- Kimberling's conjecture for A298006: `9/10 < b(n) - n*sqrt(2) < 3` for `n ≥ 1`. -/
theorem main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 2 → b 0 = 3 → b 1 = 4 →
    (∀ n : ℕ, 2 ≤ n → (a n : ℤ) =
      (a 1 : ℤ) * (b (n - 1) : ℤ) - (a 0 : ℤ) * (b (n - 2) : ℤ) + 2 * (n : ℤ) - 1) →
    ∀ n : ℕ, 1 ≤ n →
      (9 / 10 : ℝ) < (b n : ℝ) - (n : ℝ) * Real.sqrt 2 ∧
      (b n : ℝ) - (n : ℝ) * Real.sqrt 2 < 3 := by
  sorry

end OMA.S_oeis_a298006
