import Mathlib

/-!
# A298002: the complementary equation a(n) = a(1)*b(n) - a(0)*b(n-1) + 4*n: a(n) - n*L < 4 with L = 3 + sqrt(5)

Source: https://oeis.org/A298002
Credit: @kristianstoyl

A298002 (Clark Kimberling, Feb 08 2018), offset 0: "Solution of the complementary equation
a(n) = a(1)*b(n) - a(0)*b(n-1) + 4*n, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, b(2) = 5, and (b(n)) is the
increasing sequence of positive integers not in (a(n))." Data: 1, 2, 14, 19, 24, 29, 34, 39, 44, 49, 54, 61, ...

Comments of the entry: "The increasing complementary sequences a() and b() are uniquely determined by the
titular equation and initial values." and

  "Conjecture: a(n) - n*L < 4 for n >= 1, where L = 3 + sqrt(5)."

Conventions (the same form as the merged sister statements `oeis-a298000` and `oeis-a298001`, which treat the
equations with `+ 2*n` and `+ 3*n`):
- Complementary sequences are two strictly increasing sequences `a, b : ℕ → ℕ` (offset 0) that partition the
  positive integers: for every `m > 0`, `m ∈ Set.range a ↔ m ∉ Set.range b`.
- `main` quantifies over every pair `(a, b)` that is complementary, has the initial values of the title and
  satisfies the equation for all `n ≥ 2` (the first index at which the equation defines a new term; the
  entry's example computes `a(2) = 14` from it). By the entry such a pair is unique, so this is a statement
  about A298002.
- The equation is stated over the integers, so the subtraction is exact; `n - 1` is a natural-number
  subtraction, exact for `n ≥ 2`.
- The conclusion is the strict inequality of real numbers `a(n) - n * (3 + sqrt 5) < 4` for every `n ≥ 1`,
  with `Real.sqrt`.

Data check: generating the pair greedily from the initial values and the equation (b(n) = the next positive
integer not in a) reproduces all 56 DATA terms of A298002 (a(0) .. a(55)) and the complement
3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 18, 20 quoted in the entry; on these terms the largest value of
`a(n) - n*L` is 3.849....
-/

namespace OMA.S_oeis_a298002

theorem main : ∀ a b : ℕ → ℕ, StrictMono a → StrictMono b →
    (∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b)) →
    a 0 = 1 → a 1 = 2 → b 0 = 3 → b 1 = 4 → b 2 = 5 →
    (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = (a 1 : ℤ) * (b n : ℤ) - (a 0 : ℤ) * (b (n - 1) : ℤ) + 4 * (n : ℤ)) →
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) - (n : ℝ) * (3 + Real.sqrt 5) < 4 := by
  sorry

end OMA.S_oeis_a298002
