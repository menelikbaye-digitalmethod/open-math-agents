import Mathlib

/-!
# A320192: best partial sums of the reciprocal squares series

Source: https://oeis.org/A320192
Entry: Number of summation terms of the reciprocal integer squares series that gives the
best approximation to n terms of the Euler product for zeta(2).

Conjecture (from the entry, Comments): "Conjecture: It appears that for integer n the number
of summation terms of the reciprocal integer squares series that gives the best approximation
to Pi^2/6 - 1/n is n." [Andrew Howroyd, Nov 24 2018]

Formalization notes.
* `S m` is the sum of the first m terms of the series 1 + 1/4 + 1/9 + ..., that is
  `Sum_{k=1..m} 1/k^2`, computed in the rationals and cast to the reals.
* The entry measures the quality of an approximation by the distance |S m - r| (its PARI
  program picks the partial sum nearest to r). "The number of summation terms that gives the
  best approximation to r = Pi^2/6 - 1/n is n" is stated as: for every positive n, the n-term
  partial sum is strictly nearer to Pi^2/6 - 1/n than every partial sum with any other
  positive number m of terms. Strictness means n is the unique best choice, so it is the
  value given by the entry's program whatever its tie rule.
* n ranges over the positive integers (1/n must make sense).
* The entry also has a separate conjecture in its Formula section, a formula for a(n) in terms
  of the Euler product; that is a different claim and is not part of this statement.
-/

namespace OMA.S_oeis_a320192

/-- Sum of the first m terms of the reciprocal squares series, `Sum_{k=1..m} 1/k^2`. -/
def S (m : ℕ) : ℚ := ∑ k ∈ Finset.range m, 1 / ((k : ℚ) + 1) ^ 2

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, 1 ≤ m → m ≠ n →
    |(S n : ℝ) - (Real.pi ^ 2 / 6 - 1 / (n : ℝ))| <
      |(S m : ℝ) - (Real.pi ^ 2 / 6 - 1 / (n : ℝ))| := by
  sorry

end OMA.S_oeis_a320192
