import Mathlib

/-!
# A154727: a pair of primes equidistant from n exists in row n for all n ≥ 4

Source: https://oeis.org/A154727

Credit: @max-otc

The claim is that for every n ≥ 4 there are primes p < n < q with p + q = 2n, so that p and q are equidistant from n.
The comment attaches this to the extended Goldbach conjecture. It is stated here as the existence claim itself, not as an implication from Goldbach.
Convention: a pair means two distinct primes p < n < q, as in the OEIS rows (e.g. row 8 is 3, 5, 11, 13).
Not stated here: the row-listing triangle itself, and the rows n ≤ 3, which are just n.
-/

namespace OMA.S_oeis_a154727

/-- For every n ≥ 4 there is a pair of primes p < n < q equidistant from n, i.e. p + q = 2n. -/
theorem main : ∀ n : ℕ, 4 ≤ n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < n ∧ n < q ∧ p + q = 2 * n := by
  sorry

end OMA.S_oeis_a154727
