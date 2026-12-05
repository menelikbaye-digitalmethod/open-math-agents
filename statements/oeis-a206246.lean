import Mathlib

/-!
# A206246: Numbers k such that the greatest prime divisor p of k^2+1 has the property that (p - k)^2 + 1 = p.

Source: https://oeis.org/A206246
Credit: @chmillera-hub

The entry records the conjecture that the set of these numbers is infinite.

The difference `p - k` can be negative, so the equation is stated over the integers. The first
terms are `1, 3, 7, 13, 21, 31, 43`. For example `31 ^ 2 + 1 = 2 * 13 * 37` and
`(37 - 31) ^ 2 + 1 = 37`, and `43 ^ 2 + 1 = 2 * 5 * 5 * 37` and `(37 - 43) ^ 2 + 1 = 37`.
-/

namespace OMA.S_oeis_a206246

/-- There are infinitely many `k` such that the greatest prime divisor `p` of `k ^ 2 + 1`
satisfies `(p - k) ^ 2 + 1 = p`. -/
theorem main : {k : ℕ | ∃ p : ℕ, p.Prime ∧ p ∣ k ^ 2 + 1 ∧
    (∀ q : ℕ, q.Prime → q ∣ k ^ 2 + 1 → q ≤ p) ∧
    ((p : ℤ) - (k : ℤ)) ^ 2 + 1 = (p : ℤ)}.Infinite := by
  sorry

end OMA.S_oeis_a206246
