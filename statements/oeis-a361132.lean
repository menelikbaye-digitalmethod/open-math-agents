import Mathlib

/-!
# OEIS A361132: growth of the constants c(k)

Source: https://oeis.org/A361132

Credit: @max-otc

Claim: with c(k) = Product_{primes p} (1 + Li_{-k}(1/p)) * (1 - 1/p), where Li_{-k}(x) = Sum_{j>=1} j^k x^j, the sequence log(log(c(k)))/k converges to a real constant as k tends to infinity.
Conventions: k is a natural number, the product runs over all primes (as a tprod over Nat.Primes), and the limit is taken along atTop.
Not stated here: the numerical value 'around 0.315' of the limit (vague).
-/

namespace OMA.S_oeis_a361132

/-- The constant c(k) = Product over primes p of (1 + Sum_{j>=1} j^k / p^j) * (1 - 1/p). -/
noncomputable def c (k : ℕ) : ℝ :=
  ∏' p : Nat.Primes,
    (1 + ∑' j : ℕ, ((j + 1 : ℝ) ^ k) / ((p : ℝ) ^ (j + 1))) * (1 - 1 / (p : ℝ))

theorem main : ∃ L : ℝ, Filter.Tendsto (fun k : ℕ => Real.log (Real.log (c k)) / (k : ℝ))
    Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a361132
