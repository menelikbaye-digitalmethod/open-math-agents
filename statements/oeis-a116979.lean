import Mathlib

/-!
# A116979: Number of distinct representations of primorials as the sum of two primes.

Source: https://oeis.org/A116979

Let `g(2m) = A002375(m)` be the number of unordered representations of `2m` as a sum of two primes,
and let `P_n` be the `n`-th primorial (the product of the first `n` primes, A002110), which is even
for every `n >= 1`.

Conjecture (T. D. Noe): The basic shape of `g(x)` is `k * x / (log x)^2`, and each primorial
requires a larger value of `k = g(x) * (log x)^2 / x` than the previous one, i.e., for all `n >= 1`,
`g(P_n) * (log P_n)^2 / P_n < g(P_{n+1}) * (log P_{n+1})^2 / P_{n+1}`.
-/

namespace OMA.S_oeis_a116979

/-- The `n`-th primorial (A002110): the product of the first `n` prime numbers. -/
noncomputable def nthPrimorial (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The number of unordered representations of `m` as a sum of two primes
(for `m = 2k`, this is `g(2k) = A002375(k)`). -/
def goldbachCount (m : ℕ) : ℕ :=
  ((Finset.range (m / 2 + 1)).filter fun p => Nat.Prime p ∧ Nat.Prime (m - p)).card

/-- The Goldbach scaling factor `k(x) = g(x) * (log x)^2 / x`. -/
noncomputable def goldbachFactor (x : ℕ) : ℝ :=
  (goldbachCount x : ℝ) * (Real.log (x : ℝ)) ^ 2 / (x : ℝ)

/-- OEIS A116979 conjecture: each primorial `P_{n+1}` (`n ≥ 1`) requires a strictly larger
scaling factor `k` in `g(x) = k * x / (log x)^2` than the previous primorial `P_n`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      goldbachFactor (nthPrimorial n) < goldbachFactor (nthPrimorial (n + 1)) := by
  sorry

end OMA.S_oeis_a116979
