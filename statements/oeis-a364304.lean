import Mathlib

/-!
# OEIS A364304: a(n) = (7n)!(9n/2)!(5n/2)!/((5n)!(7n/2)!^2 n!^2)

Source: https://oeis.org/A364304
Credit: Sudharsan Rajendiran

A364304(n) = (7n)! (9n/2)! (5n/2)! / ((5n)! (7n/2)!^2 n!^2), where fractional factorials are defined
by the gamma function, `x! = Gamma(1 + x)`. The OEIS page states two conjectures:
1. `a(n) = Sum_{k=0..7n} (-1)^k binomial(7n+k, 7n-k) binomial(2k, k) binomial(2n-k, n)`;
2. the supercongruences `a(n p^r) == a(n p^(r-1)) (mod p^(3r))` hold for all primes `p ≥ 5` and all
   positive integers `n` and `r`.
We state both, as a conjunction.

Conventions: `a(n)` is defined as a real number through `Real.Gamma`. In conjecture 1 the upper
argument `2n - k` can be negative; `binomial(2n-k, n)` is the generalized binomial coefficient
`Ring.choose (2n - k : ℤ) n` (`= (2n-k)(2n-k-1)...(n-k+1)/n!`), the convention under which the
identity matches the data (with the truncated convention it fails for odd `n`). The other binomial
coefficients have nonnegative arguments and are `Nat.choose`. The congruence is stated as: the real
number `a(n p^r) - a(n p^(r-1))` equals `p^(3r)` times an integer.
-/

namespace OMA.S_oeis_a364304

/-- A364304(n) = (7n)! (9n/2)! (5n/2)! / ((5n)! (7n/2)!^2 n!^2) with `x! = Gamma(1 + x)`. -/
noncomputable def a (n : ℕ) : ℝ :=
  Real.Gamma (7 * n + 1) * Real.Gamma (9 * n / 2 + 1) * Real.Gamma (5 * n / 2 + 1) /
    (Real.Gamma (5 * n + 1) * Real.Gamma (7 * n / 2 + 1) ^ 2 * Real.Gamma (n + 1) ^ 2)

/-- The conjectured sum
`Sum_{k=0..7n} (-1)^k binomial(7n+k, 7n-k) binomial(2k, k) binomial(2n-k, n)`. -/
def s (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (7 * n + 1),
    (-1) ^ k * ((7 * n + k).choose (7 * n - k) : ℤ) * ((2 * k).choose k : ℤ) *
      Ring.choose (2 * (n : ℤ) - k) n

theorem main :
    (∀ n : ℕ, a n = (s n : ℝ)) ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
        ∃ m : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = (p : ℝ) ^ (3 * r) * m := by
  sorry

end OMA.S_oeis_a364304
