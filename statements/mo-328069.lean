import Mathlib

/-!
# Estimating the integral of a product of terms `cos(t log p)^α`

Source: https://mathoverflow.net/questions/328069

The question asks for a proof of the following proposition of A. Harper ('Sharp conditional upper
bound for moments of the Riemann zeta function'), which is a slight variant of Lemma 4 of
Radziwill's paper on Selberg's central limit theorem:

> Let `T` be large and let `n = p₁^α₁ ⋯ p_r^α_r`, where the `pᵢ` are distinct primes and `αᵢ ∈ ℕ`
> for all `i`. Then
> `∫_T^{2T} ∏ᵢ cos(t log pᵢ)^αᵢ dt = T f(n) + O(n)`,
> where `f(n) = 0` if any of the exponents `αᵢ` is odd, and otherwise
> `f(n) = ∏ᵢ (1 / 2^αᵢ) · αᵢ! / ((αᵢ / 2)!)²`.

Conventions used in the formal statement:

* `n` is a positive natural number. Its representation `n = p₁^α₁ ⋯ p_r^α_r` is the prime
  factorization: the `pᵢ` run over `n.primeFactors` (the distinct primes dividing `n`, `r` of them)
  and `αᵢ` is `n.factorization pᵢ`, which is at least `1`. For `n = 1` we have `r = 0`, the
  integrand is the empty product `1` and `f 1 = 1`.
* `t` is a real variable, `cos` and `log` are `Real.cos` and `Real.log`, and `cos(t log p)^α` is
  the `α`-th power of the real number `cos(t log p)`. The integrand is continuous, so the interval
  integral over `[T, 2T]` is the usual integral (no junk value from non-integrability).
* `f n` is the rational number given by the displayed formula, as a function of `n` through its
  prime factorization. In the factor `α! / ((α / 2)!)²` the exponent `α` is even, so the natural
  number division `α / 2` is exact (the factor is the central binomial coefficient of `α`).
  `f n = 0` as soon as one exponent is odd.
* 'T is large' is read as: there is an absolute constant `T₀` such that the claim holds for every
  `T ≥ T₀`. '`= T f(n) + O(n)`' is read as: there is an absolute constant `C` such that the
  absolute value of the difference is at most `C n`. Both constants are quantified before `T`
  and `n`, so they do not depend on `T`, `n`, the number `r` of primes, the primes or the exponents.
-/

namespace OMA.S_mo_328069

/-- The constant `f(n)` of the proposition, as a function of `n` through its prime factorization
`n = p₁^α₁ ⋯ p_r^α_r`: it is `0` if some exponent `αᵢ` is odd, and otherwise
`∏ᵢ (1 / 2^αᵢ) · αᵢ! / ((αᵢ / 2)!)²`. -/
def f (n : ℕ) : ℚ :=
  if ∀ p ∈ n.primeFactors, Even (n.factorization p) then
    ∏ p ∈ n.primeFactors,
      (1 / 2 ^ n.factorization p) *
        (((n.factorization p).factorial : ℚ) / (((n.factorization p / 2).factorial : ℚ) ^ 2))
  else 0

/-- Harper's proposition: for every positive integer `n`, with `n = p₁^α₁ ⋯ p_r^α_r` its prime
factorization, and every large `T`,
`∫_T^{2T} ∏ᵢ cos(t log pᵢ)^αᵢ dt = T f(n) + O(n)` with an absolute implied constant. -/
theorem main :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ n : ℕ, 0 < n →
      |(∫ t in T..(2 * T), ∏ p ∈ n.primeFactors, Real.cos (t * Real.log p) ^ n.factorization p)
          - T * (f n : ℝ)| ≤ C * n := by
  sorry

end OMA.S_mo_328069
