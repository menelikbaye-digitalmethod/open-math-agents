import Mathlib

/-!
# OEIS A361683: least k such that tau(k) divides sigma_n(k) but not sigma(k)

Source: https://oeis.org/A361683
Credit: Sudharsan Rajendiran

A361683(n) (offset 2) is the least positive integer `k` such that `τ(k)` divides `σ_n(k)` but does
not divide `σ(k) = σ_1(k)`, or `-1` if no such `k` exists. Thomas Scheuerle conjectured
(Mar 22 2023):

1. `a(n)` is of the form `2^b * p1^c * p2^d * ... * pk^j` with `b > 0` and `A020639(n)` (the least
   prime factor of `n`) dividing `b * (c+1) * (d+1) * ... * (j+1)`, where `p1, ..., pk` are the
   distinct odd primes dividing `a(n)`.
2. For primes `q > p`, `a(q) > a(p)`.

Conventions: `a` is `ℤ`-valued, with the entry's value `-1` when no such `k` exists. Part 1 is stated
for those `n ≥ 2` with `a(n) ≠ -1` (a form statement about an existing value); part 2 is stated
literally with the `-1` convention, for all primes `p < q`. `τ(k)` is `k.divisors.card`,
`σ_m` is `ArithmeticFunction.sigma m`, and the least prime factor of `n` is `n.minFac`. The exponent
`b` is `k.factorization 2`, and the product runs over the odd prime factors of `k`.
-/

namespace OMA.S_oeis_a361683

/-- `k` is positive and `τ(k)` divides `σ_n(k)` but not `σ_1(k)`. -/
def P (n k : ℕ) : Prop :=
  0 < k ∧ k.divisors.card ∣ ArithmeticFunction.sigma n k ∧
    ¬ k.divisors.card ∣ ArithmeticFunction.sigma 1 k

open Classical in
/-- A361683(n): the least `k` with property `P n k`, or `-1` if none exists. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k, P n k then ((Nat.find h : ℕ) : ℤ) else -1

theorem main :
    (∀ n : ℕ, 2 ≤ n → a n ≠ -1 →
      ∃ k : ℕ, a n = (k : ℤ) ∧ 0 < k.factorization 2 ∧
        n.minFac ∣ k.factorization 2 * ∏ p ∈ k.primeFactors.erase 2, (k.factorization p + 1)) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → a p < a q) := by
  sorry

end OMA.S_oeis_a361683
