import Mathlib

/-!
# OEIS A376464: Apéry-like sum with crystal ball numbers A108625(n, n-k)

Source: https://oeis.org/A376464
Credit: Sudharsan Rajendiran

A376464 is defined by `a(n) = Sum_{k = 0..n} binomial(n, k)^2*binomial(n+k, k)^2*A108625(n, n-k)` (offset 0), where `A108625(n, k) = Sum_{i=0..k} C(n, i)^2 * C(n+k-i, k-i)`
is the square array of crystal ball sequences for the `A_n` lattices. The OEIS entry recalls that the
Apéry numbers A005259 satisfy the pair of supercongruences
1) `A005259(n*p^r) == A005259(n*p^(r-1)) (mod p^(3*r))` and
2) `A005259(n*p^r - 1) == A005259(n*p^(r-1) - 1) (mod p^(3*r))`
for all primes `p >= 5` and all positive integers `n` and `r`, and conjectures that the
present sequence satisfies the same pair of supercongruences. We state both as a conjunction.

Conventions: `a : ℕ → ℤ`; the congruences are `Int.ModEq` modulo `(p : ℤ) ^ (3 * r)`. Since `n, r ≥ 1`,
the indices `n * p^(r-1) - 1` are natural numbers and truncated subtraction is harmless.
-/

namespace OMA.S_oeis_a376464

/-- A108625(n, k): `Sum_{i=0..k} C(n, i)^2 * C(n+k-i, k-i)`. -/
def T (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), ((n.choose i : ℤ) ^ 2 * ((n + k - i).choose (k - i) : ℤ))

/-- A376464(n) = Sum_{k = 0..n} binomial(n, k)^2*binomial(n+k, k)^2*A108625(n, n-k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) ^ 2 * T n (n - k)

/-- The two conjectured supercongruences for A376464, for all primes `p ≥ 5` and `n, r ≥ 1`. -/
theorem main : ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)] ∧
    a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [ZMOD (p : ℤ) ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a376464
