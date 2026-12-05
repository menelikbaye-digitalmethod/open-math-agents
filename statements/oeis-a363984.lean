import Mathlib

/-!
# OEIS A363984: supercongruences for a Legendre transform of A363983

Source: https://oeis.org/A363984
Credit: Sudharsan Rajendiran

A363984(n) = `Sum_{k = 0..n} (-1)^(n+k) binomial(n,k) binomial(n+k,k) A363983(k)` (offset 0), where
A363983(n) = `Sum_{k = floor((n+1)/2)..n} (-1)^(n+k) binomial(n,k) binomial(n+k-1,k) binomial(2k,n)`.
The entry (Peter Bala) conjectures that the sequence satisfies the pair of congruences
`u(n p^r - 1) ≡ u(n p^(r-1) - 1) (mod p^(3r))` and `u(n p^r) ≡ u(n p^(r-1)) (mod p^(3r))`,
both for all primes `p ≥ 5` and all positive integers `n` and `r`. We state both as a conjunction.

Conventions: all binomial coefficients here have nonnegative arguments except `binomial(-1, 0)`
for `n = k = 0` in A363983, which is `1`; we use `Nat.choose` with `n + k - 1` (truncated
subtraction gives `Nat.choose 0 0 = 1` in that case). Values are in `ℤ`.
-/

namespace OMA.S_oeis_a363984

/-- A363983(n) = Sum_{k = floor((n+1)/2)..n} (-1)^(n+k) C(n,k) C(n+k-1,k) C(2k,n). -/
def b (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc ((n + 1) / 2) n,
    (-1) ^ (n + k) * ((n.choose k * (n + k - 1).choose k * (2 * k).choose n : ℕ) : ℤ)

/-- A363984(n) = Sum_{k = 0..n} (-1)^(n+k) C(n,k) C(n+k,k) A363983(k). -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1) ^ (n + k) * ((n.choose k * (n + k).choose k : ℕ) : ℤ) * b k

theorem main :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      (a (n * p ^ r - 1) ≡ a (n * p ^ (r - 1) - 1) [ZMOD (p : ℤ) ^ (3 * r)]) ∧
      (a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [ZMOD (p : ℤ) ^ (3 * r)]) := by
  sorry

end OMA.S_oeis_a363984
