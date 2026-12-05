import Mathlib

/-!
# OEIS A319800: numbers equal to the sum of nphi over their nonunitary divisors

Source: https://oeis.org/A319800
Credit: Sudharsan Rajendiran

A319800 lists the numbers `k` such that `Σ nphi(d) = k`, the sum over the nonunitary divisors
`d` of `k`, where `nphi` is the nonunitary totient function A254503. The entry reports that Ligh
and Wall found several terms, showed that each term has a powerful part with at least 2 distinct
prime factors, and conjectured that the terms are only even. We state: every positive `k` with
this property is even.

Conventions: a divisor `d` of `k` is nonunitary when `gcd(d, k/d) ≠ 1`. The nonunitary totient
A254503 is the multiplicative function with `nphi(p) = p` and `nphi(p^e) = φ(p^e)` for `e > 1`,
written as a product over the prime factorization (so `nphi(1) = 1`).
-/

namespace OMA.S_oeis_a319800

/-- A254503: the nonunitary totient, multiplicative with `p ↦ p` and `p^e ↦ φ(p^e)` for
`e > 1`. -/
def nphi (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => if e = 1 then p else Nat.totient (p ^ e)

/-- The sum of `nphi(d)` over the nonunitary divisors `d` of `k`. -/
def nsum (k : ℕ) : ℕ :=
  ((k.divisors.filter fun d => Nat.gcd d (k / d) ≠ 1)).sum nphi

theorem main : ∀ k : ℕ, 1 ≤ k → nsum k = k → Even k := by
  sorry

end OMA.S_oeis_a319800
