import Mathlib

/-!
# OEIS A353010: excess exponent of m in the product of binomial coefficients, m in A276710

Source: https://oeis.org/A353010
Credit: Sudharsan Rajendiran

A353010(n) is the maximal `d` such that `Product_{k=0..m} binomial(m,k)` is divisible by `m^(m+d)`,
where `m = A276710(n)`, and A276710 lists the composite numbers `m` such that this product is
divisible by `m^(m-1)`. By definition `a(n) >= -1`; the entry conjectures that `a(n) >= 0`
(computationally verified up to `n = 10^7`).

Conventions: A276710 is unfolded inline. The conjecture `a(n) >= 0` for all `n` is equivalent to:
every composite `m` (i.e. `1 < m` and `m` not prime) with `m^(m-1)` dividing the product also has
`m^m` dividing the product.
-/

namespace OMA.S_oeis_a353010

/-- The product `Product_{k=0..m} binomial(m,k)`. -/
def binomProd (m : ℕ) : ℕ :=
  ∏ k ∈ Finset.range (m + 1), m.choose k

/-- Membership in A276710: `m` is composite and `m^(m-1)` divides `binomProd m`. -/
def InA276710 (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ m ^ (m - 1) ∣ binomProd m

theorem main : ∀ m : ℕ, InA276710 m → m ^ m ∣ binomProd m := by
  sorry

end OMA.S_oeis_a353010
