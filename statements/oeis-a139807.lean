import Mathlib

/-!
# OEIS A139807: distinct values of the product of (part - 1) over partitions of n

Source: https://oeis.org/A139807
Credit: Sudharsan Rajendiran

A139807(n) (offset 1) is the number of distinct values of `Product_{p part of P} (p - 1)` when `P`
ranges over all partitions of `n`. It was conjectured (and later proved by Max Alekseyev, May 2008)
that the g.f. is
`x/(1-x) + ((1-x^12)/((1-x^2)(1-x^5))) * 1/Product_{k>0} (1-x^(prime(k)+1))`.

We state the g.f. coefficientwise for every `n ≥ 1`: the coefficient of `x^n` in the infinite
product only depends on the factors with `prime(k) + 1 ≤ n`, so the infinite product is replaced by
the finite product over the primes `p ≤ n` (exact for the coefficient of `x^n`). Power series are
over `ℚ` and the quotients are written with inverses (all denominators have constant term 1).

Conventions: partitions are `Nat.Partition n`; parts are positive, so `p - 1` is ordinary natural
subtraction (a part `1` contributes a factor `0`).
-/

namespace OMA.S_oeis_a139807

/-- A139807(n): the number of distinct values of the product of `p - 1` over the parts `p` of a
partition of `n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).image fun P => (P.parts.map fun p => p - 1).prod).card

open PowerSeries in
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ((a n : ℚ) = PowerSeries.coeff n
        (X * (1 - X)⁻¹ + (1 - X ^ 12) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ *
          (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹)) := by
  sorry

end OMA.S_oeis_a139807
