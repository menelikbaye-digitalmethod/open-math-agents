import Mathlib

/-!
# A069994: Scaled odd Bernoulli polynomials at 1/6

Source: https://oeis.org/A069994
Credit: @jsnider3

Peter Bala, Mar 02 2015: Conjecturally, a(n) = 2 * the unsigned numerator of B(2*n - 1,1/6).
If true then this sequence is a bisection of 2*A158073.

## Conventions

* The offset is 1. At index n the degree is m = 2*n - 1. The sum defining
  a(n) expands Bala's formula 6^m B(m,1/6), including the degree-one case.
  Mathlib uses B₁ = -1/2. All terms are computed in the rationals.
* The word `unsigned` conflicts with the first term: B(1,1/6) = -1/3 and
  a(1) = -2. We use the signed numerator in lowest terms, as in the stated
  bisection: A158073 lists signed numerators starting at degree zero,
  and the odd degrees begin -1, 5, -85.
-/

namespace OMA.S_oeis_a069994

def a (n : ℕ) : ℚ :=
  let m := 2 * n - 1
  ∑ i ∈ Finset.range (m + 1), bernoulli i * (m.choose i : ℚ) * 6 ^ i

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = 2 * (((Polynomial.bernoulli (2 * n - 1)).eval (1 / 6 : ℚ)).num : ℚ) := by
  sorry

end OMA.S_oeis_a069994
