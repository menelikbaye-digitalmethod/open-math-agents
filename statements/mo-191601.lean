import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Evaluating products of cyclotomic polynomials at roots of unity

Source: https://mathoverflow.net/questions/191601 (James Propp, 27 December 2014).
Credit: @yhay81

The question asks for conditions on a product `p` of cyclotomic polynomials with nonnegative
coefficients and on `n ≥ 1` under which `p(z)` is rational for every `n`th root of unity `z`
(examples: `Φ₅` with `n = 4` or `5`, and `Φ₅ Φ₆` with `n = 5` or `6`), and ideally a
permutation of a set of size `p(1)` whose powers have `|p(ζ^k)|` fixed points.

A comment on the question gives a general family: every polynomial
`(1 - x^(kn+1)) / (1 - x) = 1 + x + ... + x^(kn)` works for the given `n`. That claim is stated
here for every `n ≥ 1` and `k`: this polynomial is the product of the cyclotomic polynomials
`Φ_d` over the divisors `d ≠ 1` of `kn + 1`, its coefficients are nonnegative, and at every
complex `n`th root of unity `z` its value is the integer `kn + 1` if `z = 1` and `1` otherwise.

Not stated here: a full criterion for rationality, which the question leaves open, and the
requested permutation or linear map.
-/

namespace OMA.S_mo_191601

open Polynomial

/-- For `n ≥ 1`, the polynomial `1 + x + ... + x^(kn)` is a product of cyclotomic polynomials
with nonnegative coefficients whose value at each `n`th root of unity is rational. -/
theorem main :
    ∀ n k : ℕ, 0 < n →
      (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i) =
          ∏ d ∈ (k * n + 1).divisors.erase 1, cyclotomic d ℤ ∧
        (∀ m : ℕ, 0 ≤ (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i).coeff m) ∧
        ∀ z : ℂ, z ^ n = 1 →
          aeval z (∑ i ∈ Finset.range (k * n + 1), (X : ℤ[X]) ^ i) =
            if z = 1 then ((k * n + 1 : ℕ) : ℂ) else 1 := by
  sorry

end OMA.S_mo_191601
