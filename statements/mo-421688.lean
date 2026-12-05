import Mathlib

/-!
# Finding when a certain product in a cyclotomic field is equal to one

Source: https://mathoverflow.net/questions/421688

For m ≥ 2 and integers a₀, …, aₘ₋₁ with sum zero, find exact relations among
the aₖ for the product of (1 + ζₘᵏ) raised to aₖ to equal one, where
ζₘ = exp(2πi/m).

Formalization notes

* The factors are indexed by the natural numbers below m. The exponent at the
  zero base must be zero, which is the condition on a at k = m/2 when m is even.
  Lean treats an exponent zero as producing one.
* Form two integer polynomials by taking respectively the positive and negative
  parts of the exponents on the factors 1 + Xᵏ. Subtract the second polynomial
  from the first and take the remainder on division by the monic cyclotomic
  polynomial Φₘ.
* The remaining relations require the first φ(m) coefficients of this remainder
  to be zero. All these tests use integer arithmetic and the input exponents.
-/

open Polynomial

namespace OMA.S_mo_421688

/-- The polynomial product for the nonnegative part of an exponent vector. -/
noncomputable def exponentProduct (m : ℕ) (a : ℕ → ℤ) : Polynomial ℤ :=
  ∏ k ∈ Finset.range m, (1 + X ^ k) ^ (a k).toNat

/-- The difference after clearing the negative powers, reduced modulo Φₘ. -/
noncomputable def relationRemainder (m : ℕ) (a : ℕ → ℤ) : Polynomial ℤ :=
  (exponentProduct m a - exponentProduct m (fun k => -a k)) %ₘ cyclotomic m ℤ

theorem main : ∀ (m : ℕ) (a : ℕ → ℤ), 2 ≤ m →
    (∑ k ∈ Finset.range m, a k) = 0 →
    let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m)
    (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ a k) = 1 ↔
      (∀ k : ℕ, k < m → 2 * k = m → a k = 0) ∧
      ∀ j : ℕ, j < m.totient → (relationRemainder m a).coeff j = 0 := by
  sorry

end OMA.S_mo_421688
