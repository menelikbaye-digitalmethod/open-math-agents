import Mathlib

/-!
# Möbius inversion of the Weierstrass Gamma product

Source: https://mathoverflow.net/questions/50327
Credit: @romechenko

The exponential correction removes the linear term in log Gamma.
The corrected factors are then absolutely summable near one.
Regrouping the Weierstrass factors by the product of their indices
leaves the factor at index one. The uncorrected product uses the
standard Möbius-sum form of the prime number theorem.
-/

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_50327

noncomputable def mobiusPartial (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)

noncomputable def gammaProduct (z : ℂ) (N : ℕ) : ℂ :=
  (1 + z) * ∏ n ∈ Finset.Icc 1 N,
    Complex.Gamma (1 + z / (n : ℂ)) ^ (ArithmeticFunction.moebius n)

noncomputable def correctedProduct (z : ℂ) (N : ℕ) : ℂ :=
  gammaProduct z N *
    Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z * (mobiusPartial N : ℂ))

theorem main :
    (∀ z : ℂ, (∀ n : ℕ, z ≠ -((n : ℂ) + 1)) →
      Tendsto (correctedProduct z) atTop (𝓝 (Complex.exp z)) ∧
      Tendsto (gammaProduct z) atTop (𝓝 (Complex.exp z))) ∧
    (∀ x : ℝ, -1 < x → x ≠ 0 →
      (Tendsto (gammaProduct (x : ℂ)) atTop (𝓝 (Complex.exp (x : ℂ))) ↔
        Tendsto mobiusPartial atTop (𝓝 0))) := by
  sorry

end OMA.S_mo_50327
