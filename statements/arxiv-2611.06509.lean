import Mathlib

/-!
# The central coefficient of the pole-free counterexample

Xiaomin Tang, *Uniform localization and boundary corrections for two-node quiver
Coulomb branches*, Remark 7.5, the bar symmetry and leading term of the coefficient g.
https://arxiv.org/abs/2611.06509

The coefficient is fixed by inversion of the rational-function variable u.
Multiplication by the displayed regular denominator gives precisely the order-eight
monomial with leading coefficient x²/(a⁴b⁴), where x is the product of the four
source characters. The denominator has constant coefficient one, so the order is exact.
-/

namespace OMA.S_arxiv_2611_06509

open scoped Polynomial
open Finset

noncomputable def pairFactor {F : Type*} [Field F] (u r : F) : F :=
  (1 + u * r) * (1 + u⁻¹ * r)

noncomputable def coefficient {K : Type*} [Field K]
    (a b : K) (x : Fin 4 → K) (u : RatFunc K) : RatFunc K :=
  ∏ i, ((pairFactor u (RatFunc.C (a / x i))) *
    (pairFactor u (RatFunc.C (b / x i))))⁻¹

noncomputable def regularPair {K : Type*} [Field K] (r : K) : K[X] :=
  (1 + Polynomial.X * Polynomial.C r) * (1 + Polynomial.X * Polynomial.C r⁻¹)

noncomputable def regularDenominator {K : Type*} [Field K]
    (a b : K) (x : Fin 4 → K) : K[X] :=
  ∏ i, regularPair (a / x i) * regularPair (b / x i)

theorem main : ∀ {K : Type*} [Field K] (a b : K) (x : Fin 4 → K),
    a ≠ 0 → b ≠ 0 → (∀ i, x i ≠ 0) →
    let u : RatFunc K := RatFunc.X
    let q := regularDenominator a b x
    let c := (∏ i, x i) ^ 2 / (a ^ 4 * b ^ 4)
    coefficient a b x u⁻¹ = coefficient a b x u ∧
      q.eval 0 = 1 ∧ c ≠ 0 ∧
      coefficient a b x u * algebraMap K[X] (RatFunc K) q = RatFunc.C c * u ^ 8 := by
  sorry

end OMA.S_arxiv_2611_06509
