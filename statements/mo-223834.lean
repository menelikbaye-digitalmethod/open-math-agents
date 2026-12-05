import Mathlib

/-!
# Converse to Kummer's criterion for singular cyclotomic integers

Source: https://mathoverflow.net/questions/223834
Logarithmic derivative convention: Coates and Sujatha, Cyclotomic Fields and
Zeta Values, equation (2.12), with X = 1 + T.
Credit: @Guria
-/

namespace OMA.S_mo_223834

open NumberField Polynomial

/-- For positive k, the kth derivative of log(f(exp t)) at zero.
Multiplying the coefficient of t^(k−1) in F′/F by (k−1)! recovers
the derivative, where F(t) = f(exp t). -/
noncomputable def kummerLog (f : ℤ[X]) (k : ℕ) : ℚ :=
  let F := f.eval₂ (Int.castRingHom (PowerSeries ℚ)) (PowerSeries.exp ℚ)
  ((k - 1).factorial : ℚ) *
    PowerSeries.coeff (k - 1) (PowerSeries.derivative ℚ F * F⁻¹)

/-- Does every irregular pair (p, 2i) admit a singular integer with nonzero
(p−2i)th Kummer logarithmic derivative modulo p? The polynomial f represents
the integer in the integral power basis of ζ. Its value at 1 is a unit
modulo p because 1 − ζ does not divide the integer. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime], Odd p →
    ∀ ζ : RingOfIntegers (CyclotomicField p ℚ), IsPrimitiveRoot ζ p →
    ∀ i : ℕ, 1 ≤ i → 2 * i ≤ p - 3 →
    (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num →
    ∃ f : ℤ[X], f.natDegree < p - 1 ∧
      let α := aeval ζ f
      ¬ (1 - ζ) ∣ α ∧
        (∃ J : Ideal (RingOfIntegers (CyclotomicField p ℚ)), Ideal.span {α} = J ^ p) ∧
        ¬ (p : ℤ) ∣ (kummerLog f (p - 2 * i)).num := by
  sorry

end OMA.S_mo_223834
