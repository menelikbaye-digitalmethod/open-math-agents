import Mathlib

/-!
# Transcendence of `∫ e^{-p(x)} dx` for even monic rational polynomials of degree at least 4

Source: https://mathoverflow.net/questions/226802
Credit: @ymontenegro

Question (MathOverflow 226802, 2015): "Let p be an even monic polynomial with rational coefficients
of degree at least 4. Can the integral ∫_{-∞}^∞ e^{-p(x)} dx be an algebraic number? Is anything
known about transcendency of such integrals?"

Formalization notes:
- `main` formalizes the negative answer to the first question: the integral of every admissible
  polynomial is transcendental. This file chooses that orientation; the second question also asks
  about partial transcendence results. The question is open. In the comments only `p = x⁴` and
  `p = x⁶` are settled, through `Γ(1/4)` and `Γ(1/6)`, and they are described as exponential
  periods about which little is known.
- "Even" means `p(-x) = p(x)`, that is, every odd-degree coefficient vanishes. Together with "monic"
  and degree at least 4, this forces an even degree with leading coefficient 1. So `e^{-p}` is
  integrable on `ℝ`, and the Bochner integral is the improper integral of the source.
- "Algebraic number" means algebraic over `ℚ`; the integral is a positive real number.
-/

namespace OMA.S_mo_226802

open Polynomial MeasureTheory

theorem main : ∀ p : ℚ[X], p.Monic → (∀ n, Odd n → p.coeff n = 0) → 4 ≤ p.natDegree →
    Transcendental ℚ (∫ x : ℝ, Real.exp (-(aeval x p))) := by
  sorry

end OMA.S_mo_226802
