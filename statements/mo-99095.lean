import Mathlib

/-!
# MathOverflow 99095: Limit of an inverse Mellin transform

Source: https://mathoverflow.net/questions/99095 (from Edwards, *Riemann's zeta function*, §1.14).

Let `β = σ + iτ` with `σ > 0`, let `x > 1`, and fix a real `a > σ`. Put
`I(β) = ∫_{a-i∞}^{a+i∞} log(1 - s/β) s⁻² xˢ ds`, where the logarithm is taken as
`log(s - β) - log(-β)` with the principal branch. Edwards claims `I(β) → 0` as `τ → ∞`.

Translation choices:
* The contour `Re s = a` is parametrised by `s = a + i t`, `t ∈ ℝ`, so `ds = i dt`;
  `integrand σ τ x a t` is the integrand including the factor `i`.
* `log(1 - s/β)` is written exactly as `Complex.log (s - β) - Complex.log (-β)`,
  with Mathlib's principal branch `Complex.log`; `xˢ` is the complex power `(x : ℂ) ^ s`.
* Since a Bochner integral of a non-integrable function is `0` in Mathlib, we also assert
  (as the question notes) that the integral converges absolutely for every `τ`.
-/

namespace OMA.S_mo_99095

open MeasureTheory Filter Topology Complex

/-- The integrand of `I(β)` on the line `s = a + i t`, with `β = σ + i τ`,
including the factor `i` coming from `ds = i dt`. -/
noncomputable def integrand (σ τ x a t : ℝ) : ℂ :=
  (Complex.log (((a : ℂ) + (t : ℂ) * I) - ((σ : ℂ) + (τ : ℂ) * I))
      - Complex.log (-((σ : ℂ) + (τ : ℂ) * I)))
    / ((a : ℂ) + (t : ℂ) * I) ^ 2 * (x : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) * I

/-- The contour integral `I(β) = ∫_{a-i∞}^{a+i∞} log(1 - s/β) s⁻² xˢ ds` for `β = σ + i τ`. -/
noncomputable def contourIntegral (σ τ x a : ℝ) : ℂ :=
  ∫ t : ℝ, integrand σ τ x a t

/-- For `σ > 0`, `x > 1`, `a > σ`: the integral converges absolutely for every `τ`,
and `I(σ + iτ) → 0` as `τ → ∞`. -/
theorem main : ∀ (σ x a : ℝ), 0 < σ → 1 < x → σ < a →
    (∀ τ : ℝ, Integrable (integrand σ τ x a)) ∧
      Tendsto (fun τ : ℝ => contourIntegral σ τ x a) atTop (𝓝 0) := by sorry

end OMA.S_mo_99095
