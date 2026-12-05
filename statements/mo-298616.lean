import Mathlib

/-! # Ergodic type ODE problem
Source: https://mathoverflow.net/questions/298616

Scale / integrating-factor quadrature for a nondegenerate one-dimensional diffusion.
It requires no infinite-time integral of the constant forcing.
-/
namespace OMA.S_mo_298616
open MeasureTheory

theorem main : ∀ (σ μ g : ℝ → ℝ), Continuous σ → Continuous μ → Continuous g →
    (∀ x, σ x ≠ 0) → ∀ (β a c d : ℝ),
    let p := fun x => 2 * μ x / (σ x)^2
    let q := fun x => 2 * (β - g x) / (σ x)^2
    let M := fun x => Real.exp (∫ t in a..x, p t)
    let v := fun x => (d + ∫ t in a..x, M t * q t) / M x
    let f := fun x => c + ∫ t in a..x, v t
    f a = c ∧ deriv f a = d ∧ ∀ x,
      (1 / 2 : ℝ) * (σ x)^2 * deriv (deriv f) x + μ x * deriv f x + g x = β := by
  sorry

end OMA.S_mo_298616
