import Mathlib

/-!
# Hilbert's fourth problem and a non-linear integral transform

Source: https://mathoverflow.net/questions/406703
Credit: Sudharsan Rajendiran

For a continuous function `f` on the cylinder `ℝ × S¹` define the non-linear transform
`A f (x, y) = (1 / (2π)) ∫_0^{2π} ∫_0^θ sin(θ - φ) f(y cos φ - x sin φ, φ) f(y cos θ - x sin θ, θ) dφ dθ`.
The question asks: if `f` is strictly positive and even, i.e. `f(-p, θ + π) = f(p, θ)`, is
`A f` constant if and only if `f(p, θ)` does not depend on `p`? The asker states a hunch
that this situation is extremely rigid, so we state the affirmative answer.

Conventions: a function on `ℝ × S¹` is a jointly continuous `f : ℝ → ℝ → ℝ` that is
`2π`-periodic in its second argument; the integrals are interval integrals.
-/

namespace OMA.S_mo_406703

open Real

/-- The non-linear integral transform `A f` of the question. -/
noncomputable def transform (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ∫ φ in (0 : ℝ)..θ,
    Real.sin (θ - φ) * f (y * Real.cos φ - x * Real.sin φ) φ *
      f (y * Real.cos θ - x * Real.sin θ) θ

theorem main :
    ∀ f : ℝ → ℝ → ℝ,
      Continuous (fun q : ℝ × ℝ => f q.1 q.2) →
      (∀ p θ, f p (θ + 2 * π) = f p θ) →
      (∀ p θ, 0 < f p θ) →
      (∀ p θ, f (-p) (θ + π) = f p θ) →
      ((∃ c : ℝ, ∀ x y : ℝ, transform f x y = c) ↔ ∀ p q θ : ℝ, f p θ = f q θ) := by
  sorry

end OMA.S_mo_406703
