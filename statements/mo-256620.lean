import Mathlib

/-!
# Roots of a partially holomorphic function
Source: https://mathoverflow.net/questions/256620
Credit: @mcilwain

Let Ω ⊆ ℝ^d and U ⊆ ℂ be open, and let f : Ω × U → ℂ be C^∞ and holomorphic in ζ ∈ U.
Assume f(x₀, ζ₀) = 0 and (∂f/∂ζ)(x₀, ζ₀) ≠ 0 for some (x₀, ζ₀) ∈ Ω × U.
Then near x₀ there exists a C^∞ function λ with λ(x₀) = ζ₀, and near (x₀, ζ₀) there exists
a C^∞ non-vanishing function e₀ holomorphic in ζ such that f(x, ζ) = e₀(x, ζ) * (ζ - λ(x)).
-/

namespace OMA.S_mo_256620

open scoped ContDiff

theorem main :
    ∀ (d : ℕ) (Ω : Set (Fin d → ℝ)) (U : Set ℂ)
      (f : (Fin d → ℝ) × ℂ → ℂ) (x₀ : Fin d → ℝ) (ζ₀ : ℂ),
      IsOpen Ω → IsOpen U → x₀ ∈ Ω → ζ₀ ∈ U →
      ContDiffOn ℝ ∞ f (Ω ×ˢ U) →
      (∀ x ∈ Ω, DifferentiableOn ℂ (fun ζ => f (x, ζ)) U) →
      f (x₀, ζ₀) = 0 →
      deriv (fun ζ => f (x₀, ζ)) ζ₀ ≠ 0 →
      ∃ (Ω' : Set (Fin d → ℝ)) (U' : Set ℂ)
        (lam : (Fin d → ℝ) → ℂ) (e₀ : (Fin d → ℝ) × ℂ → ℂ),
        IsOpen Ω' ∧ x₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
        IsOpen U' ∧ ζ₀ ∈ U' ∧ U' ⊆ U ∧
        ContDiffOn ℝ ∞ lam Ω' ∧ lam x₀ = ζ₀ ∧
        ContDiffOn ℝ ∞ e₀ (Ω' ×ˢ U') ∧
        (∀ x ∈ Ω', DifferentiableOn ℂ (fun ζ => e₀ (x, ζ)) U') ∧
        (∀ x ∈ Ω', ∀ ζ ∈ U', e₀ (x, ζ) ≠ 0) ∧
        (∀ x ∈ Ω', ∀ ζ ∈ U', f (x, ζ) = e₀ (x, ζ) * (ζ - lam x)) := by
  sorry

end OMA.S_mo_256620
