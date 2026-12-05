import Mathlib

/-!
# A certificate for the unique optimal widths in the circle-packing bound

Maurizio Falconi, *Minimum central circles: an effective characterization
of the global asymptotic constant*, Proposition 7, width optimization.
https://arxiv.org/abs/2609.13630

The width gain is the positive part of a cubic divided by a positive
affine function. At a feasible candidate saturating both adjacent-width
constraints, a first-order certificate with nonnegative multipliers
suffices for global optimality and uniqueness. We isolate the algebraic
certificate used by the paper after its scalar root has been localized.
-/

namespace OMA.S_arxiv_2609_13630

def gainNumerator (D₁ D₂ D₃ h₁ h₂ h₃ : ℝ) : ℝ :=
  h₁ * D₁ + h₂ * D₂ + h₃ * D₃ - 8 * (h₁^3 + h₂^3 + h₃^3)

def gainDenominator (h₁ h₂ h₃ : ℝ) : ℝ :=
  16 + 432 * (h₁ + h₂ + h₃)

theorem main : ∀ D₁ D₂ D₃ a b u₁ u₂ u₃ r μ ν : ℝ,
    0 ≤ u₁ → 0 ≤ u₂ → 0 ≤ u₃ → 0 < r → 0 ≤ μ → 0 ≤ ν →
    u₁ + u₂ = a → u₂ + u₃ = b →
    gainNumerator D₁ D₂ D₃ u₁ u₂ u₃ = r * gainDenominator u₁ u₂ u₃ →
    D₁ - 24*u₁^2 - 432*r = μ →
    D₂ - 24*u₂^2 - 432*r = μ + ν →
    D₃ - 24*u₃^2 - 432*r = ν →
    ∀ h₁ h₂ h₃ : ℝ, 0 ≤ h₁ → 0 ≤ h₂ → 0 ≤ h₃ →
      h₁ + h₂ ≤ a → h₂ + h₃ ≤ b →
      let score := max (gainNumerator D₁ D₂ D₃ h₁ h₂ h₃) 0 /
        (Real.pi * gainDenominator h₁ h₂ h₃)
      score ≤ r / Real.pi ∧ (score = r / Real.pi ↔ h₁ = u₁ ∧ h₂ = u₂ ∧ h₃ = u₃) := by
  sorry

end OMA.S_arxiv_2609_13630
