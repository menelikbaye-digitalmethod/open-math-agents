import Mathlib

/-!
# MathOverflow 99036: An isoperimetric type maximization problem with a barrier.

Source: https://mathoverflow.net/questions/99036
Credit: @YevhenDiachenko0

A polar curve θ ↦ (r(θ), θ) on [θ₁, θ₂], 0 < θ₁ < θ₂ < π, is admissible when r is C^∞ and
positive on [θ₁, θ₂], touches the line y = λ at both ends (r(θᵢ) sin θᵢ = λ) and stays below it
(r(θ) sin θ ≤ λ). The asker suspects that the line itself, r(θ) = λ / sin θ, maximizes
  ∫_{θ₁}^{θ₂} dθ / (sin² θ · √(1 + (ṙ/r)²))      (the displayed functional, `J`).
The post then rewrites this as ∫ (dθ/dS) · r² / sin² θ dθ, which with dS = √(r² + ṙ²) dθ is a
different integrand (an extra factor r); this second reading is `J'`. To cover both readings the
statement says the suspicion holds for at least one of them, for every admissible configuration.
The opening sentence says minimize; the title and the displayed problem say maximize, as here.
`λ` is written `l`; ṙ is `deriv r` (only interior points of [θ₁, θ₂] matter for the integral).
-/

namespace OMA.S_mo_99036

open Real

/-- Admissible polar curves `θ ↦ (r θ, θ)` on `[θ₁, θ₂]`: smooth, positive, touching the line
`y = l` at both ends and lying below it. -/
def Admissible (θ₁ θ₂ l : ℝ) (r : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) r (Set.Icc θ₁ θ₂) ∧
    (∀ θ ∈ Set.Icc θ₁ θ₂, 0 < r θ) ∧
    r θ₁ * sin θ₁ = l ∧ r θ₂ * sin θ₂ = l ∧
    (∀ θ ∈ Set.Icc θ₁ θ₂, r θ * sin θ ≤ l)

/-- The functional as displayed: `∫ dθ / (sin² θ √(1 + (ṙ/r)²))`. -/
noncomputable def J (θ₁ θ₂ : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ θ in θ₁..θ₂, 1 / (sin θ ^ 2 * √(1 + (deriv r θ / r θ) ^ 2))

/-- The functional in its geometric form `∫ (dθ/dS) r² / sin² θ dθ`, `dS = √(r² + ṙ²) dθ`. -/
noncomputable def J' (θ₁ θ₂ : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ θ in θ₁..θ₂, (1 / √(r θ ^ 2 + deriv r θ ^ 2)) * (r θ ^ 2 / sin θ ^ 2)

theorem main :
    (∀ θ₁ θ₂ l : ℝ, 0 < θ₁ → θ₁ < θ₂ → θ₂ < π → ∀ r : ℝ → ℝ, Admissible θ₁ θ₂ l r →
      J θ₁ θ₂ r ≤ J θ₁ θ₂ (fun θ => l / sin θ)) ∨
    (∀ θ₁ θ₂ l : ℝ, 0 < θ₁ → θ₁ < θ₂ → θ₂ < π → ∀ r : ℝ → ℝ, Admissible θ₁ θ₂ l r →
      J' θ₁ θ₂ r ≤ J' θ₁ θ₂ (fun θ => l / sin θ)) := by
  sorry

end OMA.S_mo_99036
