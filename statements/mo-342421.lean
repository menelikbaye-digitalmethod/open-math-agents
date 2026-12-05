import Mathlib

/-! Source: https://mathoverflow.net/questions/342421 -/

namespace OMA.S_mo_342421

open Set

/-- Applies to a bounded plane domain and to an exterior domain in the
Riemann sphere. Every sufficiently outer circle of the target disk has
preimage in the given open neighborhood of the domain boundary. -/
theorem main : ∀ {X : Type} [TopologicalSpace X] (Ω A : Set X),
    IsOpen Ω → IsCompact (closure Ω) → IsOpen A → frontier Ω ⊆ A →
    ∀ f : Ω ≃ₜ Metric.ball (0 : ℂ) 1,
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
        ∀ z : Ω, 1 - ε ≤ ‖(f z : ℂ)‖ → (z : X) ∈ A := by sorry

end OMA.S_mo_342421
