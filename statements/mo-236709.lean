import Mathlib

/-! Source: https://mathoverflow.net/questions/236709 -/

open Set
open Filter

namespace OMA.S_mo_236709

/-- A norm-continuous family of eigenprojections admits a continuous local
choice of normalized eigenvector through any prescribed normalized vector
in the initial range. The eigenspace can have arbitrary multiplicity. -/
theorem main : ∀ {T E : Type} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A P : T → E →L[ℝ] E) (eigenvalue : T → ℝ) (t₀ : T) (v₀ : E),
    ContinuousAt P t₀ →
    (∀ t x, A t (P t x) = eigenvalue t • P t x) →
    ‖v₀‖ = 1 → P t₀ v₀ = v₀ →
    ∃ v : T → E, ContinuousAt v t₀ ∧ v t₀ = v₀ ∧
      ∀ᶠ t in nhds t₀, ‖v t‖ = 1 ∧ A t (v t) = eigenvalue t • v t := by sorry

end OMA.S_mo_236709
