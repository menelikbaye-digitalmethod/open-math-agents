import Mathlib

/-! # The simply connectedness of affine space over the p-adics
Source: https://mathoverflow.net/questions/480564 -/

namespace OMA.S_mo_480564
open scoped Manifold ContDiff

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (m n : ℕ)
      (X : Type) [TopologicalSpace X] [ChartedSpace (Fin m → ℚ_[p]) X]
      [IsManifold (𝓘(ℚ_[p], Fin m → ℚ_[p])) ω X]
      (f : X → (Fin n → ℚ_[p])),
      ContMDiff (𝓘(ℚ_[p], Fin m → ℚ_[p])) (𝓘(ℚ_[p], Fin n → ℚ_[p])) ω f →
      Function.Surjective f → IsCoveringMap f →
      ∃ (D : Type) (_ : TopologicalSpace D), DiscreteTopology D ∧
        ∃ e : X ≃ₜ ((Fin n → ℚ_[p]) × D), ∀ x, (e x).1 = f x := by
  sorry
end OMA.S_mo_480564
