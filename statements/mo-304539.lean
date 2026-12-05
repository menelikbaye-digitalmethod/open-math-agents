import Mathlib

namespace OMA.S_mo_304539

/-- For an irreducible complex representation of a finite group, an operator
whose commutators with the representation are bounded by ε lies within C ε
of a scalar operator, with C depending only on the representation and norm. -/
theorem main :
    ∀ (G V : Type) [Group G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℂ V]
      [FiniteDimensional ℂ V] (ρ : G →* (V →L[ℂ] V)),
      (∀ W : Submodule ℂ V, (∀ g v, v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : V →L[ℂ] V) (ε : ℝ), 0 ≤ ε →
        (∀ g, ‖B * ρ g - ρ g * B‖ ≤ ε) →
        ∃ lam : ℂ, ‖B - lam • (1 : V →L[ℂ] V)‖ ≤ C * ε := by
  sorry

end OMA.S_mo_304539
