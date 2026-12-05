import Mathlib

/-! What groups are Lie groups? Uniqueness up to continuous group isomorphism.
https://mathoverflow.net/questions/63636 -/
namespace OMA.S_mo_63636
open scoped Manifold ContDiff

theorem main : ∀ (E F G H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [AddGroup G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [LieAddGroup 𝓘(ℝ, E) ∞ G]
    [AddGroup H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [LieAddGroup 𝓘(ℝ, F) ∞ H],
    Nonempty (G ≃+ H) → ∃ e : G ≃+ H, Continuous e ∧ Continuous e.symm := by sorry

end OMA.S_mo_63636
