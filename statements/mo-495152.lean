import Mathlib
/-! # Tannaka–Krein duality in the non-compact case
https://mathoverflow.net/questions/495152

Injectivity of canonical Tannaka evaluation requires separation by continuous
finite-dimensional complex representations. This already fails for suitable
large discrete groups.
-/
namespace OMA.S_mo_495152
theorem main : ∀ (G : Type) [Group G] [Infinite G] [TopologicalSpace G] [DiscreteTopology G],
    ∀ g : G, g ≠ 1 → ∃ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ), ρ g ≠ 1 := by sorry
end OMA.S_mo_495152
