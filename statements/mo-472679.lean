import Mathlib

/-! Source: https://mathoverflow.net/questions/472679 -/

namespace OMA.S_mo_472679

abbrev IntegralLattice (n : ℕ) := Fin n → ℤ

/-- The invariant subgroups of an integral lattice are exactly the images of injective integer matrices whose columns span the image of an integral representation intertwining the given action. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G] (n : ℕ)
    (ρ : G →* IntegralLattice n ≃ₗ[ℤ] IntegralLattice n) (H : Submodule ℤ (IntegralLattice n)),
  (∀ g : G, ∀ x ∈ H, ρ g x ∈ H) ↔
  ∃ (r : ℕ) (_ : r ≤ n) (A : IntegralLattice r →ₗ[ℤ] IntegralLattice n),
    Function.Injective A ∧ LinearMap.range A = H ∧
    ∀ g : G, ∃! B : IntegralLattice r →ₗ[ℤ] IntegralLattice r,
      (ρ g).toLinearMap.comp A = A.comp B := by sorry

end OMA.S_mo_472679
