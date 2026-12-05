import Mathlib

namespace OMA.S_mo_285993

open scoped BigOperators Classical

/-- The sum of all left regular translations on complex-valued functions on G. -/
noncomputable def phi (G : Type*) [Group G] [Fintype G] : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun f x := ∑ g : G, f (g⁻¹ * x)
  map_add' f h := by funext x; simp [Finset.sum_add_distrib]
  map_smul' c f := by funext x; simp [Finset.mul_sum]

/-- For any choice of conjugacy-class representatives, an irreducible character is a
nonzero eigenvector with the indicated class-sum eigenvalue. Its image satisfies
Feit's product identity. -/
theorem main : ∀ (G V : Type*) [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (rep : (K : ConjClasses G) → K.carrier),
    let χ := ρ.character
    let θ := phi G χ
    χ ≠ 0 ∧
      θ = (∑ K : ConjClasses G, (Fintype.card K.carrier : ℂ) * χ (rep K) / χ 1) • χ ∧
      ∀ g h : G, θ g * θ h =
        θ 1 / (Fintype.card G : ℂ) * ∑ t : G, θ (g * t⁻¹ * h * t) := by
  sorry

end OMA.S_mo_285993
