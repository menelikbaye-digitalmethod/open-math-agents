import Mathlib

/-! Source: https://mathoverflow.net/questions/327841 -/

namespace OMA.S_mo_327841

open scoped MonoidAlgebra

/-- Sum of conjugates of the subgroup averaging idempotent over left cosets. -/
noncomputable def cosetAverage {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (r : G ⧸ H → G) : ℂ[G] :=
  letI := Fintype.ofFinite H
  letI := Fintype.ofFinite (G ⧸ H)
  (Nat.card H : ℂ)⁻¹ •
    ∑ q : G ⧸ H, ∑ h : H, MonoidAlgebra.single (r q * h * (r q)⁻¹) 1

/-- The scalar of the sum of conjugates of the subgroup averaging idempotent on each irreducible representation. -/
theorem main : ∀ {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) [ρ.IsIrreducible]
    (H : Subgroup G) (r : G ⧸ H → G),
    (∀ q, (r q : G ⧸ H) = q) →
    ρ.asAlgebraHom (cosetAverage H r) =
      ((H.index : ℂ) * (Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) : ℂ) /
        Module.finrank ℂ V) • (1 : Module.End ℂ V) := by sorry

end OMA.S_mo_327841
