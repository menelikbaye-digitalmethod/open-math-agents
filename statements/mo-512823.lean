import Mathlib

/-!
MathOverflow 512823 asks when a quartic dihedral number field has a relative
integral basis over its quadratic subfield.
Source: https://mathoverflow.net/questions/512823

Choose field coordinates in a basis (1, θ) of K over F. The θ-coefficients
of the algebraic integers in K form a fractional ideal of the integers of F.
It can be computed from the θ-coefficients of any absolute integral basis.
The criterion below asks whether this ideal is principal. A relative integral
basis is a two-element basis of the ring of integers over the base ring of
integers. The dihedral condition uses the automorphisms of the normal closure
in an algebraic closure of the rationals.

The question has references in a comment and no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_512823

open NumberField Module

/-- The second field coordinate, restricted to algebraic integers. -/
noncomputable def coefficient {F K : Type} [Field F] [Field K] [Algebra F K]
    (b : Basis (Fin 2) F K) : 𝓞 K →ₗ[𝓞 F] F :=
  ((b.coord 1).restrictScalars (𝓞 F)).comp (IsScalarTower.toAlgHom (𝓞 F) (𝓞 K) K).toLinearMap

theorem main : ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 4 →
    ¬ IsGalois ℚ K →
    Nonempty (((IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)) ≃ₐ[ℚ]
      (IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ))) ≃* DihedralGroup 4) →
    ∀ (F : IntermediateField ℚ K), Module.finrank ℚ F = 2 →
    ∀ (b : Basis (Fin 2) F K), b 0 = 1 →
      (Nonempty (Basis (Fin 2) (𝓞 F) (𝓞 K)) ↔ (LinearMap.range (coefficient b)).IsPrincipal) := by
  sorry

end OMA.S_mo_512823
