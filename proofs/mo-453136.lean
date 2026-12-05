import OMAStatements.S_mo_453136
import Mathlib

open AlgebraicGeometry CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_453136.main := by
  intro X Y Z f g _ _ _ _ hg U hU
  let A := Γ(Y, U)
  let B := Γ(X, f ⁻¹ᵁ U)
  let C := Γ(Z, g ⁻¹ᵁ (f ⁻¹ᵁ U))
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra A C := ((g.app (f ⁻¹ᵁ U)).hom.comp (f.app U).hom).toAlgebra
  haveI hC : Module.Finite A C := by
    have hh := IsFinite.finite_app (g ≫ f) U hU
    rw [Scheme.Hom.comp_app] at hh
    exact hh
  haveI : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  haveI : IsNoetherian A C := by infer_instance
  let l : B →ₗ[A] C :=
    { toFun := (g.app (f ⁻¹ᵁ U)).hom
      map_add' := map_add _
      map_smul' := fun a b => by
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul]
        rfl }
  haveI : Module.Finite A B := Module.Finite.of_injective l (hg _)
  change Algebra.FiniteType A B
  infer_instance
