import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Analysis.Complex.Basic

/-!
# Uniform rationality of smooth rational complex threefolds

Source: https://mathoverflow.net/questions/99144
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This states the dimension-three question raised in the discussion. A common
dense open subscheme of a variety and affine three-space witnesses rationality.
Uniform rationality asks for such an open chart at each point. Affine charts
suffice since the standard affine charts cover projective space.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_99144

theorem main :
    let S := Spec (CommRingCat.of ℂ)
    ∀ (X : Scheme) (f : X ⟶ S),
      IsIntegral X → IsSeparated f → Smooth f → QuasiCompact f →
      (∃ (U : Scheme) (i : U ⟶ X) (j : U ⟶ AffineSpace (Fin 3) S),
        IsOpenImmersion i ∧ IsOpenImmersion j ∧ DenseRange i ∧ DenseRange j ∧
        i ≫ f = j ≫ (AffineSpace (Fin 3) S ↘ S)) →
      ∀ x : X,
        ∃ (U : Scheme) (i : U ⟶ X) (j : U ⟶ AffineSpace (Fin 3) S),
          IsOpenImmersion i ∧ IsOpenImmersion j ∧ x ∈ Set.range i ∧
          i ≫ f = j ≫ (AffineSpace (Fin 3) S ↘ S) := by
  sorry

end OMA.S_mo_99144
