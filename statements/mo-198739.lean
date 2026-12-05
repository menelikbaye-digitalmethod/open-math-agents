import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Solvable

/-!
# Nonidentity points on abelian varieties over solvable extensions

Source: https://mathoverflow.net/questions/198739
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

An abelian variety is represented by a proper geometrically integral group scheme.
The positive-dimension hypothesis excludes the trivial variety. A finite solvable
Galois extension can be used since a finite solvable extension embeds in one.
-/

open AlgebraicGeometry CategoryTheory MonoidalCategory MonObj

namespace OMA.S_mo_198739

theorem main :
    let S := Spec (CommRingCat.of ℚ)
    ∀ (A : Over S) [GrpObj A],
      IsProper A.hom → GeometricallyIntegral A.hom → 0 < topologicalKrullDim A.left →
      ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
        FiniteDimensional ℚ K ∧ IsGalois ℚ K ∧ Group.IsSolvable (K ≃ₐ[ℚ] K) ∧
        ∃ p : Spec (CommRingCat.of K) ⟶ A.left,
          let s := Spec.map (CommRingCat.ofHom (algebraMap ℚ K))
          p ≫ A.hom = s ∧ p ≠ s ≫ η[A].left := by
  sorry

end OMA.S_mo_198739
