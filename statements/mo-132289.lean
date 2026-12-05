import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.ZMod.Basic

/-!
# Affine neighborhood of an $S$-valued point

Source: https://mathoverflow.net/questions/132289
Credit: @marcusbuffett
-/

namespace OMA.S_mo_132289

open scoped BigOperators

open AlgebraicGeometry CategoryTheory

/-- An affine neighborhood of an S-valued point is an affine open containing
its entire image. Even a section of a smooth morphism need not have one over
a general base scheme. -/
theorem main :
    (∀ (S X : Scheme.{0}) (s : S ⟶ X) (U : X.Opens), IsAffineOpen U →
      ((∃ lift : S ⟶ U.toScheme, lift ≫ U.ι = s) ↔ Set.range s ⊆ U)) ∧
    ∃ (S X : Scheme.{0}) (f : X ⟶ S) (s : S ⟶ X),
      Smooth f ∧ s ≫ f = 𝟙 S ∧
        ¬ ∃ U : X.Opens, IsAffineOpen U ∧ ∃ lift : S ⟶ U.toScheme, lift ≫ U.ι = s := by
  sorry

end OMA.S_mo_132289
