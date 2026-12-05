import Mathlib
/-! # Sheaves, colimits and closure
https://mathoverflow.net/questions/173562

A sufficient condition on the relation is right-uniqueness: a section of X admits at most one witness (on each open). Then its presheaf image is already a sheaf. -/
namespace OMA.S_mo_173562
open CategoryTheory Limits
universe u
 theorem main : ∀ (T : TopCat.{u}) (A X Y : TopCat.Sheaf (Type u) T)
    (φ : A ⟶ X ⨯ Y) [Mono φ],
    (∀ U, Function.Injective ((φ ≫ prod.fst).hom.app U)) →
    TopCat.Presheaf.IsSheaf (Subfunctor.range (φ ≫ prod.fst).hom).toFunctor := by sorry
end OMA.S_mo_173562
