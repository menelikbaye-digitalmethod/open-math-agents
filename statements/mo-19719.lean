import Mathlib
/-! # Category of copresheaves over commutative monoids
Source: https://mathoverflow.net/questions/19719

A sufficient extra datum is the replete full subcategory of representable
copresheaves (no representing objects are chosen). Here recovery means recovery
of the underlying category of the site up to equivalence, not recovery of the
ambient symmetric monoidal category. The marked category is equivalent to the
dual of the category of commutative monoids; hence its opposite recovers that
category. -/
open CategoryTheory
universe u v
namespace OMA.S_mo_19719
theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C],
    Nonempty ((CommMon C)ᵒᵖ ≌
      (coyoneda (C := CommMon C)).EssImageSubcategory) := by
  sorry
end OMA.S_mo_19719
