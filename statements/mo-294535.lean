import Mathlib

/-!
# Pullback of a constant sheaf over arbitrary sites

Source: https://mathoverflow.net/questions/294535
Credit: @marcusbuffett
-/

namespace OMA.S_mo_294535

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

universe w

/-- The inverse image functor of a geometric morphism carries constant
sheaves of sets to constant sheaves. -/
theorem main : ∀
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : Sheaf K (Type w) ⥤ Sheaf J (Type w))
    [F.IsLeftAdjoint] [PreservesFiniteLimits F] (X : Type w),
    Nonempty (F.obj ((constantSheaf K (Type w)).obj X) ≅
      (constantSheaf J (Type w)).obj X) := by
  sorry

end OMA.S_mo_294535
