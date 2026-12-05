import Mathlib

/-!
# Left exactness after restricting to a reflective subcategory

Source: https://mathoverflow.net/questions/96346
Credit: @marcusbuffett
-/

namespace OMA.S_mo_96346

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

/-- If G maps objects of the reflective subcategory into its essential image,
the reflection introduces no new failure of finite-limit preservation.
There is also a sufficient condition when the reflector itself is left exact. -/
theorem main :
    ∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D]
      (r : C ⥤ D) (l : D ⥤ C) [r.Full] [r.Faithful] (adj : l ⊣ r)
      (G : D ⥤ D) [PreservesFiniteLimits G],
      ((∀ X : C, IsIso (adj.unit.app (G.obj (r.obj X)))) → PreservesFiniteLimits ((r ⋙ G) ⋙ l)) ∧
      (PreservesFiniteLimits l → PreservesFiniteLimits ((r ⋙ G) ⋙ l)) := by
  sorry

end OMA.S_mo_96346
