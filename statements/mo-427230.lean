import Mathlib

/-!
# What is the lax colimit of an identity 2-functor?

Source: https://mathoverflow.net/questions/427230
Credit: @bry789123-star

The post opens by recalling that for a category `C` the identity functor `Id_C : C ⥤ C`
has a colimit if and only if `C` has a terminal object, and that in this case the colimit
of `Id_C` is the terminal object. Both parts are stated here (the second as: the colimit
object of `𝟭 C` is terminal). The post's actual question, about lax colimits of the
identity 2-functor on a 2-category, is not what is stated.
-/

namespace OMA.S_mo_427230

open CategoryTheory Limits

universe v u

theorem main :
    ∀ (C : Type u) [Category.{v} C],
      (HasColimit (𝟭 C) ↔ HasTerminal C) ∧
        ∀ [HasColimit (𝟭 C)], Nonempty (IsTerminal (colimit (𝟭 C))) := by
  sorry

end OMA.S_mo_427230
