import Mathlib
/-! # Mapping spaces in functor ∞-categories
https://mathoverflow.net/questions/489326

The proposed unconditional assertion is false already for nerves of ordinary categories. In that setting functor mapping spaces are discrete natural-transformation sets, and contractibility means that this set is a singleton. We also give a pointwise sufficient criterion in this setting: if each value of the target functor is terminal, the mapping space is contractible, for every source functor.
-/
namespace OMA.S_mo_489326
open CategoryTheory

theorem main :
    (∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (F G : C ⥤ D), IsEmpty (F ⟶ G)) ∧
    (∀ (C D : Type) [SmallCategory C] [SmallCategory D] (F G : C ⥤ D),
      (∀ (x : C) (y : D), Nonempty (Unique (y ⟶ G.obj x))) →
      Nonempty (Unique (F ⟶ G))) := by sorry
end OMA.S_mo_489326
