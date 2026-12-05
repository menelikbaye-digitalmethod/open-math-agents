import Mathlib

/-!
# Strictness of the pointwise-monic Kan extension unit condition

Source: https://mathoverflow.net/questions/510734
Credit: @harryxo

The post asks whether the condition that the unit of left Kan extension
along a functor be pointwise monic lies strictly between faithfulness
and full faithfulness. Both inclusions are strict.

Formalization notes
* `HasMonicUnit F` means that for every set-valued diagram on the source
  and every source object, the corresponding component of the canonical
  left Kan extension unit is a monomorphism.
* The first conjunct gives the two implications for all small categories.
  The remaining conjuncts give witnesses that the converses fail.
* The witness on the faithful side can be realized by the W-shaped
  category in the question. On the fully faithful side, the inclusion
  of the discrete two-object category into the two-element chain works.
-/

open CategoryTheory

namespace OMA.S_mo_510734

universe u

def HasMonicUnit {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) : Prop :=
  ∀ (X : C ⥤ Type u) (c : C), Mono ((F.lanUnit.app X).app c)

theorem main :
    (∀ {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D),
      (F.Full ∧ F.Faithful → HasMonicUnit F) ∧ (HasMonicUnit F → F.Faithful)) ∧
    (∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (F : C ⥤ D),
      HasMonicUnit F ∧ ¬ F.Full) ∧
    (∃ (C D : Type) (_ : SmallCategory C) (_ : SmallCategory D) (F : C ⥤ D),
      F.Faithful ∧ ¬ HasMonicUnit F) := by
  sorry

end OMA.S_mo_510734
