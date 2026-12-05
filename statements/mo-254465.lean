import Mathlib

/-!
# A site is subcanonical if and only if its sheafification is fully faithful?

Source: https://mathoverflow.net/questions/254465
Credit: @Aryan-Poonacha

The source asks: is a site `(C, J)` subcanonical if and only if the composite `a ∘ y` of the
Yoneda embedding `y : C → Psh(C)` with the associated sheaf functor `a : Psh(C) → Sh(C, J)` is
fully faithful? (It cites the same equivalence as Borceux, Handbook of Categorical Algebra III,
Exercise 3.7.2.)

Conventions taken here (the standard reading):
* the site is small: `C` is a small category and sheaves take values in sets of the same universe,
  so that the associated sheaf functor exists;
* subcanonical means that every representable presheaf `y X = Hom(-, X)` is a sheaf for `J`;
* fully faithful means full and faithful.
-/

namespace OMA.S_mo_254465

open CategoryTheory

universe u

/-- A small site is subcanonical if and only if Yoneda followed by sheafification is full and
faithful. -/
theorem main :
    ∀ (C : Type u) [SmallCategory C] (J : GrothendieckTopology C),
      (∀ X : C, Presieve.IsSheaf J (yoneda.obj X)) ↔
        ((yoneda ⋙ presheafToSheaf J (Type u)).Full ∧
          (yoneda ⋙ presheafToSheaf J (Type u)).Faithful) := by
  sorry

end OMA.S_mo_254465
