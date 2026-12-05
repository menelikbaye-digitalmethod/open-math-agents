import Mathlib

/-!
# 2-dimensional adjunctions via pre/post-composition

Source: https://mathoverflow.net/questions/387210
Credit: @bry789123-star

The post recalls that for functors `L : C ⥤ D` and `R : D ⥤ C` between 1-categories the
following are equivalent: (1) `L ⊣ R`; (2) for each category `K`, postcomposition gives an
adjunction `L_* ⊣ R_*` between `K ⥤ C` and `K ⥤ D`; (3) for each category `E`, precomposition
gives an adjunction `R^* ⊣ L^*` between `C ⥤ E` and `D ⥤ E`. Both equivalences (1)⇔(2) and
(1)⇔(3) are stated. Universe convention: `C, D` have hom-types in `Type v`, and "each category"
`K`, `E` ranges over the categories with objects in `Type (v+1)` and hom-types in `Type v`
(the size class of the category of types `Type v`). The post's actual question, about
2-dimensional (bicategorical) adjunctions, is not what is stated here.
-/

namespace OMA.S_mo_387210

open CategoryTheory

universe u v

theorem main : ∀ (C D : Type u) [Category.{v} C] [Category.{v} D] (L : C ⥤ D) (R : D ⥤ C),
    (Nonempty (L ⊣ R) ↔ ∀ (K : Type (v + 1)) [Category.{v} K],
      Nonempty ((Functor.whiskeringRight K C D).obj L ⊣ (Functor.whiskeringRight K D C).obj R)) ∧
    (Nonempty (L ⊣ R) ↔ ∀ (E : Type (v + 1)) [Category.{v} E],
      Nonempty ((Functor.whiskeringLeft D C E).obj R ⊣ (Functor.whiskeringLeft C D E).obj L)) := by
  sorry

end OMA.S_mo_387210
