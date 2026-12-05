import Mathlib

/-!
# Covering categories with posets

Source: https://mathoverflow.net/questions/481940
Credit: @bry789123-star

The post starts from the fact that for every small category `C` there is always a poset `D`
and a functor `p : D ⥤ C` that is surjective on objects (every object of `C` is `p d` for
some `d`) and surjective on morphisms (every morphism `f : c₀ ⟶ c₁` of `C` is `p g` for
some morphism `g : d₀ ⟶ d₁` of `D`). That fact is stated here, with the poset viewed as a
category in the usual way and surjectivity on morphisms phrased as equality of arrows.
The post's actual question (about better-behaved covers by posets) is not stated here.
-/

namespace OMA.S_mo_481940

open CategoryTheory

universe u

theorem main : ∀ (C : Type u) [SmallCategory C],
    ∃ (D : Type u) (_ : PartialOrder D) (p : D ⥤ C),
      (∀ c : C, ∃ d : D, p.obj d = c) ∧
      (∀ f : Arrow C, ∃ (d₀ d₁ : D) (g : d₀ ⟶ d₁), Arrow.mk (p.map g) = f) := by
  sorry

end OMA.S_mo_481940
