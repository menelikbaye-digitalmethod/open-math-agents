import Mathlib

/-!
# Quotient categories and cokernels

Source: https://mathoverflow.net/questions/488526 (26 February 2025).

Let `C` be an additive category, and consider the category of morphisms `Arrow C`. An ideal `I`
in `Arrow C` is a family of additive subgroups of `X ⟶ Y` closed under left and right
composition. The question asks whether the existence of all cokernels in the quotient category
`Arrow C / I` forces `I` to be the ideal `I_0` of morphisms `(h_0, h_1) : f ⟶ g` for which there
exists `d : f.right ⟶ g.left` with `h_1 = d ≫ g.hom`.

We formalize the negative answer with a proper, nonzero ideal `I`: there exist an additive
category `C` and a proper, nonzero ideal `I` in `Arrow C` such that the quotient category
`CategoryTheory.Quotient I.toHomRel` has all cokernels yet `I ≠ exampleIdeal C`.
-/

namespace OMA.S_mo_488526

open CategoryTheory

universe v u

/-- A two-sided additive ideal in a preadditive category `D`. -/
structure CategoryIdeal (D : Type u) [Category.{v} D] [Preadditive D] where
  ideal : ∀ X Y : D, AddSubgroup (X ⟶ Y)
  comp_mem_left : ∀ {X Y Z : D} (g : X ⟶ Y) {f : Y ⟶ Z}, f ∈ ideal Y Z → g ≫ f ∈ ideal X Z
  comp_mem_right : ∀ {X Y Z : D} {f : X ⟶ Y} (g : Y ⟶ Z), f ∈ ideal X Y → f ≫ g ∈ ideal X Z

/-- The congruence relation on morphisms induced by a `CategoryIdeal`. -/
def CategoryIdeal.toHomRel {D : Type u} [Category.{v} D] [Preadditive D]
    (I : CategoryIdeal D) : HomRel D :=
  fun {X Y} f g => f - g ∈ I.ideal X Y

instance instCongruenceToHomRel {D : Type u} [Category.{v} D] [Preadditive D]
    (I : CategoryIdeal D) : Congruence I.toHomRel where
  equivalence {X Y} :=
    { refl := fun f => by simp [CategoryIdeal.toHomRel]
      symm := fun {f g} h => by
        change f - g ∈ I.ideal X Y at h
        change g - f ∈ I.ideal X Y
        simpa using (I.ideal X Y).neg_mem h
      trans := fun {f g h} h1 h2 => by
        change f - g ∈ I.ideal X Y at h1
        change g - h ∈ I.ideal X Y at h2
        change f - h ∈ I.ideal X Y
        have heq : f - h = (f - g) + (g - h) := by abel
        rw [heq]
        exact (I.ideal X Y).add_mem h1 h2 }
  comp_left := fun {X Y Z} g {f₁ f₂} h => by
    change f₁ - f₂ ∈ I.ideal Y Z at h
    change g ≫ f₁ - g ≫ f₂ ∈ I.ideal X Z
    rw [← Preadditive.comp_sub]
    exact I.comp_mem_left g h
  comp_right := fun {X Y Z} {f₁ f₂} g h => by
    change f₁ - f₂ ∈ I.ideal X Y at h
    change f₁ ≫ g - f₂ ≫ g ∈ I.ideal X Z
    rw [← Preadditive.sub_comp]
    exact I.comp_mem_right g h

noncomputable instance instPreadditiveQuotient {D : Type u} [Category.{v} D] [Preadditive D]
    (I : CategoryIdeal D) : Preadditive (CategoryTheory.Quotient I.toHomRel) :=
  CategoryTheory.Quotient.preadditive I.toHomRel fun {X Y} f₁ f₂ g₁ g₂ hf hg => by
    change f₁ - f₂ ∈ I.ideal X Y at hf
    change g₁ - g₂ ∈ I.ideal X Y at hg
    change (f₁ + g₁) - (f₂ + g₂) ∈ I.ideal X Y
    have heq : (f₁ + g₁) - (f₂ + g₂) = (f₁ - f₂) + (g₁ - g₂) := by abel
    rw [heq]
    exact (I.ideal X Y).add_mem hf hg

/-- The example ideal `I_0` in `Arrow C` of morphisms `(h_0, h_1) : f ⟶ g` such that
`h_1 = d ≫ g.hom` for some `d : f.right ⟶ g.left`. -/
def exampleIdeal (C : Type u) [Category.{v} C] [Preadditive C] : CategoryIdeal (Arrow C) where
  ideal X Y :=
    { carrier := {h : X ⟶ Y | ∃ d : X.right ⟶ Y.left, h.right = d ≫ Y.hom}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {_ _} ⟨da, ha⟩ ⟨db, hb⟩ => ⟨da + db, by simp [ha, hb]⟩
      neg_mem' := fun {_} ⟨da, ha⟩ => ⟨-da, by simp [ha]⟩ }
  comp_mem_left := fun {_ _ _} g {_} ⟨d, hd⟩ => ⟨g.right ≫ d, by simp [hd]⟩
  comp_mem_right := fun {_ _ _} {_} g ⟨d, hd⟩ => ⟨d ≫ g.left, by simp [hd, Arrow.w]⟩

theorem main :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C)
      (I : CategoryIdeal (Arrow C)),
      (∃ X Y : Arrow C, ∃ u : X ⟶ Y, u ≠ 0 ∧ u ∈ I.ideal X Y) ∧
      (∃ X Y : Arrow C, ∃ v : X ⟶ Y, v ∉ I.ideal X Y) ∧
      Limits.HasCokernels (CategoryTheory.Quotient I.toHomRel) ∧
      I ≠ exampleIdeal C := by
  sorry

end OMA.S_mo_488526
