import Mathlib

/-!
# Are lax functor categories into a cartesian closed 2-category cartesian closed?

Source: https://mathoverflow.net/questions/203703
Credit: @pankajarm

What is stated:
We refute the question for the arrow 1-category `I = (0 → 1)` explicitly highlighted by the asker.
Specifically, it is NOT true that for every complete strict 2-category `C` whose underlying
1-category is cartesian closed, the underlying 1-category `LaxArrow C` of `Lax((0 → 1), C)`
(strict 2-functors `(0 → 1) → C` and lax natural transformations) is cartesian closed.

Reading choices:
- A strict 2-category is represented by a `Bicategory.{0, 0}` satisfying `Bicategory.Strict`,
  whose underlying 1-category is `StrictBicategory.category`.
- Completeness and cartesian closedness of the underlying 1-category of `C` are expressed via
  Mathlib's `Limits.HasLimits C`, `CartesianMonoidalCategory C`, and `MonoidalClosed C`.
- For `I = (0 → 1)`, a strict 2-functor `I → C` is simply a 1-morphism `arrow : dom ⟶ cod` in `C`,
  and a lax natural transformation `X ⟶ Y` consists of 1-morphisms `f₀ : X.dom ⟶ Y.dom`,
  `f₁ : X.cod ⟶ Y.cod` together with a 2-morphism `nat : f₀ ≫ Y.arrow ⟶ X.arrow ≫ f₁`
  (matching Mathlib's `Bicategory.Lax.LaxTrans` / Johnson-Yau convention).
- Cartesian closedness of `LaxArrow C` is expressed as the existence of a
  `CartesianMonoidalCategory (LaxArrow C)` structure admitting a `MonoidalClosed (LaxArrow C)`
  structure.

Asks left out:
- The general closed monoidal (non-cartesian) variant and arbitrary indexing 2-categories `I`
  beyond `I = (0 → 1)` are not separately stated, since the counterexample for `I = (0 → 1)`
  already settles the general question in the negative.

How it is settled:
Disproved using `C = Cat.{0, 0}` (which is a complete strict 2-category whose underlying
1-category is cartesian closed in Mathlib). Taking `X = (∅ → 1)` and `Y = (∅ → V)` where `V`
is the 3-object poset `{0 → 2 ← 1}`, any exponential `E = Y^X` in `LaxArrow Cat.{0, 0}` would
satisfy `E.cod ≅ V` while precomposition with `ι : (∅ → 1) → (1 → 1)` would be a bijection
`(T ⟶ E) → (X ⟶ E)`, forcing a unique `(p₀ : E.dom, α : E.arrow p₀ ⟶ v)` for each `v : E.cod`,
which contradicts the existence of two distinct objects `p₀, p₁` mapping into `0` and `1` and hence
both mapping into `2` in `V`.
-/

namespace OMA.S_mo_203703

open CategoryTheory Bicategory

/-- An object of the lax arrow category `Lax((0 → 1), C)` of a strict 2-category `C`
is a strict 2-functor from the arrow 1-category `(0 → 1)` to `C`, i.e., a 1-morphism
`arrow : dom ⟶ cod` in `C`. -/
structure LaxArrow (C : Type 1) [Bicategory.{0, 0} C] [Bicategory.Strict C] where
  dom : C
  cod : C
  arrow : dom ⟶ cod

/-- A 1-morphism (lax natural transformation) between objects of `Lax((0 → 1), C)`. -/
structure LaxArrowHom {C : Type 1} [Bicategory.{0, 0} C] [Bicategory.Strict C]
    (X Y : LaxArrow C) where
  f₀ : X.dom ⟶ Y.dom
  f₁ : X.cod ⟶ Y.cod
  nat : f₀ ≫ Y.arrow ⟶ X.arrow ≫ f₁

/-- The underlying 1-category of `Lax((0 → 1), C)` for a strict 2-category `C`. -/
instance laxArrowCategory {C : Type 1} [Bicategory.{0, 0} C] [Bicategory.Strict C] :
    Category (LaxArrow C) where
  Hom := LaxArrowHom
  id X :=
    { f₀ := 𝟙 X.dom
      f₁ := 𝟙 X.cod
      nat := (λ_ X.arrow).hom ≫ (ρ_ X.arrow).inv }
  comp α β :=
    { f₀ := α.f₀ ≫ β.f₀
      f₁ := α.f₁ ≫ β.f₁
      nat := (α_ α.f₀ β.f₀ _).hom ≫ (α.f₀ ◁ β.nat) ≫
        (α_ α.f₀ _ β.f₁).inv ≫ (α.nat ▷ β.f₁) ≫ (α_ _ α.f₁ β.f₁).hom }
  id_comp {X Y} α := by
    have hheq : ∀ {a₁ a₂ b₁ b₂ : X.dom ⟶ Y.cod} (ha : a₁ = a₂) (hb : b₂ = b₁)
        (u : a₁ ⟶ b₁) (v : a₂ ⟶ b₂),
        u = eqToHom ha ≫ v ≫ eqToHom hb → HEq u v := by
      rintro _ _ _ _ rfl rfl u v h; simpa using h
    have hnat :
        (α_ (𝟙 X.dom) α.f₀ Y.arrow).hom ≫ (𝟙 X.dom ◁ α.nat) ≫
          (α_ (𝟙 X.dom) X.arrow α.f₁).inv ≫ (((λ_ X.arrow).hom ≫ (ρ_ X.arrow).inv) ▷ α.f₁) ≫
          (α_ X.arrow (𝟙 X.cod) α.f₁).hom =
        eqToHom (by rw [Bicategory.Strict.id_comp]) ≫ α.nat ≫
          eqToHom (by rw [Bicategory.Strict.id_comp]) := by
      have h1 : eqToHom (by rw [Bicategory.Strict.id_comp] :
          (𝟙 X.dom ≫ α.f₀) ≫ Y.arrow = α.f₀ ≫ Y.arrow) =
          (λ_ α.f₀).hom ▷ Y.arrow := by
        rw [Bicategory.Strict.leftUnitor_eqToIso]; simp
      have h2 : eqToHom (by rw [Bicategory.Strict.id_comp] :
          X.arrow ≫ α.f₁ = X.arrow ≫ 𝟙 X.cod ≫ α.f₁) =
          X.arrow ◁ (λ_ α.f₁).inv := by
        rw [Bicategory.Strict.leftUnitor_eqToIso]; simp
      rw [h1, h2]
      bicategory
    dsimp only
    congr 1
    · exact Bicategory.Strict.id_comp α.f₀
    · exact Bicategory.Strict.id_comp α.f₁
    · exact hheq _ _ _ _ hnat
  comp_id {X Y} α := by
    have hheq : ∀ {a₁ a₂ b₁ b₂ : X.dom ⟶ Y.cod} (ha : a₁ = a₂) (hb : b₂ = b₁)
        (u : a₁ ⟶ b₁) (v : a₂ ⟶ b₂),
        u = eqToHom ha ≫ v ≫ eqToHom hb → HEq u v := by
      rintro _ _ _ _ rfl rfl u v h; simpa using h
    have hnat :
        (α_ α.f₀ (𝟙 Y.dom) Y.arrow).hom ≫ (α.f₀ ◁ ((λ_ Y.arrow).hom ≫ (ρ_ Y.arrow).inv)) ≫
          (α_ α.f₀ Y.arrow (𝟙 Y.cod)).inv ≫ (α.nat ▷ 𝟙 Y.cod) ≫
          (α_ X.arrow α.f₁ (𝟙 Y.cod)).hom =
        eqToHom (by rw [Bicategory.Strict.comp_id]) ≫ α.nat ≫
          eqToHom (by rw [Bicategory.Strict.comp_id]) := by
      have h1 : eqToHom (by rw [Bicategory.Strict.comp_id] :
          (α.f₀ ≫ 𝟙 Y.dom) ≫ Y.arrow = α.f₀ ≫ Y.arrow) =
          (ρ_ α.f₀).hom ▷ Y.arrow := by
        rw [Bicategory.Strict.rightUnitor_eqToIso]; simp
      have h2 : eqToHom (by rw [Bicategory.Strict.comp_id] :
          X.arrow ≫ α.f₁ = X.arrow ≫ α.f₁ ≫ 𝟙 Y.cod) =
          X.arrow ◁ (ρ_ α.f₁).inv := by
        rw [Bicategory.Strict.rightUnitor_eqToIso]; simp
      rw [h1, h2]
      bicategory
    dsimp only
    congr 1
    · exact Bicategory.Strict.comp_id α.f₀
    · exact Bicategory.Strict.comp_id α.f₁
    · exact hheq _ _ _ _ hnat
  assoc {W X Y Z} α β γ := by
    have hheq : ∀ {a₁ a₂ b₁ b₂ : W.dom ⟶ Z.cod} (ha : a₁ = a₂) (hb : b₂ = b₁)
        (u : a₁ ⟶ b₁) (v : a₂ ⟶ b₂),
        u = eqToHom ha ≫ v ≫ eqToHom hb → HEq u v := by
      rintro _ _ _ _ rfl rfl u v h; simpa using h
    have ha0 : ((α.f₀ ≫ β.f₀) ≫ γ.f₀) ≫ Z.arrow = (α.f₀ ≫ β.f₀ ≫ γ.f₀) ≫ Z.arrow :=
      congrArg (· ≫ Z.arrow) (Bicategory.Strict.assoc α.f₀ β.f₀ γ.f₀)
    have ha1 : W.arrow ≫ α.f₁ ≫ β.f₁ ≫ γ.f₁ = W.arrow ≫ (α.f₁ ≫ β.f₁) ≫ γ.f₁ :=
      congrArg (W.arrow ≫ ·) (Bicategory.Strict.assoc α.f₁ β.f₁ γ.f₁).symm
    have hnat :
        (α_ (α.f₀ ≫ β.f₀) γ.f₀ Z.arrow).hom ≫ ((α.f₀ ≫ β.f₀) ◁ γ.nat) ≫
          (α_ (α.f₀ ≫ β.f₀) Y.arrow γ.f₁).inv ≫
          (((α_ α.f₀ β.f₀ Y.arrow).hom ≫ (α.f₀ ◁ β.nat) ≫ (α_ α.f₀ X.arrow β.f₁).inv ≫
            (α.nat ▷ β.f₁) ≫ (α_ W.arrow α.f₁ β.f₁).hom) ▷ γ.f₁) ≫
          (α_ W.arrow (α.f₁ ≫ β.f₁) γ.f₁).hom =
        eqToHom ha0 ≫
          ((α_ α.f₀ (β.f₀ ≫ γ.f₀) Z.arrow).hom ≫
            (α.f₀ ◁ ((α_ β.f₀ γ.f₀ Z.arrow).hom ≫ (β.f₀ ◁ γ.nat) ≫
              (α_ β.f₀ Y.arrow γ.f₁).inv ≫ (β.nat ▷ γ.f₁) ≫
              (α_ X.arrow β.f₁ γ.f₁).hom)) ≫
            (α_ α.f₀ X.arrow (β.f₁ ≫ γ.f₁)).inv ≫ (α.nat ▷ (β.f₁ ≫ γ.f₁)) ≫
            (α_ W.arrow α.f₁ (β.f₁ ≫ γ.f₁)).hom) ≫
          eqToHom ha1 := by
      have h1 : eqToHom ha0 = (α_ α.f₀ β.f₀ γ.f₀).hom ▷ Z.arrow := by
        rw [Bicategory.Strict.associator_eqToIso]; simp
      have h2 : eqToHom ha1 = W.arrow ◁ (α_ α.f₁ β.f₁ γ.f₁).inv := by
        rw [Bicategory.Strict.associator_eqToIso]; simp
      rw [h1, h2]
      bicategory
    dsimp only
    congr 1
    · exact Bicategory.Strict.assoc α.f₀ β.f₀ γ.f₀
    · exact Bicategory.Strict.assoc α.f₁ β.f₁ γ.f₁
    · exact hheq _ _ _ _ hnat

theorem main :
    ¬ (∀ (C : Type 1) [Bicategory.{0, 0} C] [Bicategory.Strict C]
        [Limits.HasLimits C] [CartesianMonoidalCategory C] [MonoidalClosed C],
        ∃ (_ : CartesianMonoidalCategory (LaxArrow C)),
          Nonempty (MonoidalClosed (LaxArrow C))) := by
  sorry

end OMA.S_mo_203703
