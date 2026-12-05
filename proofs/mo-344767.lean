import OMAStatements.S_mo_344767

-- Problem: Unitors and projections in cartesian category
-- Upstream: formal-conjectures statements/mo-344767.lean:0 (declaration OMA.S_mo_344767.main)
--
-- Part 1: in additive groups, negating both product projections gives a second
-- cartesian monoidal structure with the same tensor functor and unit, whose
-- unitors, associator and first projection all differ from the original ones.
-- Part 2: for any monoidal structure with the tensor functor and unit of a
-- cartesian one, the projections it induces through its own unitors are the
-- original projections followed by automorphisms, hence still a product cone.

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

namespace OMA.P_mo_344767

universe u v

open OMA.S_mo_344767

section General

variable {C : Type u} [Category.{v} C]

/-- Composing the legs of a limit binary fan with automorphisms gives a limit fan. -/
def isLimitIsoProj {P X Y : C} (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hc : IsLimit (BinaryFan.mk p₁ p₂))
    (e₁ : X ≅ X) (e₂ : Y ≅ Y) :
    IsLimit (BinaryFan.mk (p₁ ≫ e₁.hom) (p₂ ≫ e₂.hom)) :=
  BinaryFan.IsLimit.mk _
    (fun f g => hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)))
    (fun f g => by
      have h : hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ≫ p₁ = f ≫ e₁.inv :=
        hc.fac (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ⟨WalkingPair.left⟩
      change hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ≫ p₁ ≫ e₁.hom = f
      rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (fun f g => by
      have h : hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ≫ p₂ = g ≫ e₂.inv :=
        hc.fac (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ⟨WalkingPair.right⟩
      change hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ≫ p₂ ≫ e₂.hom = g
      rw [← Category.assoc, h, Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (fun f g l h1 h2 => by
      have h1' : l ≫ p₁ ≫ e₁.hom = f := h1
      have h2' : l ≫ p₂ ≫ e₂.hom = g := h2
      apply BinaryFan.IsLimit.hom_ext hc
      · have h : hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ≫ p₁ = f ≫ e₁.inv :=
          hc.fac (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ⟨WalkingPair.left⟩
        change l ≫ p₁ = hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ≫ p₁
        rw [h, ← h1', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · have h : hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ≫ p₂ = g ≫ e₂.inv :=
          hc.fac (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ⟨WalkingPair.right⟩
        change l ≫ p₂ = hc.lift (BinaryFan.mk (f ≫ e₁.inv) (g ≫ e₂.inv)) ≫ p₂
        rw [h, ← h2', Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id])

theorem aux2 [m : CartesianMonoidalCategory C] (n : MonoidalCategory C)
    (hT : @tensor C _ m.toMonoidalCategory = @tensor C _ n)
    (hU : m.tensorUnit = n.tensorUnit) (t : IsTerminal n.tensorUnit) (X Y : C) :
    Nonempty (IsLimit (BinaryFan.mk (n.whiskerLeft X (t.from Y) ≫ (n.rightUnitor X).hom)
      (n.whiskerRight (t.from X) Y ≫ (n.leftUnitor Y).hom))) := by
  have hL : ∀ (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂),
      n.whiskerLeft X g = n.tensorHom (𝟙 X) g :=
    fun X _ _ g => (@MonoidalCategory.id_tensorHom C _ n X _ _ g).symm
  have hR : ∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C),
      n.whiskerRight f Y = n.tensorHom f (𝟙 Y) :=
    fun f Y => (@MonoidalCategory.tensorHom_id C _ n _ _ f Y).symm
  obtain @⟨S⟩ := n
  obtain ⟨tO, wL, wR, tH, tU, α, l, r⟩ := S
  have hU' : (𝟙_ C : C) = tU := hU
  subst hU'
  have hO : (@MonoidalCategoryStruct.tensorObj C _ m.toMonoidalCategoryStruct) = tO := by
    funext X Y
    exact congrArg (fun F => F.obj (X, Y)) hT
  subst hO
  have hH : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂), tH f g = f ⊗ₘ g := by
    intro X₁ Y₁ X₂ Y₂ f g
    have := Functor.congr_hom hT (X := (X₁, X₂)) (Y := (Y₁, Y₂)) (f, g)
    simp only [tensor_map, eqToHom_refl, Category.id_comp, Category.comp_id] at this
    exact this.symm
  have hL' : ∀ (X : C) {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂), wL X g = X ◁ g := by
    intro X Y₁ Y₂ g
    rw [show wL X g = tH (𝟙 X) g from hL X g, hH, id_tensorHom]
  have hR' : ∀ {X₁ X₂ : C} (f : X₁ ⟶ X₂) (Y : C), wR f Y = f ▷ Y := by
    intro X₁ X₂ f Y
    rw [show wR f Y = tH f (𝟙 Y) from hR f Y, hH, tensorHom_id]
  have ht : ∀ Z : C, t.from Z = toUnit Z := fun Z => toUnit_unique _ _
  have e1 : wL X (t.from Y) ≫ (r X).hom = fst X Y ≫ ((ρ_ X).symm ≪≫ r X).hom := by
    rw [hL', ht, fst_def]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  have e2 : wR (t.from X) Y ≫ (l Y).hom = snd X Y ≫ ((λ_ Y).symm ≪≫ l Y).hom := by
    rw [hR', ht, snd_def]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  change Nonempty (IsLimit (BinaryFan.mk (wL X (t.from Y) ≫ (r X).hom)
    (wR (t.from X) Y ≫ (l Y).hom)))
  rw [e1, e2]
  exact ⟨isLimitIsoProj _ _ (tensorProductIsBinaryProduct X Y) _ _⟩

theorem part2 (C : Type u) [Category.{v} C] (m : CartesianMonoidalCategory C)
    (n : MonoidalCategory C) (h : SameTensor m.toMonoidalCategory n) :
    ∃ k : CartesianMonoidalCategory C, k.toMonoidalCategory = n := by
  obtain ⟨hT, hU⟩ := h
  let t : IsTerminal n.tensorUnit := IsTerminal.ofIso m.isTerminalTensorUnit (eqToIso hU)
  exact ⟨{ toMonoidalCategory := n
           isTerminalTensorUnit := t
           fst := fun X Y => n.whiskerLeft X (t.from Y) ≫ (n.rightUnitor X).hom
           snd := fun X Y => n.whiskerRight (t.from X) Y ≫ (n.leftUnitor Y).hom
           fst_def := fun X Y => rfl
           snd_def := fun X Y => rfl
           tensorProductIsBinaryProduct := fun X Y =>
             Classical.choice (aux2 (m := m) n hT hU t X Y) }, rfl⟩

end General

section Neg

variable {C : Type u} [Category.{v} C] [Preadditive C] [CartesianMonoidalCategory C]

/-- Negation of the identity, as an automorphism. -/
def negIso (X : C) : X ≅ X where
  hom := -𝟙 X
  inv := -𝟙 X

/-- The chosen terminal object as a limit cone. -/
def unitCone : LimitCone (Functor.empty.{0} C) :=
  ⟨asEmptyCone (𝟙_ C), isTerminalTensorUnit⟩

/-- The chosen product, with both projections negated. -/
def negCone (X Y : C) : LimitCone (pair X Y) :=
  ⟨_, isLimitIsoProj (fst X Y) (snd X Y) (tensorProductIsBinaryProduct X Y) (negIso X) (negIso Y)⟩

/-- The cartesian monoidal structure built from the negated product cones. -/
abbrev negStruct : CartesianMonoidalCategory C :=
  CartesianMonoidalCategory.ofChosenFiniteProducts unitCone negCone

theorem negStruct_tensorHom {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (negStruct (C := C)).tensorHom f g = f ⊗ₘ g := by
  have h1 := @CartesianMonoidalCategory.tensorHom_fst C _ negStruct _ _ _ _ f g
  have h2 := @CartesianMonoidalCategory.tensorHom_snd C _ negStruct _ _ _ _ f g
  have key : ∀ T : X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂,
      T ≫ (fst Y₁ Y₂ ≫ (negIso Y₁).hom) = (fst X₁ X₂ ≫ (negIso X₁).hom) ≫ f →
      T ≫ (snd Y₁ Y₂ ≫ (negIso Y₂).hom) = (snd X₁ X₂ ≫ (negIso X₂).hom) ≫ g →
      T = f ⊗ₘ g := by
    intro T k1 k2
    simp only [negIso, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
      neg_inj] at k1 k2
    apply CartesianMonoidalCategory.hom_ext
    · rw [k1, tensorHom_fst]
    · rw [k2, tensorHom_snd]
  exact key _ h1 h2

theorem ne_neg {A B : C} (e : A ≅ B) (hB : 𝟙 B ≠ -𝟙 B) : e.hom ≠ e.hom ≫ (negIso B).hom := by
  intro h
  apply hB
  have := congrArg (fun k => e.inv ≫ k) h
  simpa [negIso] using this

theorem generic (X : C) (hX : 𝟙 X ≠ -𝟙 X) :
    SameTensor (inferInstance : CartesianMonoidalCategory C).toMonoidalCategory
      (negStruct (C := C)).toMonoidalCategory ∧
    (∃ X : C, ¬ HEq ((inferInstance : CartesianMonoidalCategory C).toMonoidalCategory.leftUnitor X).hom
      ((negStruct (C := C)).toMonoidalCategory.leftUnitor X).hom) ∧
    (∃ X : C, ¬ HEq ((inferInstance : CartesianMonoidalCategory C).toMonoidalCategory.rightUnitor X).hom
      ((negStruct (C := C)).toMonoidalCategory.rightUnitor X).hom) ∧
    (∃ X Y Z : C, ¬ HEq
      ((inferInstance : CartesianMonoidalCategory C).toMonoidalCategory.associator X Y Z).hom
      ((negStruct (C := C)).toMonoidalCategory.associator X Y Z).hom) ∧
    (∃ X Y : C, ¬ HEq ((inferInstance : CartesianMonoidalCategory C).fst X Y)
      ((negStruct (C := C)).fst X Y)) := by
  refine ⟨⟨CategoryTheory.Functor.ext (fun _ => rfl) (fun A B f => ?_), rfl⟩, ⟨X, ?_⟩, ⟨X, ?_⟩,
    ⟨X, 𝟙_ C, 𝟙_ C, ?_⟩, ⟨X, 𝟙_ C, ?_⟩⟩
  · have e := negStruct_tensorHom (C := C) f.1 f.2
    have e2 : (negStruct (C := C)).tensorHom f.1 f.2 =
        𝟙 _ ≫ (negStruct (C := C)).tensorHom f.1 f.2 ≫ 𝟙 _ := by simp
    exact e.symm.trans e2
  · intro h
    have h' : (λ_ X).hom = snd (𝟙_ C) X ≫ (negIso X).hom := eq_of_heq h
    rw [← leftUnitor_hom] at h'
    exact ne_neg (λ_ X) hX h'
  · intro h
    have h' : (ρ_ X).hom = fst X (𝟙_ C) ≫ (negIso X).hom := eq_of_heq h
    rw [← rightUnitor_hom] at h'
    exact ne_neg (ρ_ X) hX h'
  · intro h
    have h' : (α_ X (𝟙_ C) (𝟙_ C)).hom =
        ((negStruct (C := C)).toMonoidalCategory.associator X (𝟙_ C) (𝟙_ C)).hom := eq_of_heq h
    have hn : (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ (fst X (𝟙_ C ⊗ 𝟙_ C) ≫ (negIso X).hom) =
        (fst (X ⊗ 𝟙_ C) (𝟙_ C) ≫ (negIso (X ⊗ 𝟙_ C)).hom) ≫ (fst X (𝟙_ C) ≫ (negIso X).hom) := by
      rw [h']
      exact @CartesianMonoidalCategory.associator_hom_fst C _ negStruct X (𝟙_ C) (𝟙_ C)
    simp only [negIso, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, neg_neg,
      associator_hom_fst] at hn
    apply ne_neg (ρ_ (X ⊗ 𝟙_ C) ≪≫ ρ_ X) hX
    simp only [Iso.trans_hom, rightUnitor_hom, negIso, Preadditive.comp_neg, Category.comp_id,
      Category.assoc]
    rw [hn]
  · intro h
    have h' : fst X (𝟙_ C) = fst X (𝟙_ C) ≫ (negIso X).hom := eq_of_heq h
    rw [← rightUnitor_hom] at h'
    exact ne_neg (ρ_ X) hX h'

end Neg

theorem canChange : CanChangeCoherence := by
  let _ : CartesianMonoidalCategory AddCommGrpCat.{0} := AddCommGrpCat.cartesianMonoidalCategory
  have hX : 𝟙 (AddCommGrpCat.of ℤ) ≠ -𝟙 (AddCommGrpCat.of ℤ) := by
    intro h
    have := congrArg (fun f => f.hom (1 : ℤ)) h
    simp at this
  refine ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, negStruct, ?_⟩
  exact generic (C := AddCommGrpCat.{0}) _ hX

end OMA.P_mo_344767

theorem OMA.solution : type_of% @OMA.S_mo_344767.main :=
  ⟨OMA.P_mo_344767.canChange, fun C _ m n h => OMA.P_mo_344767.part2 C m n h⟩
