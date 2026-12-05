import OMAStatements.S_mo_354889

namespace OMA_mo_354889_Proof

universe u v w u₁ v₁ u₂ v₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open OMA.S_mo_354889

/-! ### Section 1: Exact pairings, `rightDualIso`, and `rightAdjointMate` helpers -/

section RigidHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private noncomputable abbrev mkHRD {X Y : C} (p : ExactPairing X Y) : HasRightDual X :=
  @HasRightDual.mk C _ _ X Y p

private lemma rightDualIso_hom_coev {X Y₁ Y₂ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    @ExactPairing.coevaluation C _ _ X Y₁ p₁ ≫ X ◁ (rightDualIso p₁ p₂).hom =
      @ExactPairing.coevaluation C _ _ X Y₂ p₂ := by
  have h := @coevaluation_comp_rightAdjointMate C _ _ X X (mkHRD p₂) (mkHRD p₁) (𝟙 X)
  rw [id_whiskerRight, Category.comp_id] at h
  exact h

private lemma rightDualIso_hom_ev {X Y₁ Y₂ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) :
    (rightDualIso p₁ p₂).hom ▷ X ≫ @ExactPairing.evaluation C _ _ X Y₂ p₂ =
      @ExactPairing.evaluation C _ _ X Y₁ p₁ := by
  have h := @rightAdjointMate_comp_evaluation C _ _ X X (mkHRD p₂) (mkHRD p₁) (𝟙 X)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

private lemma rightAdjointMate_eq_of_ev {X X' Y Y' : C}
    (pX : ExactPairing X X') (pY : ExactPairing Y Y')
    (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : g ▷ X ≫ @ExactPairing.evaluation C _ _ X X' pX =
      Y' ◁ f ≫ @ExactPairing.evaluation C _ _ Y Y' pY) :
    g = @rightAdjointMate C _ _ X Y (mkHRD pX) (mkHRD pY) f := by
  let : ExactPairing X X' := pX
  let : ExactPairing Y Y' := pY
  have h1 : (tensorRightHomEquiv Y' X X' (𝟙_ C)) (g ▷ X ≫ ε_ X X') = g ≫ (λ_ X').inv :=
    @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X Y' (mkHRD pX) g
  have h2 : (tensorRightHomEquiv Y' X X' (𝟙_ C)) (Y' ◁ f ≫ ε_ Y Y') =
      (@rightAdjointMate C _ _ X Y (mkHRD pX) (mkHRD pY) f) ≫ (λ_ X').inv :=
    @tensorRightHomEquiv_whiskerLeft_comp_evaluation C _ _ X Y (mkHRD pX) (mkHRD pY) f
  have h3 : g ≫ (λ_ X').inv =
      (@rightAdjointMate C _ _ X Y (mkHRD pX) (mkHRD pY) f) ≫ (λ_ X').inv := by
    rw [← h1, ← h2, h]
  exact (cancel_mono (λ_ X').inv).mp h3

private lemma eq_rightDualIso_hom_of_ev {X Y₁ Y₂ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) (φ : Y₁ ⟶ Y₂)
    (h : φ ▷ X ≫ @ExactPairing.evaluation C _ _ X Y₂ p₂ =
      @ExactPairing.evaluation C _ _ X Y₁ p₁) :
    φ = (rightDualIso p₁ p₂).hom := by
  apply rightAdjointMate_eq_of_ev p₂ p₁ (𝟙 X) φ
  simpa only [MonoidalCategory.whiskerLeft_id, Category.id_comp] using h

private lemma eq_of_comp_rDualEv [RightRigidCategory C] {A B X : C} (g₁ g₂ : A ⟶ B ⊗ rDual X)
    (h : g₁ ▷ X ≫ (α_ B (rDual X) X).hom ≫ B ◁ rDualEv X =
      g₂ ▷ X ≫ (α_ B (rDual X) X).hom ≫ B ◁ rDualEv X) :
    g₁ = g₂ := by
  let : ExactPairing X (rDual X) := rDualPairing X
  apply (tensorRightHomEquiv A X (rDual X) B).symm.injective
  dsimp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  simp only [← Category.assoc]
  exact congr_arg (· ≫ (ρ_ B).hom) (by simpa only [Category.assoc] using h)

private lemma rightDualIso_comp_rightAdjointMate {X X₁ X₂ Y Y₁ Y₂ : C}
    (pX₁ : ExactPairing X X₁) (pX₂ : ExactPairing X X₂)
    (pY₁ : ExactPairing Y Y₁) (pY₂ : ExactPairing Y Y₂) (f : X ⟶ Y) :
    (rightDualIso pY₂ pY₁).hom ≫
      (@rightAdjointMate C _ _ X Y (mkHRD pX₁) (mkHRD pY₁) f) ≫
      (rightDualIso pX₁ pX₂).hom =
      @rightAdjointMate C _ _ X Y (mkHRD pX₂) (mkHRD pY₂) f := by
  apply rightAdjointMate_eq_of_ev pX₂ pY₂ f
  calc
    ((rightDualIso pY₂ pY₁).hom ≫
        (@rightAdjointMate C _ _ X Y (mkHRD pX₁) (mkHRD pY₁) f) ≫
        (rightDualIso pX₁ pX₂).hom) ▷ X ≫
        @ExactPairing.evaluation C _ _ X X₂ pX₂
      = (rightDualIso pY₂ pY₁).hom ▷ X ≫
        (@rightAdjointMate C _ _ X Y (mkHRD pX₁) (mkHRD pY₁) f) ▷ X ≫
        ((rightDualIso pX₁ pX₂).hom ▷ X ≫ @ExactPairing.evaluation C _ _ X X₂ pX₂) := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (rightDualIso pY₂ pY₁).hom ▷ X ≫
        ((@rightAdjointMate C _ _ X Y (mkHRD pX₁) (mkHRD pY₁) f) ▷ X ≫
          @ExactPairing.evaluation C _ _ X X₁ pX₁) := by
        rw [rightDualIso_hom_ev]
    _ = ((rightDualIso pY₂ pY₁).hom ▷ X ≫ Y₁ ◁ f) ≫
        @ExactPairing.evaluation C _ _ Y Y₁ pY₁ := by
        have hmate : (@rightAdjointMate C _ _ X Y (mkHRD pX₁) (mkHRD pY₁) f) ▷ X ≫
            @ExactPairing.evaluation C _ _ X X₁ pX₁ =
            Y₁ ◁ f ≫ @ExactPairing.evaluation C _ _ Y Y₁ pY₁ :=
          @rightAdjointMate_comp_evaluation C _ _ X Y (mkHRD pX₁) (mkHRD pY₁) f
        rw [hmate]; simp only [Category.assoc]
    _ = Y₂ ◁ f ≫ ((rightDualIso pY₂ pY₁).hom ▷ Y ≫
        @ExactPairing.evaluation C _ _ Y Y₁ pY₁) := by
        rw [← whisker_exchange]; simp only [Category.assoc]
    _ = Y₂ ◁ f ≫ @ExactPairing.evaluation C _ _ Y Y₂ pY₂ := by
        rw [rightDualIso_hom_ev]

private lemma rightDualIso_trans {X Y₁ Y₂ Y₃ : C}
    (p₁ : ExactPairing X Y₁) (p₂ : ExactPairing X Y₂) (p₃ : ExactPairing X Y₃) :
    (rightDualIso p₁ p₂).hom ≫ (rightDualIso p₂ p₃).hom = (rightDualIso p₁ p₃).hom := by
  apply eq_rightDualIso_hom_of_ev p₁ p₃
  rw [comp_whiskerRight, Category.assoc, rightDualIso_hom_ev, rightDualIso_hom_ev]

private lemma rDualMap_comp [RightRigidCategory C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    rDualMap (f ≫ g) = rDualMap g ≫ rDualMap f :=
  @comp_rightAdjointMate C _ _ X Y Z
    (RightRigidCategory.rightDual X) (RightRigidCategory.rightDual Y)
    (RightRigidCategory.rightDual Z) f g

private lemma rDualMap_id [RightRigidCategory C] (X : C) :
    rDualMap (𝟙 X) = 𝟙 (rDual X) :=
  @rightAdjointMate_id C _ _ X (RightRigidCategory.rightDual X)

private lemma rDualMap_tensorHom [RightRigidCategory C]
    {A₁ A₂ B₁ B₂ : C} (f : A₁ ⟶ A₂) (g : B₁ ⟶ B₂) :
    rDualMap (f ⊗ₘ g) ≫ (rDualTensorIso A₁ B₁).hom =
      (rDualTensorIso A₂ B₂).hom ≫ (rDualMap g ⊗ₘ rDualMap f) := by
  rw [← Iso.inv_comp_eq]
  have h := rightDualIso_comp_rightAdjointMate
    (rDualPairing (A₁ ⊗ B₁))
    (@ExactPairing.tensor C _ _ A₁ B₁ (rDual A₁) (rDual B₁) (rDualPairing A₁) (rDualPairing B₁))
    (rDualPairing (A₂ ⊗ B₂))
    (@ExactPairing.tensor C _ _ A₂ B₂ (rDual A₂) (rDual B₂) (rDualPairing A₂) (rDualPairing B₂))
    (f ⊗ₘ g)
  have hmate : (rDualMap g ⊗ₘ rDualMap f) =
      @rightAdjointMate C _ _ (A₁ ⊗ B₁) (A₂ ⊗ B₂)
        (mkHRD (@ExactPairing.tensor C _ _ A₁ B₁ (rDual A₁) (rDual B₁)
            (rDualPairing A₁) (rDualPairing B₁)))
        (mkHRD (@ExactPairing.tensor C _ _ A₂ B₂ (rDual A₂) (rDual B₂)
            (rDualPairing A₂) (rDualPairing B₂)))
        (f ⊗ₘ g) := by
    apply rightAdjointMate_eq_of_ev
    let : ExactPairing A₁ (rDual A₁) := rDualPairing A₁
    let : ExactPairing B₁ (rDual B₁) := rDualPairing B₁
    let : ExactPairing A₂ (rDual A₂) := rDualPairing A₂
    let : ExactPairing B₂ (rDual B₂) := rDualPairing B₂
    change (rDualMap g ⊗ₘ rDualMap f) ▷ (A₁ ⊗ B₁) ≫
        (𝟙 _ ⊗≫ rDual B₁ ◁ (rDualEv A₁ ▷ B₁) ⊗≫ rDualEv B₁) =
      (rDual B₂ ⊗ rDual A₂) ◁ (f ⊗ₘ g) ≫
        (𝟙 _ ⊗≫ rDual B₂ ◁ (rDualEv A₂ ▷ B₂) ⊗≫ rDualEv B₂)
    have hf : rDualMap f ▷ A₁ ≫ rDualEv A₁ = rDual A₂ ◁ f ≫ rDualEv A₂ :=
      @rightAdjointMate_comp_evaluation C _ _ A₁ A₂
        (RightRigidCategory.rightDual A₁) (RightRigidCategory.rightDual A₂) f
    have hg : rDualMap g ▷ B₁ ≫ rDualEv B₁ = rDual B₂ ◁ g ≫ rDualEv B₂ :=
      @rightAdjointMate_comp_evaluation C _ _ B₁ B₂
        (RightRigidCategory.rightDual B₁) (RightRigidCategory.rightDual B₂) g
    calc
      (rDualMap g ⊗ₘ rDualMap f) ▷ (A₁ ⊗ B₁) ≫
          (𝟙 _ ⊗≫ rDual B₁ ◁ (rDualEv A₁ ▷ B₁) ⊗≫ rDualEv B₁)
        = 𝟙 _ ⊗≫ rDualMap g ▷ (rDual A₂ ⊗ A₁ ⊗ B₁) ⊗≫
          rDual B₁ ◁ ((rDualMap f ▷ A₁ ≫ rDualEv A₁) ▷ B₁) ⊗≫ rDualEv B₁ := by
          rw [MonoidalCategory.tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ rDualMap g ▷ (rDual A₂ ⊗ A₁ ⊗ B₁) ⊗≫
          rDual B₁ ◁ ((rDual A₂ ◁ f ≫ rDualEv A₂) ▷ B₁) ⊗≫ rDualEv B₁ := by
          rw [hf]
      _ = 𝟙 _ ⊗≫ (rDualMap g ▷ (rDual A₂ ⊗ A₁) ≫
            rDual B₁ ◁ (rDual A₂ ◁ f ≫ rDualEv A₂)) ▷ B₁ ⊗≫ rDualEv B₁ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (rDual B₂ ◁ (rDual A₂ ◁ f ≫ rDualEv A₂) ≫
            rDualMap g ▷ 𝟙_ C) ▷ B₁ ⊗≫ rDualEv B₁ := by
          rw [← whisker_exchange]
      _ = 𝟙 _ ⊗≫ rDual B₂ ◁ (rDual A₂ ◁ f ≫ rDualEv A₂) ▷ B₁ ⊗≫
          (rDualMap g ▷ B₁ ≫ rDualEv B₁) := by
          monoidal
      _ = 𝟙 _ ⊗≫ rDual B₂ ◁ (rDual A₂ ◁ f ≫ rDualEv A₂) ▷ B₁ ⊗≫
          (rDual B₂ ◁ g ≫ rDualEv B₂) := by
          rw [hg]
      _ = 𝟙 _ ⊗≫ rDual B₂ ◁ rDual A₂ ◁ f ▷ B₁ ⊗≫
          rDual B₂ ◁ (rDualEv A₂ ▷ B₁ ≫ 𝟙_ C ◁ g) ⊗≫ rDualEv B₂ := by
          monoidal
      _ = 𝟙 _ ⊗≫ rDual B₂ ◁ rDual A₂ ◁ f ▷ B₁ ⊗≫
          rDual B₂ ◁ ((rDual A₂ ⊗ A₂) ◁ g ≫ rDualEv A₂ ▷ B₂) ⊗≫ rDualEv B₂ := by
          rw [← whisker_exchange]
      _ = (rDual B₂ ⊗ rDual A₂) ◁ (f ⊗ₘ g) ≫
          (𝟙 _ ⊗≫ rDual B₂ ◁ (rDualEv A₂ ▷ B₂) ⊗≫ rDualEv B₂) := by
          rw [MonoidalCategory.tensorHom_def]; monoidal
  rw [hmate, ← h]
  rfl

private lemma rDualMap_whiskerRight [RightRigidCategory C] {A₁ A₂ : C} (f : A₁ ⟶ A₂) (B : C) :
    (rDualTensorIso A₂ B).inv ≫ rDualMap (f ▷ B) =
      (rDual B ◁ rDualMap f) ≫ (rDualTensorIso A₁ B).inv := by
  have h := rDualMap_tensorHom f (𝟙 B)
  rw [tensorHom_id, rDualMap_id, id_tensorHom] at h
  rw [Iso.inv_comp_eq, ← Category.assoc]
  exact (Iso.eq_comp_inv _).mpr h

private lemma rDualMap_whiskerLeft [RightRigidCategory C] (A : C) {B₁ B₂ : C} (g : B₁ ⟶ B₂) :
    rDualMap (A ◁ g) ≫ (rDualTensorIso A B₁).hom =
      (rDualTensorIso A B₂).hom ≫ (rDualMap g ▷ rDual A) := by
  have h := rDualMap_tensorHom (𝟙 A) g
  rw [id_tensorHom, rDualMap_id, tensorHom_id] at h
  exact h

private lemma rightDualIso_tensor_right {X Y Y' Z₁ Z₂ : C}
    (pX : ExactPairing X Y) (pZ₁ : ExactPairing Y' Z₁) (pZ₂ : ExactPairing Y' Z₂) :
    (rightDualIso
      (@ExactPairing.tensor C _ _ X Y' Y Z₁ pX pZ₁)
      (@ExactPairing.tensor C _ _ X Y' Y Z₂ pX pZ₂)).hom =
      (rightDualIso pZ₁ pZ₂).hom ▷ Y := by
  symm
  apply eq_rightDualIso_hom_of_ev
  let : ExactPairing X Y := pX
  let : ExactPairing Y' Z₁ := pZ₁
  let : ExactPairing Y' Z₂ := pZ₂
  change ((rightDualIso pZ₁ pZ₂).hom ▷ Y) ▷ (X ⊗ Y') ≫
      (𝟙 _ ⊗≫ Z₂ ◁ (ε_ X Y ▷ Y') ⊗≫ @ExactPairing.evaluation C _ _ Y' Z₂ pZ₂) =
    (𝟙 _ ⊗≫ Z₁ ◁ (ε_ X Y ▷ Y') ⊗≫ @ExactPairing.evaluation C _ _ Y' Z₁ pZ₁)
  calc
    ((rightDualIso pZ₁ pZ₂).hom ▷ Y) ▷ (X ⊗ Y') ≫
        (𝟙 _ ⊗≫ Z₂ ◁ (ε_ X Y ▷ Y') ⊗≫ @ExactPairing.evaluation C _ _ Y' Z₂ pZ₂)
      = 𝟙 _ ⊗≫ ((rightDualIso pZ₁ pZ₂).hom ▷ (Y ⊗ X) ≫ Z₂ ◁ ε_ X Y) ▷ Y' ⊗≫
        @ExactPairing.evaluation C _ _ Y' Z₂ pZ₂ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (Z₁ ◁ ε_ X Y ≫ (rightDualIso pZ₁ pZ₂).hom ▷ 𝟙_ C) ▷ Y' ⊗≫
        @ExactPairing.evaluation C _ _ Y' Z₂ pZ₂ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ Z₁ ◁ (ε_ X Y ▷ Y') ⊗≫
        ((rightDualIso pZ₁ pZ₂).hom ▷ Y' ≫ @ExactPairing.evaluation C _ _ Y' Z₂ pZ₂) := by
        monoidal
    _ = 𝟙 _ ⊗≫ Z₁ ◁ (ε_ X Y ▷ Y') ⊗≫ @ExactPairing.evaluation C _ _ Y' Z₁ pZ₁ := by
        rw [rightDualIso_hom_ev]

private lemma rightDualIso_tensor_left {X Y Y' Z₁ Z₂ : C}
    (pZ₁ : ExactPairing Y' Z₁) (pZ₂ : ExactPairing Y' Z₂) (pX : ExactPairing X Y) :
    (rightDualIso
      (@ExactPairing.tensor C _ _ Y' X Z₁ Y pZ₁ pX)
      (@ExactPairing.tensor C _ _ Y' X Z₂ Y pZ₂ pX)).hom =
      Y ◁ (rightDualIso pZ₁ pZ₂).hom := by
  symm
  apply eq_rightDualIso_hom_of_ev
  let : ExactPairing X Y := pX
  let : ExactPairing Y' Z₁ := pZ₁
  let : ExactPairing Y' Z₂ := pZ₂
  change (Y ◁ (rightDualIso pZ₁ pZ₂).hom) ▷ (Y' ⊗ X) ≫
      (𝟙 _ ⊗≫ Y ◁ (@ExactPairing.evaluation C _ _ Y' Z₂ pZ₂ ▷ X) ⊗≫ ε_ X Y) =
    (𝟙 _ ⊗≫ Y ◁ (@ExactPairing.evaluation C _ _ Y' Z₁ pZ₁ ▷ X) ⊗≫ ε_ X Y)
  calc
    (Y ◁ (rightDualIso pZ₁ pZ₂).hom) ▷ (Y' ⊗ X) ≫
        (𝟙 _ ⊗≫ Y ◁ (@ExactPairing.evaluation C _ _ Y' Z₂ pZ₂ ▷ X) ⊗≫ ε_ X Y)
      = 𝟙 _ ⊗≫ Y ◁ (((rightDualIso pZ₁ pZ₂).hom ▷ Y' ≫
          @ExactPairing.evaluation C _ _ Y' Z₂ pZ₂) ▷ X) ⊗≫ ε_ X Y := by
        monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ (@ExactPairing.evaluation C _ _ Y' Z₁ pZ₁ ▷ X) ⊗≫ ε_ X Y := by
        rw [rightDualIso_hom_ev]

end RigidHelpers

/-! ### Section 2: Strong monoidal pivotal functors preserve quantum dimensions -/

section PivotalFunctorDim

variable {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
  [RigidCategory D] [PivotalCategory D]
variable {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  [RigidCategory C] [PivotalCategory C]

private lemma map_quantumDimLeft (F : D ⥤ C) [F.Monoidal] [IsPivotalFunctor F] (X : D) :
    ε F ≫ F.map (quantumDimLeft X) ≫ η F = quantumDimLeft (F.obj X) := by
  let φ : F.obj (rDual X) ≅ rDual (F.obj X) := mapRightDualIso F X
  let φ' : F.obj (rDual (rDual X)) ≅ rDual (F.obj (rDual X)) := mapRightDualIso F (rDual X)
  let ψ : F.obj (rDual (rDual X)) ≅ rDual (rDual (F.obj X)) :=
    mapDoubleRightDualIso F X
  have hcoev : ε F ≫ F.map (rDualCoev X) ≫ δ F X (rDual X) ≫ F.obj X ◁ φ.hom =
      rDualCoev (F.obj X) := by
    have h := rightDualIso_hom_coev (mapExactPairing F (rDualPairing X)) (rDualPairing (F.obj X))
    change (ε F ≫ F.map (rDualCoev X) ≫ δ F X (rDual X)) ≫ F.obj X ◁ φ.hom =
      rDualCoev (F.obj X) at h
    simpa only [Category.assoc] using h
  have hev' : φ'.hom ▷ F.obj (rDual X) ≫ rDualEv (F.obj (rDual X)) =
      μ F (rDual (rDual X)) (rDual X) ≫ F.map (rDualEv (rDual X)) ≫ η F := by
    have h := rightDualIso_hom_ev (mapExactPairing F (rDualPairing (rDual X)))
      (rDualPairing (F.obj (rDual X)))
    change φ'.hom ▷ F.obj (rDual X) ≫ rDualEv (F.obj (rDual X)) =
      μ F (rDual (rDual X)) (rDual X) ≫ F.map (rDualEv (rDual X)) ≫ η F at h
    exact h
  have hmate : rDualMap φ.inv ▷ rDual (F.obj X) ≫ rDualEv (rDual (F.obj X)) =
      rDual (F.obj (rDual X)) ◁ φ.inv ≫ rDualEv (F.obj (rDual X)) :=
    @rightAdjointMate_comp_evaluation C _ _ (rDual (F.obj X)) (F.obj (rDual X))
      (RightRigidCategory.rightDual (rDual (F.obj X)))
      (RightRigidCategory.rightDual (F.obj (rDual X))) φ.inv
  have hψev : F.obj (rDual (rDual X)) ◁ φ.hom ≫
      ψ.hom ▷ rDual (F.obj X) ≫ rDualEv (rDual (F.obj X)) =
      μ F (rDual (rDual X)) (rDual X) ≫ F.map (rDualEv (rDual X)) ≫ η F := by
    calc
      F.obj (rDual (rDual X)) ◁ φ.hom ≫
          ψ.hom ▷ rDual (F.obj X) ≫ rDualEv (rDual (F.obj X))
        = (F.obj (rDual (rDual X)) ◁ φ.hom ≫ φ'.hom ▷ rDual (F.obj X)) ≫
          (rDualMap φ.inv ▷ rDual (F.obj X) ≫ rDualEv (rDual (F.obj X))) := by
          change F.obj (rDual (rDual X)) ◁ φ.hom ≫
            (φ'.hom ≫ rDualMap φ.inv) ▷ rDual (F.obj X) ≫ rDualEv (rDual (F.obj X)) = _
          rw [comp_whiskerRight]; simp only [Category.assoc]
      _ = (φ'.hom ▷ F.obj (rDual X) ≫ rDual (F.obj (rDual X)) ◁ φ.hom) ≫
          (rDual (F.obj (rDual X)) ◁ φ.inv ≫ rDualEv (F.obj (rDual X))) := by
          rw [← whisker_exchange, hmate]
      _ = φ'.hom ▷ F.obj (rDual X) ≫ rDualEv (F.obj (rDual X)) := by
          simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
            Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = μ F (rDual (rDual X)) (rDual X) ≫ F.map (rDualEv (rDual X)) ≫ η F := hev'
  have hpiv : F.map (PivotalCategory.pivotalIso X).hom ≫ ψ.hom =
      (PivotalCategory.pivotalIso (F.obj X)).hom :=
    IsPivotalFunctor.map_pivotalIso X
  let jX : X ⟶ rDual (rDual X) := (PivotalCategory.pivotalIso X).hom
  let jFX : F.obj X ⟶ rDual (rDual (F.obj X)) := (PivotalCategory.pivotalIso (F.obj X)).hom
  have hpiv' : F.map jX ≫ ψ.hom = jFX := hpiv
  have hdimD : quantumDimLeft X = rDualCoev X ≫ jX ▷ rDual X ≫ rDualEv (rDual X) := by
    simp only [quantumDimLeft, quantumTraceLeft, Category.id_comp]; rfl
  have hdimC : quantumDimLeft (F.obj X) =
      rDualCoev (F.obj X) ≫ jFX ▷ rDual (F.obj X) ≫ rDualEv (rDual (F.obj X)) := by
    simp only [quantumDimLeft, quantumTraceLeft, Category.id_comp]; rfl
  rw [hdimD, hdimC]
  calc
    ε F ≫ F.map (rDualCoev X ≫ jX ▷ rDual X ≫ rDualEv (rDual X)) ≫ η F
      = ε F ≫ F.map (rDualCoev X) ≫
        (F.map (jX ▷ rDual X) ≫ δ F (rDual (rDual X)) (rDual X)) ≫
        μ F (rDual (rDual X)) (rDual X) ≫ F.map (rDualEv (rDual X)) ≫ η F := by
        rw [Functor.map_comp, Functor.map_comp]
        simp only [Category.assoc, Functor.Monoidal.δ_μ_assoc]
    _ = ε F ≫ F.map (rDualCoev X) ≫
        (δ F X (rDual X) ≫ F.map jX ▷ F.obj (rDual X)) ≫
        μ F (rDual (rDual X)) (rDual X) ≫ F.map (rDualEv (rDual X)) ≫ η F := by
        rw [Functor.OplaxMonoidal.δ_natural_left]
    _ = ε F ≫ F.map (rDualCoev X) ≫ δ F X (rDual X) ≫
        (F.map jX ▷ F.obj (rDual X) ≫ F.obj (rDual (rDual X)) ◁ φ.hom) ≫
        ψ.hom ▷ rDual (F.obj X) ≫ rDualEv (rDual (F.obj X)) := by
        rw [← hψev]; simp only [Category.assoc]
    _ = (ε F ≫ F.map (rDualCoev X) ≫ δ F X (rDual X) ≫ F.obj X ◁ φ.hom) ≫
        (F.map jX ≫ ψ.hom) ▷ rDual (F.obj X) ≫
        rDualEv (rDual (F.obj X)) := by
        rw [← whisker_exchange, comp_whiskerRight]; simp only [Category.assoc]
    _ = rDualCoev (F.obj X) ≫ jFX ▷ rDual (F.obj X) ≫ rDualEv (rDual (F.obj X)) := by
        rw [hcoev, hpiv']

end PivotalFunctorDim

/-! ### Section 3: Rigid, pivotal, and spherical structure on `Center C` (EGNO Ex. 7.13.5–7.13.6) -/

section CenterStructure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

private noncomputable abbrev lDual (U : C) : C :=
  @HasLeftDual.leftDual C _ _ U (LeftRigidCategory.leftDual U)

private noncomputable abbrev lDualPairing (U : C) : ExactPairing (lDual U) U :=
  @HasLeftDual.exact C _ _ U (LeftRigidCategory.leftDual U)

private noncomputable abbrev lDualEv (U : C) : U ⊗ lDual U ⟶ 𝟙_ C :=
  @ExactPairing.evaluation C _ _ (lDual U) U (lDualPairing U)

omit [RigidCategory C] in
private lemma halfBraiding_unit {X : C} (b : HalfBraiding X) :
    (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  let g : X ⟶ X := (ρ_ X).inv ≫ (b.β (𝟙_ C)).hom ≫ (λ_ X).hom
  have : IsIso g := inferInstance
  have hfg : (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ g ≫ (λ_ X).inv := by
    simp [g]
  have hnat := b.naturality (λ_ (𝟙_ C)).hom
  rw [b.monoidal, hfg] at hnat
  have hgg : g = g ≫ g := by
    calc
      g = (ρ_ X).inv ≫ (ρ_ (X ⊗ 𝟙_ C)).inv ≫ (α_ X (𝟙_ C) (𝟙_ C)).hom ≫
          (X ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ X).hom ≫ g ≫ (λ_ X).inv) ≫ (λ_ X).hom := by
          monoidal
      _ = (ρ_ X).inv ≫ (ρ_ (X ⊗ 𝟙_ C)).inv ≫ (α_ X (𝟙_ C) (𝟙_ C)).hom ≫
          (((α_ X (𝟙_ C) (𝟙_ C)).inv ≫ ((ρ_ X).hom ≫ g ≫ (λ_ X).inv) ▷ 𝟙_ C ≫
            (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ 𝟙_ C ◁ ((ρ_ X).hom ≫ g ≫ (λ_ X).inv) ≫
            (α_ (𝟙_ C) (𝟙_ C) X).inv) ≫ (λ_ (𝟙_ C)).hom ▷ X) ≫ (λ_ X).hom := by
          rw [hnat]
      _ = g ≫ g := by
          monoidal
  have hg1 : g = 𝟙 X := by
    have h2 : g ≫ 𝟙 X = g ≫ g := by simpa only [Category.comp_id] using hgg
    exact ((cancel_epi g).mp h2).symm
  rw [hfg, hg1, Category.id_comp]

omit [RigidCategory C] in
private lemma halfBraiding_monoidal_inv {X : C} (b : HalfBraiding X) (U U' : C) :
    (b.β (U ⊗ U')).inv =
      (α_ U U' X).hom ≫ U ◁ (b.β U').inv ≫ (α_ U X U').inv ≫
        (b.β U).inv ▷ U' ≫ (α_ X U U').hom := by
  symm
  apply Iso.inv_ext'
  rw [b.monoidal]
  simp

omit [RigidCategory C] in
private lemma halfBraiding_naturality_inv {X : C} (b : HalfBraiding X) {U U' : C} (f : U ⟶ U') :
    (f ▷ X) ≫ (b.β U').inv = (b.β U).inv ≫ (X ◁ f) := by
  rw [Iso.comp_inv_eq, Category.assoc, b.naturality f, Iso.inv_hom_id_assoc]

private noncomputable def dualHalfBraidingHom {X : C} (b : HalfBraiding X) (U : C) :
    rDual X ⊗ U ⟶ U ⊗ rDual X :=
  𝟙 _ ⊗≫ (rDual X ⊗ U) ◁ rDualCoev X ⊗≫ (rDual X ◁ (b.β U).inv) ▷ rDual X ⊗≫
    rDualEv X ▷ (U ⊗ rDual X) ⊗≫ 𝟙 _

private lemma dualHalfBraidingHom_ev {X : C} (b : HalfBraiding X) (U : C) :
    dualHalfBraidingHom b U ▷ X ≫ (α_ U (rDual X) X).hom ≫ U ◁ rDualEv X =
      (α_ (rDual X) U X).hom ≫ rDual X ◁ (b.β U).inv ≫ (α_ (rDual X) X U).inv ≫
        rDualEv X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
  let : ExactPairing X (rDual X) := rDualPairing X
  dsimp only [dualHalfBraidingHom]
  calc
    (𝟙 _ ⊗≫ (rDual X ⊗ U) ◁ rDualCoev X ⊗≫ (rDual X ◁ (b.β U).inv) ▷ rDual X ⊗≫
        rDualEv X ▷ (U ⊗ rDual X) ⊗≫ 𝟙 _) ▷ X ≫
        (α_ U (rDual X) X).hom ≫ U ◁ rDualEv X
      = 𝟙 _ ⊗≫ (rDual X ⊗ U) ◁ rDualCoev X ▷ X ⊗≫ (rDual X ◁ (b.β U).inv) ▷ (rDual X ⊗ X) ⊗≫
        (rDualEv X ▷ (U ⊗ rDual X ⊗ X) ≫ 𝟙_ C ◁ (U ◁ rDualEv X)) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (rDual X ⊗ U) ◁ rDualCoev X ▷ X ⊗≫
        ((rDual X ◁ (b.β U).inv) ▷ (rDual X ⊗ X) ≫ (rDual X ⊗ X ⊗ U) ◁ rDualEv X) ⊗≫
        rDualEv X ▷ U ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (rDual X ⊗ U) ◁ (rDualCoev X ▷ X ⊗≫ X ◁ rDualEv X) ⊗≫
        rDual X ◁ (b.β U).inv ⊗≫ rDualEv X ▷ U ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = (α_ (rDual X) U X).hom ≫ rDual X ◁ (b.β U).inv ≫ (α_ (rDual X) X U).inv ≫
        rDualEv X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal

private noncomputable abbrev tensorPairingLeft (X U : C) :
    ExactPairing (X ⊗ lDual U) (U ⊗ rDual X) :=
  @ExactPairing.tensor C _ _ X (lDual U) (rDual X) U (rDualPairing X) (lDualPairing U)

private noncomputable abbrev tensorPairingRight (X U : C) :
    ExactPairing (lDual U ⊗ X) (rDual X ⊗ U) :=
  @ExactPairing.tensor C _ _ (lDual U) X U (rDual X) (lDualPairing U) (rDualPairing X)

private noncomputable def dualHalfBraidingMate {X : C} (b : HalfBraiding X) (U : C) :
    rDual X ⊗ U ≅ U ⊗ rDual X where
  hom := @rightAdjointMate C _ _ (X ⊗ lDual U) (lDual U ⊗ X)
    (mkHRD (tensorPairingLeft X U))
    (mkHRD (tensorPairingRight X U))
    (b.β (lDual U)).hom
  inv := @rightAdjointMate C _ _ (lDual U ⊗ X) (X ⊗ lDual U)
    (mkHRD (tensorPairingRight X U))
    (mkHRD (tensorPairingLeft X U))
    (b.β (lDual U)).inv
  hom_inv_id := by
    rw [← @comp_rightAdjointMate C _ _ (lDual U ⊗ X) (X ⊗ lDual U) (lDual U ⊗ X)
      (mkHRD (tensorPairingRight X U))
      (mkHRD (tensorPairingLeft X U))
      (mkHRD (tensorPairingRight X U)),
      Iso.inv_hom_id, @rightAdjointMate_id]
    rfl
  inv_hom_id := by
    rw [← @comp_rightAdjointMate C _ _ (X ⊗ lDual U) (lDual U ⊗ X) (X ⊗ lDual U)
      (mkHRD (tensorPairingLeft X U))
      (mkHRD (tensorPairingRight X U))
      (mkHRD (tensorPairingLeft X U)),
      Iso.hom_inv_id, @rightAdjointMate_id]
    rfl

private lemma dualHalfBraidingMate_hom_eq {X : C} (b : HalfBraiding X) (U : C) :
    (dualHalfBraidingMate b U).hom = dualHalfBraidingHom b U := by
  symm
  apply rightAdjointMate_eq_of_ev (tensorPairingLeft X U) (tensorPairingRight X U)
    (b.β (lDual U)).hom (dualHalfBraidingHom b U)
  let : ExactPairing X (rDual X) := rDualPairing X
  let : ExactPairing (lDual U) U := lDualPairing U
  change dualHalfBraidingHom b U ▷ (X ⊗ lDual U) ≫
      (𝟙 _ ⊗≫ U ◁ (rDualEv X ▷ lDual U) ⊗≫ lDualEv U) =
    (rDual X ⊗ U) ◁ (b.β (lDual U)).hom ≫
      (𝟙 _ ⊗≫ rDual X ◁ (lDualEv U ▷ X) ⊗≫ rDualEv X)
  have hev_nat : U ◁ (b.β (lDual U)).hom ⊗≫ lDualEv U ▷ X =
      (α_ U X (lDual U)).inv ≫ (b.β U).inv ▷ lDual U ⊗≫ X ◁ lDualEv U ⊗≫
        (ρ_ X).hom ≫ (λ_ X).inv := by
    have hnat := b.naturality (lDualEv U)
    rw [b.monoidal, halfBraiding_unit b] at hnat
    simp only [Category.assoc] at hnat
    calc
      U ◁ (b.β (lDual U)).hom ⊗≫ lDualEv U ▷ X
        = (α_ U X (lDual U)).inv ≫ (b.β U).inv ▷ lDual U ≫ (α_ X U (lDual U)).hom ≫
          ((α_ X U (lDual U)).inv ≫ (b.β U).hom ▷ lDual U ≫ (α_ U X (lDual U)).hom ≫
            U ◁ (b.β (lDual U)).hom ≫ (α_ U (lDual U) X).inv ≫ lDualEv U ▷ X) := by
          simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
            id_whiskerRight, Category.id_comp]
          monoidal
      _ = (α_ U X (lDual U)).inv ≫ (b.β U).inv ▷ lDual U ≫ (α_ X U (lDual U)).hom ≫
          (X ◁ lDualEv U ≫ (ρ_ X).hom ≫ (λ_ X).inv) := by
          rw [← hnat]
      _ = (α_ U X (lDual U)).inv ≫ (b.β U).inv ▷ lDual U ⊗≫ X ◁ lDualEv U ⊗≫
          (ρ_ X).hom ≫ (λ_ X).inv := by
          monoidal
  calc
    dualHalfBraidingHom b U ▷ (X ⊗ lDual U) ≫
        (𝟙 _ ⊗≫ U ◁ (rDualEv X ▷ lDual U) ⊗≫ lDualEv U)
      = 𝟙 _ ⊗≫ (dualHalfBraidingHom b U ▷ X ≫ (α_ U (rDual X) X).hom ≫ U ◁ rDualEv X) ▷
          lDual U ⊗≫ lDualEv U := by
        monoidal
    _ = 𝟙 _ ⊗≫ ((α_ (rDual X) U X).hom ≫ rDual X ◁ (b.β U).inv ≫ (α_ (rDual X) X U).inv ≫
          rDualEv X ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) ▷ lDual U ⊗≫ lDualEv U := by
        rw [dualHalfBraidingHom_ev]
    _ = 𝟙 _ ⊗≫ (rDual X ◁ (b.β U).inv) ▷ lDual U ⊗≫
        (rDualEv X ▷ (U ⊗ lDual U) ≫ 𝟙_ C ◁ lDualEv U) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ rDual X ◁ ((α_ U X (lDual U)).inv ≫ (b.β U).inv ▷ lDual U ⊗≫
          X ◁ lDualEv U ⊗≫ (ρ_ X).hom ≫ (λ_ X).inv) ⊗≫ rDualEv X := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ rDual X ◁ (U ◁ (b.β (lDual U)).hom ⊗≫ lDualEv U ▷ X) ⊗≫ rDualEv X := by
        rw [← hev_nat]
    _ = (rDual X ⊗ U) ◁ (b.β (lDual U)).hom ≫
        (𝟙 _ ⊗≫ rDual X ◁ (lDualEv U ▷ X) ⊗≫ rDualEv X) := by
        monoidal

private noncomputable def dualHalfBraiding {X : C} (b : HalfBraiding X) :
    HalfBraiding (rDual X) where
  β U := dualHalfBraidingMate b U
  monoidal U U' := by
    rw [dualHalfBraidingMate_hom_eq, dualHalfBraidingMate_hom_eq, dualHalfBraidingMate_hom_eq]
    apply eq_of_comp_rDualEv
    calc
      dualHalfBraidingHom b (U ⊗ U') ▷ X ≫ (α_ (U ⊗ U') (rDual X) X).hom ≫
          (U ⊗ U') ◁ rDualEv X
        = (α_ (rDual X) (U ⊗ U') X).hom ≫ rDual X ◁ (b.β (U ⊗ U')).inv ≫
          (α_ (rDual X) X (U ⊗ U')).inv ≫ rDualEv X ▷ (U ⊗ U') ≫
          (λ_ (U ⊗ U')).hom ≫ (ρ_ (U ⊗ U')).inv := dualHalfBraidingHom_ev b (U ⊗ U')
      _ = 𝟙 _ ⊗≫ rDual X ◁ U ◁ (b.β U').inv ⊗≫ rDual X ◁ (b.β U).inv ▷ U' ⊗≫
          rDualEv X ▷ (U ⊗ U') ⊗≫ 𝟙 _ := by
          rw [halfBraiding_monoidal_inv]; monoidal
      _ = 𝟙 _ ⊗≫ rDual X ◁ U ◁ (b.β U').inv ⊗≫
          (dualHalfBraidingHom b U ▷ X ≫ (α_ U (rDual X) X).hom ≫ U ◁ rDualEv X) ▷ U' ⊗≫
          𝟙 _ := by
          rw [dualHalfBraidingHom_ev]; monoidal
      _ = 𝟙 _ ⊗≫ (rDual X ◁ U ◁ (b.β U').inv ⊗≫ dualHalfBraidingHom b U ▷ (X ⊗ U')) ⊗≫
          U ◁ rDualEv X ▷ U' ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (dualHalfBraidingHom b U ▷ (U' ⊗ X) ⊗≫ U ◁ rDual X ◁ (b.β U').inv) ⊗≫
          U ◁ rDualEv X ▷ U' ⊗≫ 𝟙 _ := by
          have hw : (rDual X ⊗ U) ◁ (b.β U').inv ≫ dualHalfBraidingHom b U ▷ (X ⊗ U') =
              dualHalfBraidingHom b U ▷ (U' ⊗ X) ≫ (U ⊗ rDual X) ◁ (b.β U').inv :=
            whisker_exchange (dualHalfBraidingHom b U) (b.β U').inv
          calc
            _ = 𝟙 _ ⊗≫ ((rDual X ⊗ U) ◁ (b.β U').inv ≫
                dualHalfBraidingHom b U ▷ (X ⊗ U')) ⊗≫ U ◁ rDualEv X ▷ U' ⊗≫ 𝟙 _ := by
                monoidal
            _ = 𝟙 _ ⊗≫ (dualHalfBraidingHom b U ▷ (U' ⊗ X) ≫
                (U ⊗ rDual X) ◁ (b.β U').inv) ⊗≫ U ◁ rDualEv X ▷ U' ⊗≫ 𝟙 _ := by
                rw [hw]
            _ = _ := by monoidal
      _ = 𝟙 _ ⊗≫ dualHalfBraidingHom b U ▷ (U' ⊗ X) ⊗≫
          U ◁ (dualHalfBraidingHom b U' ▷ X ≫ (α_ U' (rDual X) X).hom ≫ U' ◁ rDualEv X) ⊗≫
          𝟙 _ := by
          rw [dualHalfBraidingHom_ev]; monoidal
      _ = ((α_ (rDual X) U U').inv ≫ dualHalfBraidingHom b U ▷ U' ≫ (α_ U (rDual X) U').hom ≫
          U ◁ dualHalfBraidingHom b U' ≫ (α_ U U' (rDual X)).inv) ▷ X ≫
          (α_ (U ⊗ U') (rDual X) X).hom ≫ (U ⊗ U') ◁ rDualEv X := by
          monoidal
  naturality {U U'} f := by
    rw [dualHalfBraidingMate_hom_eq, dualHalfBraidingMate_hom_eq]
    apply eq_of_comp_rDualEv
    calc
      (rDual X ◁ f ≫ dualHalfBraidingHom b U') ▷ X ≫ (α_ U' (rDual X) X).hom ≫ U' ◁ rDualEv X
        = (rDual X ◁ f) ▷ X ≫ (dualHalfBraidingHom b U' ▷ X ≫ (α_ U' (rDual X) X).hom ≫
          U' ◁ rDualEv X) := by
          rw [comp_whiskerRight, Category.assoc]
      _ = (rDual X ◁ f) ▷ X ≫ ((α_ (rDual X) U' X).hom ≫ rDual X ◁ (b.β U').inv ≫
          (α_ (rDual X) X U').inv ≫ rDualEv X ▷ U' ≫ (λ_ U').hom ≫ (ρ_ U').inv) := by
          rw [dualHalfBraidingHom_ev]
      _ = 𝟙 _ ⊗≫ rDual X ◁ (f ▷ X ≫ (b.β U').inv) ⊗≫ rDualEv X ▷ U' ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ rDual X ◁ ((b.β U).inv ≫ X ◁ f) ⊗≫ rDualEv X ▷ U' ⊗≫ 𝟙 _ := by
          rw [halfBraiding_naturality_inv]
      _ = 𝟙 _ ⊗≫ rDual X ◁ (b.β U).inv ⊗≫ ((rDual X ⊗ X) ◁ f ≫ rDualEv X ▷ U') ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ rDual X ◁ (b.β U).inv ⊗≫ (rDualEv X ▷ U ≫ 𝟙_ C ◁ f) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = (dualHalfBraidingHom b U ▷ X ≫ (α_ U (rDual X) X).hom ≫ U ◁ rDualEv X) ≫
          f ▷ 𝟙_ C := by
          rw [dualHalfBraidingHom_ev]; monoidal
      _ = 𝟙 _ ⊗≫ dualHalfBraidingHom b U ▷ X ⊗≫ (U ◁ rDualEv X ≫ f ▷ 𝟙_ C) := by
          monoidal
      _ = 𝟙 _ ⊗≫ dualHalfBraidingHom b U ▷ X ⊗≫ (f ▷ (rDual X ⊗ X) ≫ U' ◁ rDualEv X) := by
          rw [whisker_exchange]
      _ = (dualHalfBraidingHom b U ≫ f ▷ rDual X) ▷ X ≫ (α_ U' (rDual X) X).hom ≫
          U' ◁ rDualEv X := by
          monoidal

private noncomputable def centerRDualObj (Z : Center C) : Center C :=
  ⟨rDual Z.1, dualHalfBraiding Z.2⟩

private lemma centerCoev_comm (Z : Center C) (U : C) :
    rDualCoev Z.1 ▷ U ≫ ((Z ⊗ centerRDualObj Z).2.β U).hom =
      ((𝟙_ (Center C)).2.β U).hom ≫ U ◁ rDualCoev Z.1 := by
  let : ExactPairing Z.1 (rDual Z.1) := rDualPairing Z.1
  change rDualCoev Z.1 ▷ U ≫
      ((α_ Z.1 (rDual Z.1) U).hom ≫ Z.1 ◁ (dualHalfBraidingMate Z.2 U).hom ≫
        (α_ Z.1 U (rDual Z.1)).inv ≫ (Z.2.β U).hom ▷ rDual Z.1 ≫
        (α_ U Z.1 (rDual Z.1)).hom) =
    ((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ rDualCoev Z.1
  rw [dualHalfBraidingMate_hom_eq]
  apply (cancel_mono (α_ U Z.1 (rDual Z.1)).inv).mp
  apply eq_of_comp_rDualEv
  calc
    ((rDualCoev Z.1 ▷ U ≫ ((α_ Z.1 (rDual Z.1) U).hom ≫ Z.1 ◁ dualHalfBraidingHom Z.2 U ≫
        (α_ Z.1 U (rDual Z.1)).inv ≫ (Z.2.β U).hom ▷ rDual Z.1 ≫
        (α_ U Z.1 (rDual Z.1)).hom)) ≫ (α_ U Z.1 (rDual Z.1)).inv) ▷ Z.1 ≫
        (α_ (U ⊗ Z.1) (rDual Z.1) Z.1).hom ≫ (U ⊗ Z.1) ◁ rDualEv Z.1
      = 𝟙 _ ⊗≫ rDualCoev Z.1 ▷ (U ⊗ Z.1) ⊗≫
        Z.1 ◁ dualHalfBraidingHom Z.2 U ▷ Z.1 ⊗≫
        ((Z.2.β U).hom ▷ (rDual Z.1 ⊗ Z.1) ≫ (U ⊗ Z.1) ◁ rDualEv Z.1) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ rDualCoev Z.1 ▷ (U ⊗ Z.1) ⊗≫
        Z.1 ◁ (dualHalfBraidingHom Z.2 U ▷ Z.1 ≫ (α_ U (rDual Z.1) Z.1).hom ≫
          U ◁ rDualEv Z.1) ⊗≫ (Z.2.β U).hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Z.2.β U).inv ⊗≫ (rDualCoev Z.1 ▷ Z.1 ⊗≫ Z.1 ◁ rDualEv Z.1) ▷ U ⊗≫
        (Z.2.β U).hom ⊗≫ 𝟙 _ := by
        rw [dualHalfBraidingHom_ev]
        calc
          _ = 𝟙 _ ⊗≫ (rDualCoev Z.1 ▷ (U ⊗ Z.1) ≫ (Z.1 ⊗ rDual Z.1) ◁ (Z.2.β U).inv) ⊗≫
              (Z.1 ◁ (rDualEv Z.1 ▷ U)) ⊗≫ (Z.2.β U).hom ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ (Z.2.β U).inv ≫ rDualCoev Z.1 ▷ (Z.1 ⊗ U)) ⊗≫
              (Z.1 ◁ (rDualEv Z.1 ▷ U)) ⊗≫ (Z.2.β U).hom ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange]
          _ = _ := by monoidal
    _ = 𝟙 _ ⊗≫ (U ◁ rDualCoev Z.1) ▷ Z.1 ⊗≫ (U ⊗ Z.1) ◁ rDualEv Z.1 := by
        rw [ExactPairing.evaluation_coevaluation'']
        calc
          _ = 𝟙 _ ⊗≫ ((Z.2.β U).inv ≫ (Z.2.β U).hom) ⊗≫ 𝟙 _ := by monoidal
          _ = 𝟙 _ ⊗≫ U ◁ ((λ_ Z.1).hom ≫ (ρ_ Z.1).inv) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; monoidal
          _ = 𝟙 _ ⊗≫ U ◁ (rDualCoev Z.1 ▷ Z.1 ≫ (α_ Z.1 (rDual Z.1) Z.1).hom ≫
                Z.1 ◁ rDualEv Z.1) ⊗≫ 𝟙 _ := by
              rw [ExactPairing.evaluation_coevaluation]
          _ = _ := by monoidal
    _ = ((((λ_ U).hom ≫ (ρ_ U).inv) ≫ U ◁ rDualCoev Z.1) ≫ (α_ U Z.1 (rDual Z.1)).inv) ▷ Z.1 ≫
        (α_ (U ⊗ Z.1) (rDual Z.1) Z.1).hom ≫ (U ⊗ Z.1) ◁ rDualEv Z.1 := by
        monoidal

private lemma centerEv_comm (Z : Center C) (U : C) :
    rDualEv Z.1 ▷ U ≫ ((𝟙_ (Center C)).2.β U).hom =
      ((centerRDualObj Z ⊗ Z).2.β U).hom ≫ U ◁ rDualEv Z.1 := by
  change rDualEv Z.1 ▷ U ≫ ((λ_ U).hom ≫ (ρ_ U).inv) =
    ((α_ (rDual Z.1) Z.1 U).hom ≫ rDual Z.1 ◁ (Z.2.β U).hom ≫
      (α_ (rDual Z.1) U Z.1).inv ≫ (dualHalfBraidingMate Z.2 U).hom ▷ Z.1 ≫
      (α_ U (rDual Z.1) Z.1).hom) ≫ U ◁ rDualEv Z.1
  rw [dualHalfBraidingMate_hom_eq]
  symm
  calc
    ((α_ (rDual Z.1) Z.1 U).hom ≫ rDual Z.1 ◁ (Z.2.β U).hom ≫
        (α_ (rDual Z.1) U Z.1).inv ≫ dualHalfBraidingHom Z.2 U ▷ Z.1 ≫
        (α_ U (rDual Z.1) Z.1).hom) ≫ U ◁ rDualEv Z.1
      = (α_ (rDual Z.1) Z.1 U).hom ≫ rDual Z.1 ◁ (Z.2.β U).hom ≫
        (α_ (rDual Z.1) U Z.1).inv ≫
        (dualHalfBraidingHom Z.2 U ▷ Z.1 ≫ (α_ U (rDual Z.1) Z.1).hom ≫ U ◁ rDualEv Z.1) := by
        simp only [Category.assoc]
    _ = (α_ (rDual Z.1) Z.1 U).hom ≫ rDual Z.1 ◁ (Z.2.β U).hom ≫
        (α_ (rDual Z.1) U Z.1).inv ≫
        ((α_ (rDual Z.1) U Z.1).hom ≫ rDual Z.1 ◁ (Z.2.β U).inv ≫
          (α_ (rDual Z.1) Z.1 U).inv ≫ rDualEv Z.1 ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv) := by
        rw [dualHalfBraidingHom_ev]
    _ = rDualEv Z.1 ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv := by
        simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]

private noncomputable abbrev centerExactPairing (Z : Center C) :
    ExactPairing Z (centerRDualObj Z) where
  coevaluation' := ⟨rDualCoev Z.1, centerCoev_comm Z⟩
  evaluation' := ⟨rDualEv Z.1, centerEv_comm Z⟩
  coevaluation_evaluation' := by
    let : ExactPairing Z.1 (rDual Z.1) := rDualPairing Z.1
    apply Center.ext
    simp only [Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
      Center.associator_inv_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f]
    exact ExactPairing.coevaluation_evaluation Z.1 (rDual Z.1)
  evaluation_coevaluation' := by
    let : ExactPairing Z.1 (rDual Z.1) := rDualPairing Z.1
    apply Center.ext
    simp only [Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
      Center.associator_hom_f, Center.leftUnitor_hom_f, Center.rightUnitor_inv_f]
    exact ExactPairing.evaluation_coevaluation Z.1 (rDual Z.1)

private noncomputable abbrev centerRightRigid : RightRigidCategory (Center C) where
  rightDual Z := mkHRD (centerExactPairing Z)

private noncomputable abbrev centerRigid : RigidCategory (Center C) :=
  @BraidedCategory.rigidCategoryOfRightRigidCategory (Center C) _ _ _ centerRightRigid

/-! ### Section 4: Double-dual half-braiding and pivotal compatibility (EGNO Ex. 7.13.6) -/

private noncomputable abbrev lDualToRDualIso (U : C) : rDual (lDual U) ≅ U :=
  rightDualIso (rDualPairing (lDual U)) (lDualPairing U)

private noncomputable abbrev doubleLDualToDoubleRDualIso (U : C) :
    rDual (rDual (lDual (lDual U))) ≅ U :=
  rDualMapIso (lDualToRDualIso (lDual U)).symm ≪≫ lDualToRDualIso U

private lemma dualHalfBraiding_eq_conj {X : C} (b : HalfBraiding X) (U : C) :
    ((dualHalfBraiding b).β U).hom =
      (rDual X ◁ (lDualToRDualIso U).inv) ≫ (rDualTensorIso (lDual U) X).inv ≫
        rDualMap (b.β (lDual U)).hom ≫
        (rDualTensorIso X (lDual U)).hom ≫ ((lDualToRDualIso U).hom ▷ rDual X) := by
  let W := lDual U
  let e : rDual W ≅ U := lDualToRDualIso U
  let p₁ := rDualPairing (X ⊗ W)
  let p₂ := @ExactPairing.tensor C _ _ X W (rDual X) (rDual W) (rDualPairing X) (rDualPairing W)
  let p₃ := tensorPairingLeft X U
  let q₁ := rDualPairing (W ⊗ X)
  let q₂ := @ExactPairing.tensor C _ _ W X (rDual W) (rDual X) (rDualPairing W) (rDualPairing X)
  let q₃ := tensorPairingRight X U
  have hq32 : (rightDualIso q₃ q₂).hom = rDual X ◁ e.inv :=
    rightDualIso_tensor_left (lDualPairing U) (rDualPairing W) (rDualPairing X)
  have hp23 : (rightDualIso p₂ p₃).hom = e.hom ▷ rDual X :=
    rightDualIso_tensor_right (rDualPairing X) (rDualPairing W) (lDualPairing U)
  have hq31 : (rightDualIso q₃ q₁).hom = (rDual X ◁ e.inv) ≫ (rDualTensorIso W X).inv := by
    rw [← hq32, ← rightDualIso_trans q₃ q₂ q₁]
    rfl
  have hp13 : (rightDualIso p₁ p₃).hom = (rDualTensorIso X W).hom ≫ (e.hom ▷ rDual X) := by
    rw [← hp23, ← rightDualIso_trans p₁ p₂ p₃]
    rfl
  have hconj := rightDualIso_comp_rightAdjointMate p₁ p₃ q₁ q₃ (b.β W).hom
  rw [hq31, hp13] at hconj
  simp only [Category.assoc] at hconj
  exact hconj.symm

private lemma doubleDualHalfBraiding_eq_conj {X : C} (b : HalfBraiding X) (U : C) :
    ((dualHalfBraiding (dualHalfBraiding b)).β U).hom =
      (rDual (rDual X) ◁ (doubleLDualToDoubleRDualIso U).inv) ≫
        (doubleRightDualTensorIso X (lDual (lDual U))).hom ≫
        rDualMap (rDualMap (b.β (lDual (lDual U))).hom) ≫
        (doubleRightDualTensorIso (lDual (lDual U)) X).inv ≫
        ((doubleLDualToDoubleRDualIso U).hom ▷ rDual (rDual X)) := by
  let W := lDual U
  let V := lDual W
  let e₂ : rDual W ≅ U := lDualToRDualIso U
  let e₁ : rDual V ≅ W := lDualToRDualIso W
  have h2 := dualHalfBraiding_eq_conj (dualHalfBraiding b) U
  have h1 := dualHalfBraiding_eq_conj b W
  have hr1 : rDualMap (((dualHalfBraiding b).β W).hom) =
      rDualMap (e₁.hom ▷ rDual X) ≫ rDualMap (rDualTensorIso X V).hom ≫
        rDualMap (rDualMap (b.β V).hom) ≫ rDualMap (rDualTensorIso V X).inv ≫
        rDualMap (rDual X ◁ e₁.inv) := by
    rw [h1]
    simp only [rDualMap_comp, Category.assoc]
    rfl
  rw [h2, hr1]
  have hleft : (rDualTensorIso W (rDual X)).inv ≫ rDualMap (e₁.hom ▷ rDual X) =
      (rDual (rDual X) ◁ rDualMap e₁.hom) ≫ (rDualTensorIso (rDual V) (rDual X)).inv :=
    rDualMap_whiskerRight e₁.hom (rDual X)
  have hright : rDualMap (rDual X ◁ e₁.inv) ≫ (rDualTensorIso (rDual X) W).hom =
      (rDualTensorIso (rDual X) (rDual V)).hom ≫ (rDualMap e₁.inv ▷ rDual (rDual X)) :=
    rDualMap_whiskerLeft (rDual X) e₁.inv
  calc
    (rDual (rDual X) ◁ e₂.inv) ≫ (rDualTensorIso W (rDual X)).inv ≫
        (rDualMap (e₁.hom ▷ rDual X) ≫ rDualMap (rDualTensorIso X V).hom ≫
          rDualMap (rDualMap (b.β V).hom) ≫ rDualMap (rDualTensorIso V X).inv ≫
          rDualMap (rDual X ◁ e₁.inv)) ≫
        (rDualTensorIso (rDual X) W).hom ≫ (e₂.hom ▷ rDual (rDual X))
      = (rDual (rDual X) ◁ e₂.inv) ≫
        ((rDualTensorIso W (rDual X)).inv ≫ rDualMap (e₁.hom ▷ rDual X)) ≫
        rDualMap (rDualTensorIso X V).hom ≫
        rDualMap (rDualMap (b.β V).hom) ≫
        rDualMap (rDualTensorIso V X).inv ≫
        (rDualMap (rDual X ◁ e₁.inv) ≫ (rDualTensorIso (rDual X) W).hom) ≫
        (e₂.hom ▷ rDual (rDual X)) := by
        simp only [Category.assoc]
    _ = (rDual (rDual X) ◁ e₂.inv ≫ rDual (rDual X) ◁ rDualMap e₁.hom) ≫
        ((rDualTensorIso (rDual V) (rDual X)).inv ≫ rDualMap (rDualTensorIso X V).hom) ≫
        rDualMap (rDualMap (b.β V).hom) ≫
        (rDualMap (rDualTensorIso V X).inv ≫ (rDualTensorIso (rDual X) (rDual V)).hom) ≫
        (rDualMap e₁.inv ▷ rDual (rDual X) ≫ e₂.hom ▷ rDual (rDual X)) := by
        rw [hleft, hright]; simp only [Category.assoc]
    _ = (rDual (rDual X) ◁ (doubleLDualToDoubleRDualIso U).inv) ≫
        (doubleRightDualTensorIso X V).hom ≫
        rDualMap (rDualMap (b.β V).hom) ≫
        (doubleRightDualTensorIso V X).inv ≫
        ((doubleLDualToDoubleRDualIso U).hom ▷ rDual (rDual X)) := by
        rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight]
        rfl

private lemma pivotalIso_comm [PivotalCategory C] {X : C} (b : HalfBraiding X) (U : C) :
    (PivotalCategory.pivotalIso X).hom ▷ U ≫
      ((dualHalfBraiding (dualHalfBraiding b)).β U).hom =
      (b.β U).hom ≫ U ◁ (PivotalCategory.pivotalIso X).hom := by
  let V := lDual (lDual U)
  let eU : rDual (rDual V) ≅ U := doubleLDualToDoubleRDualIso U
  let eU' : (doubleRightDual C).obj V ≅ U := eU
  let kU : V ≅ U := PivotalCategory.pivotalIso V ≪≫ eU'
  let jX : X ⟶ rDual (rDual X) := (PivotalCategory.pivotalIso X).hom
  let jV : V ⟶ rDual (rDual V) := (PivotalCategory.pivotalIso V).hom
  let jXV : X ⊗ V ⟶ rDual (rDual (X ⊗ V)) := (PivotalCategory.pivotalIso (X ⊗ V)).hom
  let jVX : V ⊗ X ⟶ rDual (rDual (V ⊗ X)) := (PivotalCategory.pivotalIso (V ⊗ X)).hom
  let t1 : rDual (rDual X) ⊗ rDual (rDual V) ⟶ rDual (rDual (X ⊗ V)) :=
    (doubleRightDualTensorIso X V).hom
  let t2 : rDual (rDual (V ⊗ X)) ⟶ rDual (rDual V) ⊗ rDual (rDual X) :=
    (doubleRightDualTensorIso V X).inv
  have hten1 : (jX ⊗ₘ jV) ≫ t1 = jXV :=
    (PivotalCategory.pivotalIso_tensor X V).symm
  have hten2 : jVX ≫ t2 = (jV ⊗ₘ jX) := by
    let t2h : rDual (rDual V) ⊗ rDual (rDual X) ⟶ rDual (rDual (V ⊗ X)) :=
      (doubleRightDualTensorIso V X).hom
    have h : jVX = (jV ⊗ₘ jX) ≫ t2h := PivotalCategory.pivotalIso_tensor V X
    have hinv : t2h ≫ t2 = 𝟙 (rDual (rDual V) ⊗ rDual (rDual X)) :=
      (doubleRightDualTensorIso V X).hom_inv_id
    rw [h, Category.assoc, hinv, Category.comp_id]
  have hnat : jXV ≫ rDualMap (rDualMap (b.β V).hom) = (b.β V).hom ≫ jVX :=
    (PivotalCategory.pivotalIso_natural (b.β V).hom).symm
  have hdd : ((dualHalfBraiding (dualHalfBraiding b)).β U).hom =
      (rDual (rDual X) ◁ eU.inv) ≫ t1 ≫ rDualMap (rDualMap (b.β V).hom) ≫
        t2 ≫ (eU.hom ▷ rDual (rDual X)) :=
    doubleDualHalfBraiding_eq_conj b U
  change jX ▷ U ≫ ((dualHalfBraiding (dualHalfBraiding b)).β U).hom =
    (b.β U).hom ≫ U ◁ jX
  rw [← Iso.cancel_iso_hom_left (whiskerLeftIso X kU)]
  change X ◁ kU.hom ≫ jX ▷ U ≫ ((dualHalfBraiding (dualHalfBraiding b)).β U).hom =
    X ◁ kU.hom ≫ (b.β U).hom ≫ U ◁ jX
  calc
    X ◁ kU.hom ≫ jX ▷ U ≫ ((dualHalfBraiding (dualHalfBraiding b)).β U).hom
      = (X ◁ jV ≫ (X ◁ eU.hom ≫ jX ▷ U)) ≫
        (rDual (rDual X) ◁ eU.inv) ≫ t1 ≫ rDualMap (rDualMap (b.β V).hom) ≫
        t2 ≫ (eU.hom ▷ rDual (rDual X)) := by
        rw [hdd]
        change X ◁ (jV ≫ eU.hom) ≫ _ = _
        rw [MonoidalCategory.whiskerLeft_comp]; simp only [Category.assoc]
    _ = ((X ◁ jV ≫ jX ▷ rDual (rDual V)) ≫
          (rDual (rDual X) ◁ eU.hom ≫ rDual (rDual X) ◁ eU.inv)) ≫
        t1 ≫ rDualMap (rDualMap (b.β V).hom) ≫ t2 ≫ (eU.hom ▷ rDual (rDual X)) := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = ((jX ⊗ₘ jV) ≫ t1) ≫ rDualMap (rDualMap (b.β V).hom) ≫
        t2 ≫ (eU.hom ▷ rDual (rDual X)) := by
        rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
          MonoidalCategory.whiskerLeft_id, Category.comp_id, ← MonoidalCategory.tensorHom_def']
        simp only [Category.assoc]
    _ = (jXV ≫ rDualMap (rDualMap (b.β V).hom)) ≫ t2 ≫ (eU.hom ▷ rDual (rDual X)) := by
        rw [hten1]; simp only [Category.assoc]
    _ = (b.β V).hom ≫ (jVX ≫ t2) ≫ (eU.hom ▷ rDual (rDual X)) := by
        rw [hnat]; simp only [Category.assoc]
    _ = (b.β V).hom ≫ (jV ▷ X ≫ (rDual (rDual V) ◁ jX ≫ eU.hom ▷ rDual (rDual X))) := by
        rw [hten2, MonoidalCategory.tensorHom_def]; simp only [Category.assoc]
    _ = ((b.β V).hom ≫ kU.hom ▷ X) ≫ U ◁ jX := by
        rw [whisker_exchange, ← comp_whiskerRight_assoc]
        simp only [Category.assoc]
        rfl
    _ = X ◁ kU.hom ≫ (b.β U).hom ≫ U ◁ jX := by
        rw [← b.naturality kU.hom, Category.assoc]

/-! ### Section 5: Verification of `.f` projections for `centerRigid`, `centerPivotal`, `centerSpherical` -/

section CenterPivotal

private lemma tensor_evaluation_explicit {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D]
    {X₁ X₂ Y₁ Y₂ : D} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ε_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ (α_ Y₁ X₁ X₂).inv ≫
        Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ≫ Y₂ ◁ (λ_ X₂).hom ≫ ε_ X₂ Y₂ := by
  rw [ExactPairing.tensor_evaluation]
  monoidal

private lemma center_rDualMap_f {Z₁ Z₂ : Center C} (f : Z₁ ⟶ Z₂) :
    (@rDualMap (Center C) _ _ centerRightRigid Z₁ Z₂ f).f = rDualMap f.f := by
  let : RightRigidCategory (Center C) := centerRightRigid
  change ((ρ_ (centerRDualObj Z₂)).inv ≫ centerRDualObj Z₂ ◁ rDualCoev Z₁ ≫
    centerRDualObj Z₂ ◁ f ▷ centerRDualObj Z₁ ≫
    (α_ (centerRDualObj Z₂) Z₂ (centerRDualObj Z₁)).inv ≫
    rDualEv Z₂ ▷ centerRDualObj Z₁ ≫ (λ_ (centerRDualObj Z₁)).hom).f = _
  simp only [Center.comp_f, Center.whiskerLeft_f, Center.rightUnitor_inv_f, Center.associator_inv_f]
  rfl

private lemma center_rDualTensorIso_hom_f (Z₁ Z₂ : Center C) :
    (@rDualTensorIso (Center C) _ _ centerRightRigid Z₁ Z₂).hom.f =
      (rDualTensorIso Z₁.1 Z₂.1).hom := by
  let : RightRigidCategory (Center C) := centerRightRigid
  apply eq_rightDualIso_hom_of_ev (rDualPairing (Z₁.1 ⊗ Z₂.1))
    (@ExactPairing.tensor C _ _ Z₁.1 Z₂.1 (rDual Z₁.1) (rDual Z₂.1)
      (rDualPairing Z₁.1) (rDualPairing Z₂.1))
  have h := congr_arg Center.Hom.f
    (rightDualIso_hom_ev
      (@rDualPairing (Center C) _ _ centerRightRigid (Z₁ ⊗ Z₂))
      (@ExactPairing.tensor (Center C) _ _ Z₁ Z₂ (rDual Z₁) (rDual Z₂)
        (@rDualPairing (Center C) _ _ centerRightRigid Z₁)
        (@rDualPairing (Center C) _ _ centerRightRigid Z₂)))
  have hev : (@ExactPairing.evaluation (Center C) _ _ (Z₁ ⊗ Z₂) (rDual Z₂ ⊗ rDual Z₁)
      (@ExactPairing.tensor (Center C) _ _ Z₁ Z₂ (rDual Z₁) (rDual Z₂)
        (@rDualPairing (Center C) _ _ centerRightRigid Z₁)
        (@rDualPairing (Center C) _ _ centerRightRigid Z₂))).f =
      @ExactPairing.evaluation C _ _ (Z₁.1 ⊗ Z₂.1) (rDual Z₂.1 ⊗ rDual Z₁.1)
        (@ExactPairing.tensor C _ _ Z₁.1 Z₂.1 (rDual Z₁.1) (rDual Z₂.1)
          (rDualPairing Z₁.1) (rDualPairing Z₂.1)) := by
    let : ExactPairing Z₁.1 (rDual Z₁.1) := rDualPairing Z₁.1
    let : ExactPairing Z₂.1 (rDual Z₂.1) := rDualPairing Z₂.1
    rw [@tensor_evaluation_explicit (Center C) _ _ Z₁ Z₂ (rDual Z₁) (rDual Z₂)
      (centerExactPairing Z₁) (centerExactPairing Z₂),
      @tensor_evaluation_explicit C _ _ Z₁.1 Z₂.1 (rDual Z₁.1) (rDual Z₂.1)
      (rDualPairing Z₁.1) (rDualPairing Z₂.1)]
    simp only [Center.comp_f, Center.whiskerLeft_f, Center.whiskerRight_f,
      Center.associator_hom_f, Center.associator_inv_f, Center.leftUnitor_hom_f]
    rfl
  rw [Center.comp_f, Center.whiskerRight_f, hev] at h
  exact h

private lemma center_rDualTensorIso_inv_f (Z₁ Z₂ : Center C) :
    (@rDualTensorIso (Center C) _ _ centerRightRigid Z₁ Z₂).inv.f =
      (rDualTensorIso Z₁.1 Z₂.1).inv := by
  let : RightRigidCategory (Center C) := centerRightRigid
  apply Iso.inv_ext'
  rw [← center_rDualTensorIso_hom_f Z₁ Z₂, ← Center.comp_f, Iso.hom_inv_id, Center.id_f]

private lemma center_rDualUnitIso_hom_f :
    (@rDualUnitIso (Center C) _ _ centerRightRigid).hom.f = (rDualUnitIso C).hom := by
  let : RightRigidCategory (Center C) := centerRightRigid
  apply eq_rightDualIso_hom_of_ev (rDualPairing (𝟙_ C)) exactPairingUnit
  have h := congr_arg Center.Hom.f
    (rightDualIso_hom_ev
      (@rDualPairing (Center C) _ _ centerRightRigid (𝟙_ (Center C)))
      (@exactPairingUnit (Center C) _ _))
  rw [Center.comp_f, Center.whiskerRight_f] at h
  exact h

private lemma center_rDualUnitIso_inv_f :
    (@rDualUnitIso (Center C) _ _ centerRightRigid).inv.f = (rDualUnitIso C).inv := by
  let : RightRigidCategory (Center C) := centerRightRigid
  apply Iso.inv_ext'
  rw [← center_rDualUnitIso_hom_f, ← Center.comp_f, Iso.hom_inv_id, Center.id_f]

private lemma center_doubleRightDualTensorIso_hom_f (Z₁ Z₂ : Center C) :
    (@doubleRightDualTensorIso (Center C) _ _ centerRightRigid Z₁ Z₂).hom.f =
      (doubleRightDualTensorIso Z₁.1 Z₂.1).hom := by
  let : RightRigidCategory (Center C) := centerRightRigid
  change ((@rDualTensorIso (Center C) _ _ centerRightRigid (rDual Z₂) (rDual Z₁)).inv ≫
    @rDualMap (Center C) _ _ centerRightRigid _ _
      (@rDualTensorIso (Center C) _ _ centerRightRigid Z₁ Z₂).hom).f = _
  rw [Center.comp_f, center_rDualTensorIso_inv_f, center_rDualMap_f, center_rDualTensorIso_hom_f]
  rfl

private lemma center_doubleRightDualUnitIso_hom_f :
    (@doubleRightDualUnitIso (Center C) _ _ centerRightRigid).hom.f =
      (doubleRightDualUnitIso C).hom := by
  let : RightRigidCategory (Center C) := centerRightRigid
  change ((@rDualUnitIso (Center C) _ _ centerRightRigid).inv ≫
    @rDualMap (Center C) _ _ centerRightRigid _ _
      (@rDualUnitIso (Center C) _ _ centerRightRigid).hom).f = _
  rw [Center.comp_f, center_rDualUnitIso_inv_f, center_rDualMap_f, center_rDualUnitIso_hom_f]
  rfl

private lemma pivotalIso_inv_comm [PivotalCategory C] {X : C} (b : HalfBraiding X) (U : C) :
    (PivotalCategory.pivotalIso X).inv ▷ U ≫ (b.β U).hom =
      ((dualHalfBraiding (dualHalfBraiding b)).β U).hom ≫ U ◁ (PivotalCategory.pivotalIso X).inv := by
  let jX : X ≅ rDual (rDual X) := PivotalCategory.pivotalIso X
  have h : jX.hom ▷ U ≫ ((dualHalfBraiding (dualHalfBraiding b)).β U).hom =
      (b.β U).hom ≫ U ◁ jX.hom := pivotalIso_comm b U
  change jX.inv ▷ U ≫ (b.β U).hom =
    ((dualHalfBraiding (dualHalfBraiding b)).β U).hom ≫ U ◁ jX.inv
  rw [← Iso.cancel_iso_hom_left (whiskerRightIso jX U)]
  change jX.hom ▷ U ≫ jX.inv ▷ U ≫ (b.β U).hom =
    jX.hom ▷ U ≫ ((dualHalfBraiding (dualHalfBraiding b)).β U).hom ≫ U ◁ jX.inv
  rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    ← Category.assoc, h, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

private noncomputable abbrev centerPivotal [PivotalCategory C] :
    @PivotalCategory (Center C) _ _ centerRigid := by
  letI : RigidCategory (Center C) := centerRigid
  exact
    { pivotalIso := fun Z =>
        { hom := ⟨(PivotalCategory.pivotalIso Z.1).hom, pivotalIso_comm Z.2⟩
          inv := ⟨(PivotalCategory.pivotalIso Z.1).inv, pivotalIso_inv_comm Z.2⟩
          hom_inv_id := Center.ext _ _ (PivotalCategory.pivotalIso Z.1).hom_inv_id
          inv_hom_id := Center.ext _ _ (PivotalCategory.pivotalIso Z.1).inv_hom_id }
      pivotalIso_natural := fun {Z₁ Z₂} f => by
        apply Center.ext
        change f.f ≫ (PivotalCategory.pivotalIso Z₂.1).hom =
          (PivotalCategory.pivotalIso Z₁.1).hom ≫
            (@rDualMap (Center C) _ _ centerRightRigid _ _
              (@rDualMap (Center C) _ _ centerRightRigid _ _ f)).f
        rw [center_rDualMap_f, center_rDualMap_f]
        exact PivotalCategory.pivotalIso_natural f.f
      pivotalIso_tensor := fun Z₁ Z₂ => by
        apply Center.ext
        change (PivotalCategory.pivotalIso (Z₁.1 ⊗ Z₂.1)).hom =
          ((PivotalCategory.pivotalIso Z₁.1).hom ⊗ₘ (PivotalCategory.pivotalIso Z₂.1).hom) ≫
            (@doubleRightDualTensorIso (Center C) _ _ centerRightRigid Z₁ Z₂).hom.f
        rw [center_doubleRightDualTensorIso_hom_f]
        exact PivotalCategory.pivotalIso_tensor Z₁.1 Z₂.1
      pivotalIso_unit := by
        apply Center.ext
        change (PivotalCategory.pivotalIso (𝟙_ C)).hom =
          (@doubleRightDualUnitIso (Center C) _ _ centerRightRigid).hom.f
        rw [center_doubleRightDualUnitIso_hom_f]
        exact PivotalCategory.pivotalIso_unit }

private lemma centerSpherical [PivotalCategory C] [SphericalCategory C] :
    @SphericalCategory (Center C) _ _ centerRigid centerPivotal := by
  let : RigidCategory (Center C) := centerRigid
  let : PivotalCategory (Center C) := centerPivotal
  refine ⟨fun Z => Center.ext _ _ ?_⟩
  have hL : (quantumDimLeft Z).f = quantumDimLeft Z.1 := by
    change (rDualCoev Z ≫ (𝟙 Z ≫ (PivotalCategory.pivotalIso Z).hom) ▷ rDual Z ≫
      rDualEv (rDual Z)).f = _
    simp only [Center.comp_f]
    rfl
  have hR : (quantumDimRight Z).f = quantumDimRight Z.1 := by
    change (rDualCoev (rDual Z) ≫ rDual Z ◁ ((PivotalCategory.pivotalIso Z).inv ≫ 𝟙 Z) ≫
      rDualEv Z).f = _
    simp only [Center.comp_f, Center.whiskerLeft_f]
    rfl
  rw [hL, hR]
  exact SphericalCategory.dimLeft_eq_dimRight Z.1

private lemma centerForget_isPivotal [PivotalCategory C] :
    @IsPivotalFunctor (Center C) _ _ centerRigid centerPivotal C _ _ _ _
      (Center.forget C) _ := by
  let : RigidCategory (Center C) := centerRigid
  let : PivotalCategory (Center C) := centerPivotal
  refine ⟨fun Z => ?_⟩
  have hmap : ∀ W : Center C, (mapRightDualIso (Center.forget C) W).hom = 𝟙 (rDual W.1) := by
    intro W
    symm
    apply eq_rightDualIso_hom_of_ev
      (mapExactPairing (Center.forget C) (rDualPairing W)) (rDualPairing W.1)
    change 𝟙 (rDual W.1) ▷ W.1 ≫ rDualEv W.1 =
      μ (Center.forget C) (rDual W) W ≫ (Center.forget C).map (rDualEv W) ≫ η (Center.forget C)
    rw [id_whiskerRight, Category.id_comp, Center.forget_μ, Center.forget_η]
    change rDualEv W.1 = 𝟙 _ ≫ rDualEv W.1 ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  have hmap_inv : (mapRightDualIso (Center.forget C) Z).inv = 𝟙 (rDual Z.1) := by
    symm
    apply Iso.inv_ext'
    rw [hmap Z, Category.id_comp]
  change (PivotalCategory.pivotalIso Z.1).hom ≫
    ((mapRightDualIso (Center.forget C) (rDual Z)).hom ≫
      rDualMap (mapRightDualIso (Center.forget C) Z).inv) =
    (PivotalCategory.pivotalIso Z.1).hom
  rw [hmap (rDual Z), hmap_inv]
  let jZ : Z.1 ⟶ rDual (rDual Z.1) := (PivotalCategory.pivotalIso Z.1).hom
  change jZ ≫ 𝟙 (rDual (rDual Z.1)) ≫ rDualMap (𝟙 (rDual Z.1)) = jZ
  rw [rDualMap_id, Category.comp_id, Category.comp_id]

end CenterPivotal

end CenterStructure

/-! ### Section 6: Scalar unit endomorphisms in `Center C` and assembly of `OMA.solution` -/

private lemma center_endUnit_bijective {k : Type u} [Field k] {C : Type v} [Category.{w} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [TensorCategory k C] :
    Function.Bijective (fun c : k => c • 𝟙 (𝟙_ (Center C))) := by
  constructor
  · intro c₁ c₂ h
    have hf : c₁ • 𝟙 (𝟙_ C) = c₂ • 𝟙 (𝟙_ C) := congr_arg Center.Hom.f h
    exact (TensorCategory.endUnit_bijective (k := k) (C := C)).1 hf
  · intro g
    obtain ⟨c, hc⟩ := (TensorCategory.endUnit_bijective (k := k) (C := C)).2 g.f
    refine ⟨c, Center.ext _ _ ?_⟩
    exact hc

private lemma center_quantumDim_eq {k : Type u} [Field k] {C : Type v} [Category.{w} C]
    [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [TensorCategory k C] [PivotalCategory C]
    (r : RigidCategory (Center C)) (p : @PivotalCategory (Center C) _ _ r)
    (hp : @IsPivotalFunctor (Center C) _ _ r p C _ _ _ _ (Center.forget C) _)
    (Z : Center C) :
    @quantumDim k _ (Center C) _ _ _ _ r p (center_endUnit_bijective (k := k) (C := C)) Z =
      quantumDim k TensorCategory.endUnit_bijective Z.1 := by
  let : RigidCategory (Center C) := r
  let : PivotalCategory (Center C) := p
  let : IsPivotalFunctor (Center.forget C) := hp
  have hdim : (quantumDimLeft Z).f = quantumDimLeft Z.1 := by
    have h := map_quantumDimLeft (Center.forget C) Z
    rw [Center.forget_ε, Center.forget_η] at h
    change 𝟙 _ ≫ (quantumDimLeft Z).f ≫ 𝟙 _ = quantumDimLeft Z.1 at h
    rw [Category.id_comp, Category.comp_id] at h
    exact h
  apply (TensorCategory.endUnit_bijective (k := k) (C := C)).1
  have hZ := (Equiv.ofBijective _ (center_endUnit_bijective (k := k) (C := C))).apply_symm_apply
    (quantumDimLeft Z)
  have hX := (Equiv.ofBijective _ (TensorCategory.endUnit_bijective (k := k) (C := C))).apply_symm_apply
    (quantumDimLeft Z.1)
  have hZf : (quantumDim k (center_endUnit_bijective (k := k) (C := C)) Z) • 𝟙 (𝟙_ C) =
      (quantumDimLeft Z).f :=
    congr_arg Center.Hom.f hZ
  exact hZf.trans (hdim.trans hX.symm)

end OMA_mo_354889_Proof

theorem OMA.solution : type_of% @OMA.S_mo_354889.main := by
  intro k _ C _ _ _ _ _ _ _ _ _ _
  refine ⟨OMA_mo_354889_Proof.center_endUnit_bijective, ?_, ?_⟩
  · exact ⟨OMA_mo_354889_Proof.centerRigid, OMA_mo_354889_Proof.centerPivotal,
      OMA_mo_354889_Proof.centerSpherical, OMA_mo_354889_Proof.centerForget_isPivotal⟩
  · intro r p _ hp Z
    exact OMA_mo_354889_Proof.center_quantumDim_eq r p hp Z
