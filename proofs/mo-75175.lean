import OMAStatements.S_mo_75175

namespace OMA.Sol_mo_75175

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism into a left dual is determined by its composite with evaluation. -/
theorem eq_of_eval {A Z : C} [HasLeftDual Z] (g h : A ⟶ (ᘁZ : C))
    (e : Z ◁ g ≫ ε_ (ᘁZ : C) Z = Z ◁ h ≫ ε_ (ᘁZ : C) Z) : g = h := by
  have := congrArg (tensorLeftHomEquiv A (ᘁZ : C) Z (𝟙_ C)) e
  rw [tensorLeftHomEquiv_whiskerLeft_comp_evaluation,
    tensorLeftHomEquiv_whiskerLeft_comp_evaluation] at this
  exact (cancel_mono _).mp this

end OMA.Sol_mo_75175

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_75175.main := by
  intro C _ _ _ J hJ U V W
  apply OMA.Sol_mo_75175.eq_of_eval (Z := (W ⊗ V) ⊗ U)
  have hL : ((W ⊗ V) ⊗ U) ◁ ((α_ (ᘁU : C) (ᘁV : C) (ᘁW : C)).hom ≫ (ᘁU : C) ◁ J V W ≫
      J U (W ⊗ V)) ≫ ε_ _ ((W ⊗ V) ⊗ U) =
      𝟙 _ ⊗≫ (W ⊗ V) ◁ (ε_ (ᘁU : C) U ▷ ((ᘁV : C) ⊗ (ᘁW : C))) ⊗≫
        W ◁ (ε_ (ᘁV : C) V ▷ (ᘁW : C)) ⊗≫ ε_ (ᘁW : C) W := by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, hJ U (W ⊗ V)]
    calc _ = 𝟙 _ ⊗≫ (W ⊗ V) ◁ ((U ⊗ (ᘁU : C)) ◁ J V W ≫ ε_ (ᘁU : C) U ▷ (ᘁ(W ⊗ V) : C)) ⊗≫
          ε_ (ᘁ(W ⊗ V) : C) (W ⊗ V) := by monoidal
      _ = 𝟙 _ ⊗≫ (W ⊗ V) ◁ (ε_ (ᘁU : C) U ▷ ((ᘁV : C) ⊗ (ᘁW : C))) ⊗≫
          ((W ⊗ V) ◁ J V W ≫ ε_ (ᘁ(W ⊗ V) : C) (W ⊗ V)) := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [hJ V W]; monoidal
  have hR : ((W ⊗ V) ⊗ U) ◁ (J U V ▷ (ᘁW : C) ≫ J (V ⊗ U) W ≫
      leftAdjointMate (α_ W V U).hom) ≫ ε_ _ ((W ⊗ V) ⊗ U) =
      𝟙 _ ⊗≫ (W ⊗ V) ◁ (ε_ (ᘁU : C) U ▷ ((ᘁV : C) ⊗ (ᘁW : C))) ⊗≫
        W ◁ (ε_ (ᘁV : C) V ▷ (ᘁW : C)) ⊗≫ ε_ (ᘁW : C) W := by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, leftAdjointMate_comp_evaluation]
    calc _ = 𝟙 _ ⊗≫ (W ⊗ (V ⊗ U)) ◁ (J U V ▷ (ᘁW : C)) ⊗≫
          ((W ⊗ (V ⊗ U)) ◁ J (V ⊗ U) W ≫ ε_ (ᘁ(W ⊗ (V ⊗ U)) : C) (W ⊗ (V ⊗ U))) := by
          rw [whisker_exchange_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ W ◁ (((V ⊗ U) ◁ J U V ≫ ε_ (ᘁ(V ⊗ U) : C) (V ⊗ U)) ▷ (ᘁW : C)) ⊗≫
          ε_ (ᘁW : C) W := by rw [hJ (V ⊗ U) W]; monoidal
      _ = _ := by rw [hJ U V]; monoidal
  rw [hL, hR]
