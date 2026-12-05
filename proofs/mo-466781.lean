import OMAStatements.S_mo_466781

open CategoryTheory MonoidalCategory

namespace OMA.S_mo_466781.Proof

open OMA.S_mo_466781

universe v u

theorem dim_eq_of_iso {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    (P : PivotalStructure C) {X Y : C} (f : X ≅ Y) : dim P Y = dim P X := by
  have hmate : rightAdjointMate f.hom ≫ rightAdjointMate f.inv = 𝟙 (d Y) := by
    rw [← comp_rightAdjointMate, f.inv_hom_id, rightAdjointMate_id]
  have hmate2 : ddMap f.hom ≫ ddMap f.inv = 𝟙 (dd X) := by
    unfold ddMap
    rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, f.hom_inv_id, rightAdjointMate_id,
      rightAdjointMate_id]
  have nat := P.naturality X Y f.hom
  have hev : (ddMap f.inv ▷ d X) ≫ ε_ (d X) (dd X) =
      (dd Y ◁ rightAdjointMate f.inv) ≫ ε_ (d Y) (dd Y) :=
    rightAdjointMate_comp_evaluation (rightAdjointMate f.inv)
  unfold dim leftTrace
  simp only [Category.id_comp]
  calc η_ Y (d Y) ≫ (P.j Y).hom ▷ d Y ≫ ε_ (d Y) (dd Y)
      = η_ Y (d Y) ≫ Y ◁ (rightAdjointMate f.hom ≫ rightAdjointMate f.inv) ≫
          (P.j Y).hom ▷ d Y ≫ ε_ (d Y) (dd Y) := by
        rw [hmate, whiskerLeft_id, Category.id_comp]
    _ = (η_ Y (d Y) ≫ Y ◁ rightAdjointMate f.hom) ≫ Y ◁ rightAdjointMate f.inv ≫
          (P.j Y).hom ▷ d Y ≫ ε_ (d Y) (dd Y) := by
        simp only [whiskerLeft_comp, Category.assoc]
    _ = (η_ X (d X) ≫ f.hom ▷ d X) ≫ Y ◁ rightAdjointMate f.inv ≫
          (P.j Y).hom ▷ d Y ≫ ε_ (d Y) (dd Y) := by
        rw [coevaluation_comp_rightAdjointMate]
    _ = η_ X (d X) ≫ (f.hom ≫ (P.j Y).hom) ▷ d X ≫ dd Y ◁ rightAdjointMate f.inv ≫
          ε_ (d Y) (dd Y) := by
        simp only [Category.assoc, comp_whiskerRight]
        rw [whisker_exchange_assoc]
    _ = η_ X (d X) ≫ ((P.j X).hom ≫ ddMap f.hom) ▷ d X ≫ dd Y ◁ rightAdjointMate f.inv ≫
          ε_ (d Y) (dd Y) := by
        rw [nat]
    _ = η_ X (d X) ≫ ((P.j X).hom ≫ ddMap f.hom) ▷ d X ≫ ddMap f.inv ▷ d X ≫
          ε_ (d X) (dd X) := by
        rw [hev]
    _ = η_ X (d X) ≫ (P.j X).hom ▷ d X ≫ ε_ (d X) (dd X) := by
        rw [← comp_whiskerRight_assoc, Category.assoc, hmate2, Category.comp_id]

end OMA.S_mo_466781.Proof

theorem OMA.solution : type_of% @OMA.S_mo_466781.main := by
  intro C _ _ _ P X Y hXY
  obtain ⟨f⟩ := hXY
  exact (OMA.S_mo_466781.Proof.dim_eq_of_iso P f).symm
