import OMAStatements.S_mo_352463
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352463.main := by
  intro Z _ X Y _ _ _
  have e1 : Y.map (QuotientGroup.mk' X) = (X ⊔ Y).map (QuotientGroup.mk' X) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
  have e2 : X.map (QuotientGroup.mk' Y) = (Y ⊔ X).map (QuotientGroup.mk' Y) := by
    rw [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq]
  have hXY : X ⊔ Y = Y ⊔ X := sup_comm _ _
  exact ⟨((QuotientGroup.quotientMulEquivOfEq e1).trans
    (QuotientGroup.quotientQuotientEquivQuotient X (X ⊔ Y) le_sup_left)).trans
    (((QuotientGroup.quotientMulEquivOfEq hXY).trans
      (QuotientGroup.quotientQuotientEquivQuotient Y (Y ⊔ X) le_sup_left).symm).trans
      (QuotientGroup.quotientMulEquivOfEq e2).symm)⟩
