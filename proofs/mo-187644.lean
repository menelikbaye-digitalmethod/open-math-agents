import OMAStatements.S_mo_187644

open CategoryTheory CategoryTheory.Abelian

theorem OMA.solution : type_of% @OMA.S_mo_187644.main := by
  intro X Y f S h n V W i x
  dsimp only
  symm
  apply Ext.comp_assoc
  all_goals omega
