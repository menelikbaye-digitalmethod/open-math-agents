-- Credit: @zhibuzhibu
import OMAStatements.S_mo_510329

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_510329.main := by
  intro A instA C instC instColimits F K
  have comparison :
      Nonempty (IsColimit (F.mapCocone (Presheaf.tautologicalCocone K))) ↔
        IsIso (colimit.desc _ (F.mapCocone (Presheaf.tautologicalCocone K))) :=
    IsColimit.nonempty_isColimit_iff_isIso_desc (colimit.isColimit _)
  exact comparison.symm.trans
    (preservesColimit_iff_isColimit_mapCocone
      (F := F) (Presheaf.isColimitTautologicalCocone K)).symm
