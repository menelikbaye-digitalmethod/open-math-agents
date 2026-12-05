import OMAStatements.S_mo_446067
import Mathlib
open CategoryTheory TopCat

theorem OMA.solution : type_of% @OMA.S_mo_446067.main := by
  intro X V W f
  rw [quasiIso_iff]
  apply forall_congr'
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact Presheaf.isIso_iff_stalkFunctor_map_iso (HomologicalComplex.homologyMap f i)
