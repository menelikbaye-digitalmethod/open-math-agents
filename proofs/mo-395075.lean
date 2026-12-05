import OMAStatements.S_mo_395075
import Mathlib

open OMA.S_mo_395075 MeasureTheory
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_395075.main := by
  intro d hd A hA p hp s hs
  unfold schattenSq
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => iSup_le fun w => iSup_le fun hw => ?_
  simp only [Measure.restrict_univ]
  have h (i : Fin n) := lintegral_add_compl (μ := (volume : Measure (Space d))) (fun x => ‖A (u i) x‖ₑ ^ 2) hs
  simp_rw [← h, mul_add, Finset.sum_add_distrib]
  apply add_le_add <;>
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le hu (le_iSup_of_le w (le_iSup_of_le hw le_rfl))))
