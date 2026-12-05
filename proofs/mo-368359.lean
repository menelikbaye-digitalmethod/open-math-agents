import OMAStatements.S_mo_368359
import Mathlib
open Matrix
 theorem OMA.solution : type_of% @OMA.S_mo_368359.main := by
  intro K _ d u v a b c p q r s t w ha
  dsimp only
  constructor
  · intro i j k
    ext l
    fin_cases l <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
  · simp [Matrix.det_fin_three, Matrix.det_fin_two]
    field_simp
    ring
