import OMAStatements.S_mo_260100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260100.main := by
  first
    | exact Real.goldenRatio_irrational
    | simpa [Real.goldenRatio] using Real.goldenRatio_irrational
