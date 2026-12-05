import OMAStatements.S_mo_260424
import Mathlib

open Matrix in
open scoped ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_260424.main := by
  refine ⟨!![(3/5 : ℂ), 4/5; 0, 0], (!![(3/5 : ℂ), 4/5; 0, 0])ᴴ * !![(3/5 : ℂ), 4/5; 0, 0],
    Matrix.posSemidef_conjTranspose_mul_self _, ?_, ⟨0, ?_⟩⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat] <;> ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat]
    norm_num [Complex.div_re, Complex.normSq]

