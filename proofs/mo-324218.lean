import OMAStatements.S_mo_324218
import Mathlib
open OMA.S_mo_324218

theorem OMA.solution : type_of% @OMA.S_mo_324218.main := by
  rintro ⟨s, hu, hm, hi⟩
  let R : M := -1
  let F : M := !![0,1;1,0]
  have hr : good R := by simp [good, R, Matrix.one_apply]
  have hf : good F := by
    refine ⟨?_, by simp [F], by simp [F]⟩
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hc : s R * s F = s F * s R := by
    rw [← hm _ _ hr hf, ← hm _ _ hf hr]; simp [R]
  obtain ⟨a,b⟩ := hi R hr
  obtain ⟨c,d⟩ := hi F hf
  have aa := Matrix.ext_iff.mpr a 1 0
  have ab := Matrix.ext_iff.mpr a 0 0
  have ba := Matrix.ext_iff.mpr b 0 0
  have cc := Matrix.ext_iff.mpr c 0 0
  have cd := Matrix.ext_iff.mpr c 1 0
  have dc := Matrix.ext_iff.mpr d 0 1
  have comm := Matrix.ext_iff.mpr hc 0 1
  have ur := Matrix.ext_iff.mpr (hu R hr) 0 0
  have uf := Matrix.ext_iff.mpr (hu F hf) 0 0
  norm_num [C,D, R,F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at aa ab ba cc cd dc comm ur uf
  grind
