import OMAStatements.S_mo_453704
import Mathlib
open OMA.S_mo_453704 PowerSeries
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453704.main) := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let u : SchwartzMap ℝ ℝ := b.hasCompactSupport.toSchwartzMap b.contDiff
  obtain ⟨M,s,f,g,hm,-⟩ := h u u
  obtain ⟨_,_,he⟩ := hm 1 one_pos
  obtain ⟨hz,eqn⟩ := he 0
  have hh := congrArg (fun A : Mat => constantCoeff (A 0 1)) eqn
  have hz' : constantCoeff (M 1 0 0 1) = 0 := by simpa only [coeff_zero_eq_constantCoeff_apply] using hz 0 1
  simp [forcing, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hz'] at hh
  have hu : u 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  simp [hu] at hh
