import OMAStatements.S_mo_485471
import Mathlib
open OMA.S_mo_485471
private def pt (a b : ℝ) (hb : 0 < b) : UpperHalfPlane := ⟨⟨a,b⟩,hb⟩
private theorem cd (a b : ℝ) (hb : 0 < b) : Real.cosh (dist (pt 0 b hb) (pt a 1 one_pos)) = 1 + (a^2+(b-1)^2)/(2*b) := by
 rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, Complex.sq_norm]
 simp [pt, Complex.normSq_apply]
 ring
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485471.main) := by
 intro H
 let b := (7 + Real.sqrt 41)/2
 have bs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 41)
 have hb : 0 < b := by dsimp [b]; positivity
 let x := pt 0 1 one_pos
 let y := pt 0 b hb
 let z := pt 1 1 one_pos
 let d := dist x z
 have hd : Real.cosh d = 3/2 := by norm_num [d,x,z,cd]
 have hy : Real.cosh (dist y z) = 7/2 := by
  rw [show Real.cosh (dist y z) = _ from cd 1 b hb]
  field_simp
  dsimp [b]; nlinarith
 have he : dist y z = 2*d := by
  apply Real.cosh_injOn (dist_nonneg) (show 0 ≤ 2*d from mul_nonneg (by norm_num) dist_nonneg)
  rw [hy,Real.cosh_two_mul]; nlinarith [Real.cosh_sq_sub_sinh_sq d]
 have dp : 0 < d := by
  have hn : 0 ≤ d := dist_nonneg
  by_contra! hn'; have hz : d = 0 := le_antisymm hn' hn
  rw [hz,Real.cosh_zero] at hd; norm_num at hd
 have sp := Real.sinh_pos_iff.mpr dp
 have h := congrArg Prod.fst (H x y z rfl)
 change dist y z / Real.sinh (dist y z) * ((1-0)/1) + dist x y / Real.sinh (dist x y) * ((0-0)/b) = d / Real.sinh d * ((1-0)/1) at h
 simp only [sub_zero,sub_self,zero_div,div_one,mul_one,mul_zero,add_zero] at h
 rw [he, Real.sinh_two_mul, hd] at h
 field_simp at h
 nlinarith
