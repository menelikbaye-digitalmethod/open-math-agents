import OMAStatements.S_mo_326241
import Mathlib
open OMA.S_mo_326241 Real Set
open scoped ContDiff
private lemma tn (t : ℝ) : ‖tangent t‖ = 1 := by simp [tangent, norm_mul, norm_circleMap_zero]
private lemma td (t : ℝ) : HasDerivAt tangent (tangent t * Complex.I) t := (hasDerivAt_circleMap 0 1 t).mul_const _
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326241.main) := by
 rintro ⟨A,hA,h⟩
 let d := (10*A+1)⁻¹
 have hp : 0 < 10*A+1 := by positivity
 have hd : 0 < d := inv_pos.mpr hp
 have he : (10*A+1)*d = 1 := mul_inv_cancel₀ hp.ne'
 have hsmall : d ≤ 1 := by nlinarith [mul_pos hA hd]
 let b := 2*π-d
 have hb : 1 < b := by dsimp [b]; linarith [pi_gt_three]
 have hb' : b < 2*π := by dsimp [b]; linarith
 let Y := fun t : ℝ => t • tangent t
 have sm : ContDiff ℝ ∞ Y := contDiff_id.smul ((contDiff_circleMap 0 1).mul contDiff_const)
 have hn (t : ℝ) : ‖Y t‖ = |t| := by simp [Y,norm_smul,tn,Real.norm_eq_abs]
 have fx : Field (fun _ => 0) := ⟨fun _ => rfl,contDiff_const,fun _ => ⟨0,by simp⟩⟩
 obtain ⟨Z,⟨per,sz,_⟩,eq, D,hD,bound⟩ := h 1 _ fx b 10 (by linarith) hb' (by norm_num) Y sm (fun t _ => ⟨t,rfl⟩) (by
   refine ⟨9,by norm_num,?_⟩
   intro t ht j hj
   have ht' : t < 8 := by linarith [ht.2,pi_lt_four]
   have dy := (hasDerivAt_id t).smul (td t)
   change HasDerivAt Y _ t at dy
   interval_cases j
   · simp [hn,abs_of_nonneg ht.1]; linarith
   · simp [iteratedDeriv_one,dy.deriv]; apply (norm_add_le _ _).trans
     simp [norm_smul, norm_mul, tn,Real.norm_eq_abs,abs_of_nonneg ht.1]; linarith)
 have bd (t : ℝ) : ‖deriv Z t‖ ≤ D := by simpa [iteratedDeriv_one] using bound t (mem_univ _) 1 le_rfl
 have lip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Z) (s := (univ : Set ℝ)) (fun t _ => sz.differentiable (by simp) t) (fun t _ => bd t) convex_univ (mem_univ b) (mem_univ (2*π))
 have p : Z (2*π) = Z 0 := by simpa using per 0
 rw [p,eq (show (0:ℝ) ∈ Icc 0 b from ⟨le_rfl,by linarith⟩),eq (show b ∈ Icc 0 b from ⟨by linarith,le_rfl⟩)] at lip
 have z : Y 0 = 0 := by simp [Y]
 have sub : 2*π-b = d := by dsimp [b]; ring
 rw [z,zero_sub,norm_neg,hn,abs_of_pos (by linarith),sub,Real.norm_eq_abs,abs_of_pos hd] at lip
 nlinarith [mul_lt_mul_of_pos_right hD hd]
