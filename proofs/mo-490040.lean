import OMAStatements.S_mo_490040
import Mathlib
open OMA.S_mo_490040 Matrix
open scoped Matrix.Norms.L2Operator
private theorem calcCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x b h : E) (g : ℝ) :
 let p := fun t : ℝ => x + (g*Real.sin t*Real.cos t) • b + (g*Real.sin t^2) • h
 deriv (deriv (f ∘ p)) 0 = g^2 * fderiv ℝ (fderiv ℝ f) x b b + 2*g*fderiv ℝ f x h := by
 intro p
 let v := fun t : ℝ => (g*Real.cos t*Real.cos t + g*Real.sin t*(-Real.sin t)) • b + (g*(2*Real.sin t*Real.cos t)) • h
 have hp (t : ℝ) : HasDerivAt p (v t) t := by
  dsimp [p,v]
  convert (((hasDerivAt_const t x).add ((((Real.hasDerivAt_sin t).const_mul g).mul (Real.hasDerivAt_cos t)).smul_const b)).add ((((Real.hasDerivAt_sin t).pow 2).const_mul g).smul_const h)) using 1 <;> first | rfl | (simp <;> ring_nf)
 have hv : HasDerivAt v ((2*g) • h) 0 := by
  dsimp [v]
  convert ((((((Real.hasDerivAt_cos 0).const_mul g).mul (Real.hasDerivAt_cos 0)).add (((Real.hasDerivAt_sin 0).const_mul g).mul (Real.hasDerivAt_sin 0).neg)).smul_const b).add (((((Real.hasDerivAt_sin 0).const_mul 2).mul (Real.hasDerivAt_cos 0)).const_mul g).smul_const h)) using 1 <;> first | rfl | (simp <;> ring_nf)
 have hd := hf.differentiable (by norm_num)
 have hd' := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
 have eqd : deriv (f ∘ p) = fun t => fderiv ℝ f (p t) (v t) := funext fun t => ((hd _).hasFDerivAt.comp_hasDerivAt t (hp t)).deriv
 have hh := (((hd' _).hasFDerivAt.comp_hasDerivAt 0 (hp 0)).clm_apply hv).deriv
 rw [eqd]; change deriv (fun t => ((fderiv ℝ f ∘ p) t) (v t)) 0 = _
 rw [hh]
 change (fderiv ℝ (fderiv ℝ f) (p 0) (v 0)) (v 0) + fderiv ℝ f (p 0) ((2*g) • h) = _
 simp [p,v,smul_eq_mul]; ring

theorem OMA.solution : type_of% @OMA.S_mo_490040.main := by
 intro n l hl U F hF f
 have hf : ContDiff ℝ 2 f := by dsimp [f]; fun_prop
 unfold lap radial angular
 rw [add_assoc]
 apply congrArg (_ + ·)
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro i _
 rw [← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro j hj
 have hij := Finset.mem_Ioi.mp hj
 have he (z : ℂ) := calcCurve f hf (D l) (B i j z) (H i j) (l j-l i)
 unfold orbit
 rw [he 1, he Complex.I]
 unfold second
 have h := hl.ne hij.ne
 field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm] <;> ring
