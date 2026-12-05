import OMAStatements.S_mo_509337
import Mathlib
noncomputable section
open Real OMA.S_mo_509337
private def r (t : ℝ) := 2 + sin (2*t)
private def X (t : ℝ) := 5/2*cos (4*t)+5*cos (2*t)
private def Y (t : ℝ) := 5/2*sin (4*t)+5*sin (2*t)
private def F (t v : ℝ) : V := (X t+r t*cos v*cos (3*t), Y t+r t*cos v*sin (3*t), r t*sin v)
private lemma periodic_aux (t : ℝ) : 2*(t+Real.pi)=2*t+2*Real.pi ∧ 3*(t+Real.pi)=(3*t+Real.pi)+2*Real.pi ∧ 4*(t+Real.pi)=(4*t+2*Real.pi)+2*Real.pi := by exact ⟨by ring, by ring, by ring⟩
private def ds (n t : ℝ) := ((hasDerivAt_id' t).const_mul n).sin
private def dc (n t : ℝ) := ((hasDerivAt_id' t).const_mul n).cos
theorem OMA.solution : type_of% @OMA.S_mo_509337.main := by
 refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
 · unfold F X Y r; apply ContDiff.analyticOnNhd; fun_prop
 · intros; simp [F]
 · intro t v; obtain ⟨h,i,j⟩ := periodic_aux t; simp [F,X,Y,r,h,i,j,cos_sub,sin_sub]
 · intro t v a b H
   have dr := (hasDerivAt_const t (2:ℝ)).add (ds 2 t)
   have dx := ((dc 4 t).const_mul (5/2)).add ((dc 2 t).const_mul 5)
   have dy := ((ds 4 t).const_mul (5/2)).add ((ds 2 t).const_mul 5)
   have ht : HasDerivAt (fun s => F s v) ((-10*sin (4*t)-10*sin (2*t)+2*cos (2*t)*cos v*cos (3*t)-3*r t*cos v*sin (3*t)), (10*cos (4*t)+10*cos (2*t)+2*cos (2*t)*cos v*sin (3*t)+3*r t*cos v*cos (3*t)), 2*cos (2*t)*sin v) t := by
     apply HasDerivAt.prodMk <;> try apply HasDerivAt.prodMk
     · apply (dx.add ((dr.mul_const (cos v)).mul (dc 3 t))).congr_deriv; dsimp [r]; ring
     · apply (dy.add ((dr.mul_const (cos v)).mul (ds 3 t))).congr_deriv; dsimp [r]; ring
     · apply (dr.mul_const (sin v)).congr_deriv; ring
   have hv : HasDerivAt (F t) (-r t*sin v*cos (3*t), -r t*sin v*sin (3*t), r t*cos v) v := by
     apply HasDerivAt.prodMk <;> try apply HasDerivAt.prodMk
     · apply ((((hasDerivAt_cos v).const_mul (r t)).mul_const (cos (3*t))).const_add (X t)).congr_deriv; ring
     · apply ((((hasDerivAt_cos v).const_mul (r t)).mul_const (sin (3*t))).const_add (Y t)).congr_deriv; ring
     · exact (hasDerivAt_sin v).const_mul (r t)
   rw [ht.deriv,hv.deriv] at H
   obtain ⟨hx,hy,hz⟩ := Prod.mk.inj H |>.imp_right Prod.mk.inj
   change a* _ + b* _ = (0:ℝ) at hx hy hz
   have c := cos_sq_add_sin_sq (3*t); have d := cos_sq_add_sin_sq v
   have s : sin (4*t)+sin (2*t)=2*sin (3*t)*cos t := by rw [show 4*t=3*t+t by ring,show 2*t=3*t-t by ring,sin_add,sin_sub]; ring
   have k : cos (4*t)+cos (2*t)=2*cos (3*t)*cos t := by rw [show 4*t=3*t+t by ring,show 2*t=3*t-t by ring,cos_add,cos_sub]; ring
   have normal : a*(20*cos t+3*r t*cos v)=0 := by linear_combination -sin (3*t)*hx+cos (3*t)*hy - a*10*sin (3*t)*s-a*10*cos (3*t)*k-a*(20*cos t+3*r t*cos v)*c
   have radial : a*2*cos (2*t)*cos v-b*r t*sin v=0 := by linear_combination cos (3*t)*hx+sin (3*t)*hy+a*10*cos (3*t)*s-a*10*sin (3*t)*k-(a*2*cos (2*t)*cos v-b*r t*sin v)*c
   have A : a*2*cos (2*t)=0 := by linear_combination cos v*radial+sin v*hz-a*2*cos (2*t)*d
   have B : b*r t=0 := by linear_combination -sin v*radial+cos v*hz-b*r t*d
   have hr : 0 < r t := by unfold r; linarith [neg_one_le_sin (2*t)]
   refine ⟨?_, (mul_eq_zero.mp B).resolve_right hr.ne'⟩
   by_contra ha
   have hh := (mul_eq_zero.mp A).resolve_left (mul_ne_zero ha (by norm_num))
   have hn := (mul_eq_zero.mp normal).resolve_left ha
   rw [cos_two_mul] at hh
   have hr' : r t ≤ 3 := by unfold r; linarith [sin_le_one (2*t)]
   have q := mul_le_mul_of_nonneg_left (cos_le_one v) hr.le
   have p := mul_le_mul_of_nonneg_left (neg_one_le_cos v) hr.le
   nlinarith [mul_nonneg (show 0 ≤ 9+20*cos t by linarith) (show 0 ≤ 9-20*cos t by linarith)]
 · intro t; exact ⟨(X t,Y t,0),(r t*cos (3*t),r t*sin (3*t),0),(0,0,r t), fun v => by ext <;> simp [F] <;> ring⟩
