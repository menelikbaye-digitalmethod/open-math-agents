import OMAStatements.S_mo_317342
import Mathlib
open Real OMA.S_mo_317342
open scoped ContDiff
private theorem posW (t : ℝ) : 0 < w t := Real.sqrt_pos.2 (by positivity)
private theorem smoothV (i : Fin 3) : ContDiff ℝ ∞ (fun t => w t * T t i) := by
 apply ContDiff.mul
 · apply ContDiff.sqrt <;> first | fun_prop | intro x; positivity
 · fin_cases i <;> simp [T] <;> fun_prop
private theorem vel (t : ℝ) (i : Fin 3) : HasDerivAt (fun s => curve s i) (w t * T t i) t := by
 have h := (smoothV i).continuous
 exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable ..) (h.stronglyMeasurable.stronglyMeasurableAtFilter) h.continuousAt
private theorem anti (t : ℝ) (i : Fin 3) : w (t+π)*T (t+π) i = -(w t*T t i) := by
 fin_cases i <;> simp [w,T, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
theorem OMA.solution : type_of% @OMA.S_mo_317342.main := by
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro i
   apply (contDiff_succ_iff_deriv (n := ∞)).2
   refine ⟨fun t => (vel t i).differentiableAt, by simp, ?_⟩
   rw [show deriv (fun t => curve t i) = _ from funext (fun t => (vel t i).deriv)]
   exact smoothV i
 · intro t
   funext i
   let f := fun s => w s * T s i
   have h : Continuous f := (smoothV i).continuous
   have he : (∫ x in t+π..t+2*π, f x) = -(∫ x in t..t+π, f x) := by
     rw [show t+2*π = t+π+π by ring, ← intervalIntegral.integral_comp_add_right]
     simp only [f, anti, intervalIntegral.integral_neg]
   change (∫ x in 0..t+2*π, f x) = ∫ x in 0..t, f x
   rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable 0 t) (h.intervalIntegrable t (t+2*π)), ← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable t (t+π)) (h.intervalIntegrable (t+π) (t+2*π)), he]; ring
 · intro t
   refine ⟨posW t, fun i => (vel t i).deriv, ?_, ?_⟩
   · simp [Fin.sum_univ_succ,T]; nlinarith [sin_sq_add_cos_sq t, congrArg (fun x : ℝ => sin t ^ 2 * x) (sin_sq_add_cos_sq (2*t))]
   · have hd : HasDerivAt (fun s : ℝ => 2*s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
     have h1 : deriv (fun x => sin x * cos (2*x)) t = cos t * cos (2*t) + sin t * (-sin (2*t) * 2) := ((Real.hasDerivAt_sin t).fun_mul ((Real.hasDerivAt_cos _).comp t hd)).deriv
     have h2 : deriv (fun x => sin x * sin (2*x)) t = cos t * sin (2*t) + sin t * (cos (2*t) * 2) := ((Real.hasDerivAt_sin t).fun_mul ((Real.hasDerivAt_sin _).comp t hd)).deriv
     simp [Fin.sum_univ_succ,T,h1,h2,w, Real.sq_sqrt (show 0 ≤ 1+4*sin t^2 by positivity)]
     nlinarith [sin_sq_add_cos_sq t, congrArg (fun x : ℝ => cos t ^ 2 * x) (sin_sq_add_cos_sq (2*t)), congrArg (fun x : ℝ => 4*sin t ^ 2 * x) (sin_sq_add_cos_sq (2*t))]
 · intro a b c d h
   have e (t : ℝ) : a*T t 0 + b*T t 1 + c*T t 2 = 0 := by
     have H := (((vel t 0).const_mul a).add ((vel t 1).const_mul b)).add ((vel t 2).const_mul c)
     have K : (fun s => a*curve s 0 + b*curve s 1 + c*curve s 2) = fun _ => d := funext h
     have L := H.deriv
     change deriv (fun s => a*curve s 0 + b*curve s 1 + c*curve s 2) t = _ at L
     rw [K, deriv_const] at L
     exact (mul_eq_zero.mp (show w t * (a*T t 0+b*T t 1+c*T t 2) = 0 by linarith only [L])).resolve_left (posW t).ne'
   have ha : a = 0 := by simpa [T] using e 0
   have hb : b = 0 := by simpa [T,ha,show 2*(π/2) = π by ring] using e (π/2)
   have hc := e (π/4)
   rw [ha,hb,zero_mul,zero_mul,zero_add,zero_add] at hc
   change c * (sin (π/4) * sin (2*(π/4))) = 0 at hc
   rw [show 2*(π/4) = π/2 by ring,sin_pi_div_two,mul_one] at hc
   exact ⟨ha,hb,(mul_eq_zero.mp hc).resolve_right (ne_of_gt (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])))⟩
