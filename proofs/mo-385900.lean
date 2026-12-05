import OMAStatements.S_mo_385900
import Mathlib
open MeasureTheory ProbabilityTheory OMA.S_mo_385900
private noncomputable def E (x : ℝ) := ENNReal.ofReal (Real.exp x)
private theorem plusE (a b : ℝ) : E (a+b) = E a * E b := by simp [E, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
private theorem gaussEval (a b : ℝ) : (∫⁻ y, E (a+b*y) ∂N) = E (a+b^2/2) := by
  simp_rw [plusE]
  rw [lintegral_const_mul'' _ (by unfold E; fun_prop)]
  congr 1
  unfold E N
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal b) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) b
  simpa [mgf] using congrArg ENNReal.ofReal h
private instance : IsProbabilityMeasure N := by unfold N; infer_instance
private theorem tilted (t : ℝ) : (∫⁻ p, density p * E (t*(p.1+p.2)) ∂W) = E (t^2/2+(t/2)^2/2) := by
  unfold W
  rw [lintegral_prod _ (by unfold density E; fun_prop)]
  calc
    _ = ∫⁻ x, ∫⁻ y, E ((t*x-(x/2)^2/2)+(t-x/2)*y) ∂N ∂N := by
      congr 1; funext x; congr 1; funext y
      change E _ * E _ = E _
      rw [← plusE]; congr 1; ring
    _ = ∫⁻ x, E (t^2/2+(t/2)*x) ∂N := by
      congr 1; funext x; rw [gaussEval]; congr 1; ring
    _ = _ := gaussEval _ _
private theorem lhsVal : (∫⁻ p, E (p.1.1+p.1.2-p.2/2) ∂W.prod N) = E (9/8) := by
    rw [lintegral_prod _ (by unfold E; fun_prop)]
    simp_rw [show ∀ x y z : ℝ, x+y-z/2 = (x+y)+(-1/2)*z by intros; ring, gaussEval]
    unfold W
    rw [lintegral_prod _ (by unfold E; fun_prop)]
    simp_rw [show ∀ x y : ℝ, x+y+(-1/2:ℝ)^2/2 = (x+1/8)+1*y by intros; ring, gaussEval]
    simp_rw [show ∀ x : ℝ, x+1/8+(1:ℝ)^2/2 = 5/8+1*x by intros; ring, gaussEval]
    congr 1; norm_num
theorem OMA.solution : type_of% @OMA.S_mo_385900.main := by
  intro μ hm hw
  have ev (i : I) : Measurable (fun p : P => p i) := (ContinuousMap.evalCLM ℝ i).continuous.measurable
  have hi : Measurable inc := (ev t1).prodMk ((ev t2).sub (ev t1))
  have hd : Measurable drift := (ContinuousMap.continuous_of_continuous_uncurry drift (by unfold Function.uncurry drift; dsimp; fun_prop)).measurable
  have trans (f : ℝ × ℝ → ENNReal) (hf : Measurable f) : (∫⁻ p, f (inc p) ∂μ) = ∫⁻ x, f x ∂W := by rw [← hw, lintegral_map hf hi]
  have md : Measurable density := by unfold density; fun_prop
  constructor
  · rw [trans _ md]; simpa [E] using tilted 0
  intro eqn
  have a := congrArg (fun m : Measure P => ∫⁻ q : P, E (q t2) ∂m) eqn
  have me : Measurable E := by unfold E; fun_prop
  have mf : Measurable (fun q : P => E (q t2)) := me.comp (ev t2)
  have ma : Measurable (fun p : P × P => p.1 + p.2) := by fun_prop
  have mw : Measurable (fun q : P => density (inc q)) := md.comp hi
  rw [lintegral_map mf ma, lintegral_withDensity_eq_lintegral_mul μ mw mf] at a
  have prod1 := Measure.map_prod_map μ N measurable_id hd
  rw [Measure.map_id] at prod1
  rw [prod1, lintegral_map (by fun_prop) (measurable_id.prodMap hd)] at a
  have prod2 := Measure.map_prod_map μ N hi measurable_id
  rw [Measure.map_id, hw] at prod2
  have l := lhsVal
  rw [prod2, lintegral_map (by fun_prop) (hi.prodMap measurable_id)] at l
  have r := tilted 1
  rw [← trans _ (by unfold density E; fun_prop)] at r
  have dt (x : ℝ) : drift x t2 = -(x/2) := by norm_num [drift,t2]
  have it (p : P) : (inc p).1 + (inc p).2 = p t2 := by dsimp [inc]; ring
  change (∫⁻ p, E (p.1 t2 + drift p.2 t2) ∂μ.prod N) = ∫⁻ p, density (inc p) * E (p t2) ∂μ at a
  change (∫⁻ p, E ((inc p.1).1+(inc p.1).2-p.2/2) ∂μ.prod N) = _ at l
  simp only [dt, ← sub_eq_add_neg] at a
  simp only [it] at l
  simp only [one_mul,it] at r
  have c := l.symm.trans (a.trans r)
  have d := congrArg ENNReal.toReal c
  simp only [E, ENNReal.toReal_ofReal (Real.exp_pos _).le] at d
  have e := Real.exp_injective d
  norm_num at e
