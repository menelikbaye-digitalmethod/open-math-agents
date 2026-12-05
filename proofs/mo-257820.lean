import OMAStatements.S_mo_257820
import Mathlib
open MeasureTheory OMA.S_mo_257820
private noncomputable def F (x : E) := Real.log (1 + ‖x‖^2)
private lemma D (x y : E) : fderiv ℝ F x y = 2 * inner ℝ x y / (1 + ‖x‖^2) := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.const_add 1).log (by dsimp; positivity)
  rw [show fderiv ℝ F x = _ from h.fderiv]
  simp [div_eq_inv_mul, mul_comm, innerSL_apply_apply, two_mul, add_mul]
private lemma smoothF : ContDiff ℝ 2 F := by
  apply ContDiff.log
  · have h : ContDiff ℝ 2 (fun x : E => ‖x‖^2) := by
      simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fun_prop
    exact contDiff_const.add h
  · intro x; positivity
private lemma posF (x : E) : 0 ≤ F x := Real.log_nonneg (by linarith [sq_nonneg ‖x‖])
theorem OMA.solution : type_of% @OMA.S_mo_257820.main := by
  refine ⟨fun n => ((n:ℝ)+1)⁻¹, F, 4, fun n => by positivity, ?_, ?_, smoothF, posF, ?_, ?_, ?_⟩
  · have h (n : ℕ) : |(n:ℝ)+1| = n+1 := abs_of_nonneg (by positivity)
    simpa [h] using (Real.summable_one_div_nat_add_rpow 1 1)
  · convert (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num) using 1 <;> norm_num [abs_of_nonneg, inv_pow]
  · intro e he
    refine ⟨2 * e^2 / (1+e^2), by positivity, fun x hx => ?_⟩
    rw [D, inner_neg_right, real_inner_self_eq_norm_sq]
    field_simp <;> nlinarith [sq_nonneg (‖x‖-e)]
  · intro e he
    refine ⟨Real.log (1+e^2), Real.log_pos (by nlinarith [sq_pos_of_pos he]), fun x hx => ?_⟩
    simp [F, abs_of_nonneg (Real.log_nonneg (by linarith [sq_nonneg ‖x‖]) : 0 ≤ Real.log (1+ ‖x‖^2))]
    apply Real.log_le_log (by positivity); gcongr
  · intro μ _ x hi hm t
    let k := t^2 / (1+‖x‖^2)
    have bound (y : E) : F (x+t • y) - F x - t * fderiv ℝ F x y ≤ k * ‖y‖^2 := by
      rw [D]; unfold F k
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+‖x+t • y‖^2)/(1+‖x‖^2))
      apply le_trans (sub_le_sub_right h _)
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp; ring_nf; rfl
    have hn : Integrable (fun y : E => ‖y‖) μ := ((integrable_const (1:ℝ)).add hi).mono' (by fun_prop) (Filter.Eventually.of_forall (fun y => by simp only [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]; nlinarith [sq_nonneg (‖y‖-1)]))
    have hl : Integrable (fun y => t * fderiv ℝ F x y) μ := (((hn.const_mul ‖fderiv ℝ F x‖).mono' (fderiv ℝ F x).continuous.aestronglyMeasurable (Filter.Eventually.of_forall (fderiv ℝ F x).le_opNorm))).const_mul t
    have hf : Integrable (fun y : E => F (x+t • y)) μ := by
      apply (((hi.const_mul k).add (integrable_const (F x))).add hl).mono' (smoothF.continuous.comp (by fun_prop : Continuous (fun y : E => x+t • y))).aestronglyMeasurable
      filter_upwards with y
      change ‖F (x + t • y)‖ ≤ k * ‖y‖^2 + F x + t * fderiv ℝ F x y
      rw [Real.norm_of_nonneg (posF _)]
      linarith [bound y]
    have H := (hf.sub (integrable_const (F x))).sub hl
    refine ⟨H, ?_⟩
    calc
      _ ≤ ∫ y : E, k * ‖y‖^2 ∂μ := integral_mono H (hi.const_mul k) bound
      _ = k * (‖x‖^2+2) := by rw [integral_const_mul, hm]
      _ ≤ _ := by dsimp [k]; field_simp; nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖x‖)]
