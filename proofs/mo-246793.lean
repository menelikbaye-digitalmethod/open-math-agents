import OMAStatements.S_mo_246793
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246793.main) := by
  intro h
  obtain ⟨c,b,hc,_,_,_,hr,_⟩ := h (fun t => 2 + Real.sin t) (by fun_prop) (by intro t; simp)
  have h0 := hr 0
  simp at h0
  have hz : c 0 + 1 = 0 := by
    apply sq_eq_zero_iff.mp
    linear_combination h0
  have hd := (hc.differentiable (by simp)).differentiableAt (x := 0) |>.hasDerivAt
  have ha : HasDerivAt (fun t : ℝ => ((2 + Real.sin t : ℝ) : ℂ)) 1 0 := by
    simpa using ((Real.hasDerivAt_sin 0).const_add 2).ofReal_comp
  have H := (hd.pow 2).add (ha.mul hd)
  have he : (fun t : ℝ => c t ^ 2 + ((2 + Real.sin t : ℝ) : ℂ) * c t) = fun _ => -1 := funext hr
  change HasDerivAt (fun t : ℝ => c t ^ 2 + ((2 + Real.sin t : ℝ) : ℂ) * c t) _ 0 at H
  rw [he] at H
  have H' := H.unique (hasDerivAt_const (0 : ℝ) (-1 : ℂ))
  simp at H'
  apply one_ne_zero (α := ℂ)
  linear_combination (2 * deriv c 0 + 1) * hz - H'
