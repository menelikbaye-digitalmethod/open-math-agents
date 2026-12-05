import OMAStatements.S_mo_98690
import Mathlib
open OMA.S_mo_98690
private theorem constArea {a : ℂ → ℝ} (h : HarmonicArea a) (z : ℂ) : a z = a 0 := by
  apply is_const_of_fderiv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).fderiv)
theorem OMA.solution : type_of% @OMA.S_mo_98690.main := by
  intro f hf
  constructor
  · intro h
    have hd := h (fun _ => 1) (fun x => hasFDerivAt_const (1:ℝ) x)
    have hn (z : ℂ) : ‖deriv f z‖ = ‖deriv f 0‖ := by
      have hh := constArea hd z
      simp [pullArea] at hh
      nlinarith [norm_nonneg (deriv f z), norm_nonneg (deriv f 0)]
    have hc (z : ℂ) : deriv f z = deriv f 0 := by
      apply hf.deriv.apply_eq_apply_of_bounded _ z 0
      apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := ‖deriv f 0‖)).subset
      rintro _ ⟨t,rfl⟩
      simpa [Metric.mem_closedBall] using (hn t).le
    refine ⟨deriv f 0, f 0, fun z => ?_⟩
    have hh (x : ℂ) : HasDerivAt (fun t => f t - deriv f 0 * t) 0 x := by
      have h₁ : HasDerivAt f (deriv f 0) x := hc x ▸ (hf x).hasDerivAt
      have h₂ : HasDerivAt (fun t : ℂ => deriv f 0 * t) (deriv f 0) x := by simpa using (hasDerivAt_id x).const_mul (deriv f 0)
      have H := h₁.sub h₂
      rw [sub_self] at H
      exact H
    have he := is_const_of_deriv_eq_zero (fun x => (hh x).differentiableAt) (fun x => (hh x).deriv) z 0
    simp at he
    linear_combination he
  · rintro ⟨b,c,hf'⟩ a ha z
    have he : f = fun x => b*x+c := funext hf'
    subst f
    have hd (x : ℂ) : deriv (fun t => b*t+c) x = b := by
      simpa using (((hasDerivAt_id x).const_mul b).add_const c).deriv
    have he : pullArea (fun t => b*t+c) a = fun _ => a 0 * ‖b‖^2 := by
      funext x
      simp [pullArea, hd, constArea ha (b*x+c)]
    rw [he]
    exact hasFDerivAt_const _ _
