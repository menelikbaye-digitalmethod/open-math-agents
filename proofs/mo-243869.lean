import OMAStatements.S_mo_243869
import Mathlib

open OMA.S_mo_243869 Polynomial Set

namespace ConvexSextic

noncomputable def p : ℝ[X] := (X-1)^6 + C 12 * X * (X-1)^4 + C 200 * X^3

lemma monic_p : p.Monic := by
  have hm : (X - (1 : ℝ[X])).Monic := by simpa using monic_X_sub_C (1 : ℝ)
  have hd : (X - (1 : ℝ[X])).degree = 1 := by simpa using degree_X_sub_C (1 : ℝ)
  have h6 : ((X - (1 : ℝ[X]))^6).degree = 6 := by rw [degree_pow,hd]; norm_num
  have h5 : (C (12 : ℝ) * X * (X-1)^4).degree = 5 := by
    rw [degree_mul, degree_mul, degree_C (by norm_num), degree_X, degree_pow, hd]
    norm_num
  have h3 : (C (200 : ℝ) * X^3).degree = 3 := by
    rw [degree_mul, degree_C (by norm_num), degree_pow, degree_X]
    norm_num
  unfold p
  apply ((hm.pow 6).add_of_left (by rw [h5,h6]; norm_num)).add_of_left
  rw [degree_add_eq_left_of_degree_lt (by rw [h5,h6]; norm_num),h6,h3]
  norm_num

lemma eval_pos (t : ℝ) (ht : 0 ≤ t) : 0 < p.eval t := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · norm_num [p]
  · simp [p]
    positivity

noncomputable def v (x : ℝ) := Real.cosh x - 1
noncomputable def H (x : ℝ) := 200 + 48*v x^2 + 8*v x^3
noncomputable def D (x : ℝ) := (96*v x + 24*v x^2) * Real.sinh x
noncomputable def E (x : ℝ) :=
  (96 + 48*v x) * (Real.sinh x)^2 + (96*v x+24*v x^2)*Real.cosh x
noncomputable def g (x : ℝ) := 3*x + Real.log (H x)
noncomputable def num (u : ℝ) := 57600*u + 62400*u^2 + 8064*u^3 + 192*u^3*(u-3)^2

lemma v_nonneg (x : ℝ) : 0 ≤ v x := sub_nonneg.mpr (Real.one_le_cosh x)

lemma hpos (x : ℝ) : 0 < H x := by
  have hv := v_nonneg x
  unfold H
  positivity

lemma profile_eq : (fun x : ℝ => Real.log (p.eval (Real.exp x))) = g := by
  funext x
  have hx := Real.exp_pos x
  have hv : v x = (Real.exp x - 1)^2 / (2*Real.exp x) := by
    rw [v, Real.cosh_eq, Real.exp_neg]
    field_simp
    <;> ring
  have hp : p.eval (Real.exp x) = (Real.exp x)^3 * H x := by
    simp [p,H,hv]
    field_simp
    <;> ring
  rw [hp, Real.log_mul (by positivity) (hpos x).ne', Real.log_pow, Real.log_exp]
  simp [g]

lemma dv (x : ℝ) : HasDerivAt v (Real.sinh x) x := (Real.hasDerivAt_cosh x).sub_const 1

lemma dH (x : ℝ) : HasDerivAt H (D x) x := by
  have hv := dv x
  convert ((hasDerivAt_const x (200:ℝ)).add ((hv.pow 2).const_mul (48:ℝ))).add
    ((hv.pow 3).const_mul (8:ℝ)) using 1 <;>
    first | rfl | (unfold D; ring)

lemma dD (x : ℝ) : HasDerivAt D (E x) x := by
  have hv := dv x
  convert ((hv.const_mul (96:ℝ)).add ((hv.pow 2).const_mul (24:ℝ))).mul
    (Real.hasDerivAt_sinh x) using 1 <;>
    first | rfl | (simp [E, Pi.add_apply, Pi.pow_apply] <;> ring)

lemma dg (x : ℝ) : HasDerivAt g (3+D x/H x) x := by
  have hh := ((hasDerivAt_id x).const_mul (3:ℝ)).add ((dH x).log (hpos x).ne')
  convert hh using 1 <;> first | rfl | (simp [g, id_def] <;> ring)

lemma second (x : ℝ) : deriv (deriv g) x = num (v x) / H x^2 := by
  have hg : deriv g = fun x => 3+D x/H x := funext fun x => (dg x).deriv
  have hh := (hasDerivAt_const x (3:ℝ)).add ((dD x).div (dH x) (hpos x).ne')
  change HasDerivAt (fun y : ℝ => 3 + D y / H y) _ x at hh
  rw [hg, hh.deriv]
  simp only [zero_add]
  have hs : (Real.sinh x)^2 = v x^2 + 2*v x := by
    unfold v
    nlinarith [Real.cosh_sq_sub_sinh_sq x]
  have hc : Real.cosh x = v x + 1 := (sub_add_cancel _ _).symm
  have hf : D x * D x = (96*v x+24*v x^2)^2 * (Real.sinh x)^2 := by unfold D; ring
  congr 1
  rw [hf]
  unfold E H num
  rw [hs,hc]
  ring

lemma strict_g : StrictConvexOn ℝ univ g := by
  have hgD : Differentiable ℝ g := fun x => (dg x).differentiableAt
  have hg : Continuous g := hgD.continuous
  have hder : Continuous (deriv g) := by
    have h : deriv g = fun x => 3+D x/H x := funext fun x => (dg x).deriv
    rw [h]
    have hd : Differentiable ℝ D := fun x => (dD x).differentiableAt
    have hh : Differentiable ℝ H := fun x => (dH x).differentiableAt
    exact continuous_const.add (hd.continuous.div hh.continuous fun x => (hpos x).ne')
  have hp (x : ℝ) (hx : x ≠ 0) : 0 < deriv (deriv g) x := by
    rw [second]
    have hv : 0 < v x := sub_pos.mpr (Real.one_lt_cosh.mpr hx)
    apply div_pos _ (sq_pos_of_pos (hpos x))
    unfold num
    have h₁ : 0 < 57600*v x := by positivity
    have h₂ : 0 ≤ 62400*v x^2 + 8064*v x^3 + 192*v x^3*(v x-3)^2 := by positivity
    linarith
  have hl : StrictMonoOn (deriv g) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic _) hder.continuousOn fun x hx => by
      rw [interior_Iic] at hx
      exact hp x (ne_of_lt hx)
  have hr : StrictMonoOn (deriv g) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hder.continuousOn fun x hx => by
      rw [interior_Ici] at hx
      exact hp x (ne_of_gt hx)
  apply StrictMono.strictConvexOn_univ_of_deriv hg
  intro x y hxy
  by_cases hy : y ≤ 0
  · exact hl (hxy.le.trans hy) hy hxy
  by_cases hx : 0 ≤ x
  · exact hr hx (hx.trans hxy.le) hxy
  exact (hl (le_of_not_ge hx) (Set.mem_Iic.mpr (le_refl (0:ℝ))) (lt_of_not_ge hx)).trans
    (hr (Set.mem_Ici.mpr (le_refl (0:ℝ))) (le_of_not_ge hy) (lt_of_not_ge hy))

end ConvexSextic

theorem OMA.solution : type_of% @OMA.S_mo_243869.main := by
  open ConvexSextic in
  intro h
  have hg : StrictConvexOn ℝ Set.univ (fun x : ℝ => Real.log (p.eval (Real.exp x))) := profile_eq.symm ▸ strict_g
  have hh := h p monic_p eval_pos hg 0
  change 0 < deriv (deriv (fun x : ℝ => Real.log (p.eval (Real.exp x)))) 0 at hh
  rw [profile_eq,second] at hh
  norm_num [num,v] at hh