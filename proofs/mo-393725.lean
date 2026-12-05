import OMAStatements.S_mo_393725
import Mathlib
open OMA.S_mo_393725
private lemma posS (x : V) : 0 < scale x := by unfold scale; positivity
private lemma sc (x : V) : scale x * (1 + ‖x‖^2) = 2 := by
  unfold scale
  field_simp [show 1 + ‖x‖^2 ≠ 0 by positivity]
private lemma sp (a : ℝ → V) (t : ℝ) (h : DifferentiableAt ℝ a t) : speed (lift ∘ a) t = scale (a t) * ‖deriv a t‖ := by
  let x := a t
  let w := deriv a t
  let k := scale x
  let i := inner ℝ x w
  have ha : HasDerivAt a w t := h.hasDerivAt
  have hn : HasDerivAt (fun s => 1 + ‖a s‖^2) (2*i) t := by
    have H := (ha.inner ℝ ha).const_add (1:ℝ)
    simpa [real_inner_self_eq_norm_sq, real_inner_comm w (a t), i, x, two_mul] using H
  have hk : HasDerivAt (fun s => scale (a s)) (-k^2*i) t := by
    have H := (hasDerivAt_const t (2:ℝ)).div hn (by positivity)
    apply H.congr_deriv
    dsimp [k,x,scale]
    field_simp [show 1 + ‖a t‖^2 ≠ 0 by positivity] <;> ring
  have hd := hk.smul ha
  have he := (hasDerivAt_const t (1:ℝ)).sub hk
  change Real.sqrt (‖deriv ((fun s => scale (a s)) • a) t‖^2 + (deriv ((fun _ : ℝ => (1:ℝ)) - (fun s => scale (a s))) t)^2) = k * ‖w‖
  rw [hd.deriv, he.deriv]
  change Real.sqrt (‖k • w + (-k^2*i) • x‖^2 + (0 - -k^2*i)^2) = _
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (mul_nonneg (posS x).le (norm_nonneg _))).2
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, real_inner_comm x w, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  have H : k*(1+‖x‖^2) = 2 := sc x
  dsimp only [i]
  change _ = k^2 * ‖w‖^2
  linear_combination k^3 * (inner ℝ x w)^2 * H
private lemma den (x y : V) : 2*(1-Real.cos (arc (lift x) (lift y))) = scale x * scale y * ‖x-y‖^2 := by
  let k := scale x
  let l := scale y
  let d := inner ℝ x y
  let z := k*l*d + (1-k)*(1-l)
  have hx : k*(1+‖x‖^2)=2 := sc x
  have hy : l*(1+‖y‖^2)=2 := sc y
  have hm : 2*(1-z) = k*l*‖x-y‖^2 := by
    rw [norm_sub_sq_real]; dsimp [z,d]; linear_combination -l*hx - k*hy
  have hp : 2*(1+z) = ‖k • x + l • y‖^2 + (2-k-l)^2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    simp only [mul_pow, sq_abs]; dsimp [z,d]; linear_combination -k*hx - l*hy
  have hk : 0 ≤ k := (posS x).le
  have hl : 0 ≤ l := (posS y).le
  have hz : Real.cos (Real.arccos z) = z := Real.cos_arccos (by nlinarith [sq_nonneg ‖k • x + l • y‖, sq_nonneg (2-k-l)]) (by nlinarith [mul_nonneg (mul_nonneg hk hl) (sq_nonneg ‖x-y‖)])
  unfold arc lift
  simp only [real_inner_smul_left, real_inner_smul_right]
  change 2*(1-Real.cos (Real.arccos (l*(k*d)+(1-k)*(1-l)))) = _
  rw [mul_left_comm l k d, ← mul_assoc, hz]; exact hm
theorem OMA.solution : type_of% @OMA.S_mo_393725.main := by
  intro a b _ _ ha hb hab
  apply intervalIntegral.integral_congr
  intro u _
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  rw [sp a u ((ha.differentiable (by decide)).differentiableAt), sp b v ((hb.differentiable (by decide)).differentiableAt), den]
  field_simp [(posS (a u)).ne', (posS (b v)).ne', norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hab u v))]
  <;> ring
