import OMAStatements.S_mo_480136
import Mathlib
open Real Filter Topology
namespace Osc
noncomputable section
private def h (t : ℝ) := t - sin t * cos t
private def a (t : ℝ) := 1 + h t ^ 2
private def x (t : ℝ) := a t * sin t
private def f (t : ℝ) := (8*sin t^4 + 16*h t*sin t*cos t)/a t
private def g (t : ℝ) := 4*h t*sin t^2*sin t + a t*cos t
private lemma hd (t : ℝ) : HasDerivAt h (2*sin t^2) t := by
  exact ((hasDerivAt_id t).sub ((hasDerivAt_sin t).mul (hasDerivAt_cos t))).congr_deriv (by nlinarith [sin_sq_add_cos_sq t])
private lemma ad (t : ℝ) : HasDerivAt a (4*h t*sin t^2) t := by
  exact (((hd t).pow 2).const_add 1).congr_deriv (by norm_num; ring)
private lemma xd (t : ℝ) : HasDerivAt x (g t) t := (ad t).mul (hasDerivAt_sin t)
private lemma gd (t : ℝ) : HasDerivAt g (8*sin t^5 + 16*h t*sin t^2*cos t - a t*sin t) t := by
  have H := (((((hd t).const_mul 4).mul ((hasDerivAt_sin t).pow 2)).mul (hasDerivAt_sin t)).add ((ad t).mul (hasDerivAt_cos t)))
  exact H.congr_deriv (by norm_num; ring)
private lemma ode (t : ℝ) : deriv (deriv x) t = -x t + f t*x t := by
  rw [show deriv x = g from funext (fun z => (xd z).deriv)]
  rw [(gd t).deriv]
  simp only [x, f, a]
  field_simp [show 1+h t^2 ≠ 0 by positivity]
  ring
private lemma small {e : ℝ} (he : 0 < e) (t : ℝ) (ht : 2+24/e ≤ |t|) : dist (f t) 0 < e := by
  have hb : |sin t * cos t| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * 1 := mul_le_mul (abs_sin_le_one t) (abs_cos_le_one t) (abs_nonneg _) zero_le_one
      _ = 1 := by ring
  have hh := abs_add_le (h t) (sin t*cos t)
  have eq : h t + sin t*cos t = t := by unfold h; ring
  rw [eq] at hh
  have H : 1 + 24/e ≤ |h t| := by linarith
  have H1 : 1 ≤ |h t| := by
    have : 0 ≤ 24/e := le_of_lt (div_pos (by norm_num) he)
    linarith
  have H2 : 24 < |h t| * e := by
    have : 24/e < |h t| := by linarith
    have := (div_lt_iff₀ he).mp this
    linarith
  have hp : 0 < |h t| := lt_of_lt_of_le zero_lt_one H1
  have hn : |8*sin t^4 + 16*h t*sin t*cos t| ≤ 8 + 16*|h t| := by
    calc
      _ ≤ |8*sin t^4| + |16*h t*sin t*cos t| := abs_add_le _ _
      _ ≤ 8 + 16*|h t| := by
        calc
          _ = 8 * |sin t| ^ 4 + 16 * |h t| * |sin t| * |cos t| := by norm_num [abs_mul,abs_pow]
          _ ≤ 8 * 1^4 + 16 * |h t| * 1 * 1 := by gcongr <;> first | exact abs_sin_le_one _ | exact abs_cos_le_one _
          _ = _ := by ring
  have ha : 0 < a t := by unfold a; positivity
  rw [Real.dist_eq, sub_zero, f, abs_div, abs_of_pos ha]
  apply (div_lt_iff₀ ha).2
  have H4 : 8 + 16*|h t| < e*a t := by
    unfold a
    nlinarith [sq_abs (h t)]
  exact lt_of_le_of_lt hn H4
end
end Osc
open Osc
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480136.main) := by
  intro claim
  have top : Tendsto f atTop (𝓝 0) := Metric.tendsto_nhds.mpr (fun e he => eventually_atTop.mpr ⟨2+24/e, fun t ht => small he t (ht.trans (le_abs_self _))⟩)
  have bot : Tendsto f atBot (𝓝 0) := Metric.tendsto_nhds.mpr (fun e he => eventually_atBot.mpr ⟨-(2+24/e), fun t ht => small he t (by have := neg_le_abs t; linarith)⟩)
  have reg : ContDiff ℝ 2 x := by unfold x a h; fun_prop
  obtain ⟨A,φ,B,ψ,_,hb⟩ := claim 1 one_pos f x bot top reg (by simpa using ode)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hb 1 one_pos)
  obtain ⟨n,hn⟩ := exists_nat_gt (max M (|B|+1))
  let t : ℝ := π/2 + n*(2*π)
  have hn' : (n:ℝ) ≤ t := by
    dsimp [t]
    nlinarith [pi_gt_three, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ 2*π-1 by linarith [pi_gt_three])]
  have hs : sin t = 1 := by simp [t,Real.sin_add_nat_mul_two_pi]
  have hc : cos t = 0 := by simp [t,Real.cos_add_nat_mul_two_pi]
  have H := hM t (le_trans ((le_max_left ..).trans hn.le) hn')
  simp [Real.dist_eq,x,a,h,hs,hc] at H
  have hh := le_abs_self (1+t^2-B*sin (t+ψ))
  have bound : B*sin (t+ψ) ≤ |B| := by
    calc
      _ ≤ |B*sin (t+ψ)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (t+ψ)) (abs_nonneg B)
  have ht : |B|+1 < t := by
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right M (|B|+1)) hn) hn'
  nlinarith [abs_nonneg B,sq_nonneg (t-1)]
