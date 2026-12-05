import OMAStatements.S_mo_129248
import Mathlib

/-!
Proof of mo-129248. Take `w` a smooth bump with center `3`, equal to `1` on `[2, 4]` and supported
in `(1, 5)`, as a Schwartz map. It is nonnegative and not completely monotone (it increases on
`(1, 3)`). The integrand `g(x) = x₀² w(‖x‖²/2)` is continuous, nonnegative, compactly supported, and
positive at `x = a e₀` for a point `a ∈ [3/2, 31/10]` with `|cos (t a)| < 1`; hence
`∫ g (1 ∓ cos (t x₀)) > 0`, which gives the strict inequality.
-/

namespace OMA.P_mo_129248

open MeasureTheory

noncomputable def b : ContDiffBump (3 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def w : SchwartzMap ℝ ℝ :=
  (b.hasCompactSupport).toSchwartzMap (b.contDiff (n := ⊤))

theorem w_apply (s : ℝ) : w s = b s := rfl

theorem b_zero (s : ℝ) (h : 2 ≤ |s - 3|) : b s = 0 :=
  b.zero_of_le_dist (by rw [Real.dist_eq]; exact h)

theorem b_pos (s : ℝ) (h : |s - 3| < 2) : 0 < b s :=
  b.pos_of_mem_ball (by rw [Metric.mem_ball, Real.dist_eq]; exact h)

/-- a point where the cosine is not `±1` -/
theorem exists_a (t : ℝ) (ht : 0 < t) :
    ∃ a : ℝ, 3 / 2 ≤ a ∧ a ≤ 31 / 10 ∧ Real.cos (t * a) ^ 2 < 1 := by
  by_cases h2 : t ≤ 2
  · refine ⟨3 / 2, by norm_num, by norm_num, ?_⟩
    have hs : 0 < Real.sin (t * (3 / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_gt_three])
    nlinarith [Real.sin_sq_add_cos_sq (t * (3 / 2))]
  · push Not at h2
    set k : ℤ := ⌈3 / 2 * t / Real.pi - 1 / 2⌉ with hk
    have hpi := Real.pi_pos
    have hk1 : 3 / 2 * t / Real.pi - 1 / 2 ≤ k := Int.le_ceil _
    have hk2 : (k : ℝ) < 3 / 2 * t / Real.pi - 1 / 2 + 1 := Int.ceil_lt_add_one _
    refine ⟨(k + 1 / 2) * Real.pi / t, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ ht]
      have := mul_le_mul_of_nonneg_right hk1 hpi.le
      rw [sub_mul, div_mul_cancel₀ _ hpi.ne'] at this
      nlinarith
    · rw [div_le_iff₀ ht]
      have := mul_lt_mul_of_pos_right hk2 hpi
      rw [add_mul, sub_mul, div_mul_cancel₀ _ hpi.ne'] at this
      nlinarith [Real.pi_lt_d2]
    · have : Real.cos (t * ((k + 1 / 2) * Real.pi / t)) = 0 := by
        rw [Real.cos_eq_zero_iff]
        exact ⟨k, by field_simp⟩
      rw [this]; norm_num

end OMA.P_mo_129248

open MeasureTheory OMA.P_mo_129248 in
theorem OMA.solution : type_of% @OMA.S_mo_129248.main := by
  refine ⟨w, fun s => by rw [w_apply]; exact b.nonneg, ?_, ?_⟩
  · intro h
    have h1 : b 1 = 0 := b_zero 1 (by norm_num [abs_of_neg])
    have h3 : b 3 = 1 := b.one_of_mem_closedBall (by simp [b])
    obtain ⟨s, hs, hd⟩ := exists_deriv_eq_slope (fun s => b s) (by norm_num : (1 : ℝ) < 3)
      b.continuous.continuousOn (fun x _ => (b.contDiff (n := 1)).differentiable one_ne_zero x |>.differentiableWithinAt)
    have := h 1 s (by linarith [hs.1])
    rw [iteratedDeriv_one] at this
    have hw : (⇑w) = fun s => b s := rfl
    rw [hw, hd, h1, h3] at this
    norm_num at this
  · intro n t ht
    set g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x => (x 0) ^ 2 * w (‖x‖ ^ 2 / 2) with hg
    have gcont : Continuous g := by
      simp only [hg, w_apply]
      have := b.continuous
      fun_prop
    have gsupp : HasCompactSupport g := by
      apply HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 4)
      intro x hx
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      simp only [hg, w_apply]
      rw [b_zero _ (by rw [abs_of_nonneg (by nlinarith)]; nlinarith), mul_zero]
    have gnn : ∀ x, 0 ≤ g x := fun x => by
      simp only [hg, w_apply]; exact mul_nonneg (sq_nonneg _) b.nonneg
    obtain ⟨a, ha1, ha2, hcos⟩ := exists_a t ht
    set p : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 a with hp
    have hp0 : p 0 = a := by simp [hp]
    have hpn : ‖p‖ = a := by
      rw [hp, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have gp : 0 < g p := by
      simp only [hg, w_apply, hp0, hpn]
      exact mul_pos (by positivity) (b_pos _ (by rw [abs_lt]; constructor <;> nlinarith))
    have hcc : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) => Real.cos (t * x 0) := by
      fun_prop
    have i1 : Integrable g := gcont.integrable_of_hasCompactSupport gsupp
    have i2 : Integrable fun x => g x * Real.cos (t * x 0) :=
      (gcont.mul hcc).integrable_of_hasCompactSupport (gsupp.mul_right)
    have pos1 : 0 < ∫ x, g x * (1 - Real.cos (t * x 0)) := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p)
        (gcont.mul (continuous_const.sub hcc)) gsupp.mul_right
        (fun x => mul_nonneg (gnn x) (by linarith [Real.cos_le_one (t * x 0)])) ?_
      simp only [hp0]
      have : Real.cos (t * a) < 1 := by nlinarith [Real.neg_one_le_cos (t * a)]
      exact (mul_pos gp (by linarith)).ne'
    have pos2 : 0 < ∫ x, g x * (1 + Real.cos (t * x 0)) := by
      refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p)
        (gcont.mul (continuous_const.add hcc)) gsupp.mul_right
        (fun x => mul_nonneg (gnn x) (by linarith [Real.neg_one_le_cos (t * x 0)])) ?_
      simp only [hp0]
      have : -1 < Real.cos (t * a) := by nlinarith [Real.cos_le_one (t * a)]
      exact (mul_pos gp (by linarith)).ne'
    have e1 : ∫ x, g x * (1 - Real.cos (t * x 0)) = (∫ x, g x) - ∫ x, g x * Real.cos (t * x 0) := by
      rw [← integral_sub i1 i2]; congr 1; funext x; ring
    have e2 : ∫ x, g x * (1 + Real.cos (t * x 0)) = (∫ x, g x) + ∫ x, g x * Real.cos (t * x 0) := by
      rw [← integral_add i1 i2]; congr 1; funext x; ring
    show |∫ x, g x * Real.cos (t * x 0)| < ∫ x, g x
    rw [abs_lt]
    constructor <;> linarith
