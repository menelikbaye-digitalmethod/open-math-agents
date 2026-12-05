import OMAStatements.S_mo_292489
import Mathlib
open Real MeasureTheory OMA.S_mo_292489

theorem OMA.solution : type_of% @OMA.S_mo_292489.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C
    constructor
    · intro h x
      obtain ⟨K,hK,ht⟩ := h x
      obtain ⟨b,hb⟩ := hK.bddAbove
      by_contra hn
      have hh := hb (ht ((b+1)/deriv C x))
      rw [div_mul_cancel₀ _ hn] at hh
      linarith
    · intro h x
      exact ⟨{0}, isCompact_singleton, by simp [h]⟩
  · intro T H _ hp hs hn
    let g := fun u : ℝ => exp (-(u^2 / 2))
    have hg : Continuous g := by dsimp [g]; fun_prop
    have hd (x : ℝ) := (hs.differentiable (by norm_num) x).hasDerivAt
    have he (x : ℝ) : coeff (fun y => H y ^ 2 / 2) (fun y => -H y) x = g (H x) * deriv H x := by
      have d : deriv (fun y => H y ^ 2 / 2) x = _ := ((hd x).pow 2 |>.div_const 2).deriv
      unfold coeff g
      rw [d]
      dsimp
      field_simp [hn x] <;> ring
    simp_rw [he]
    let P := fun u : ℝ => ∫ z in 0..u, g z
    have hP (u : ℝ) : HasDerivAt P (g u) u := hg.integral_hasStrictDerivAt 0 u |>.hasDerivAt
    have hc := (hg.comp hs.continuous).mul (hs.continuous_deriv (by norm_num))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P ∘ H) (fun x _ => (hP _).comp x (hd x)) (hc.intervalIntegrable _ _)]
    simp [show H T = H 0 by simpa using hp 0]
  · let C := fun x => exp (-sin x) / (2 + cos x)
    have hn (x : ℝ) : 0 < 2 + cos x := by linarith [neg_one_le_cos x]
    refine ⟨sin, C, sin_periodic, ?_, contDiff_sin, ?_, ?_, ?_⟩
    · intro x; simp [C, sin_add_two_pi, cos_add_two_pi]
    · dsimp [C]; fun_prop (disch := intro x; exact (hn x).ne')
    · intro x; exact (div_pos (exp_pos _) (hn _)).ne'
    · have he (x : ℝ) : coeff sin C x = -(2 * cos x + cos x ^ 2) := by
        unfold coeff C
        rw [Real.deriv_sin]
        field_simp [exp_ne_zero, (hn x).ne'] <;> ring
      simp_rw [he]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_add, intervalIntegral.integral_const_mul, integral_cos]
      · simp only [sin_two_pi, sin_zero, sub_self, mul_zero, zero_add, neg_ne_zero]
        apply ne_of_gt
        apply intervalIntegral.integral_pos (by positivity) (by fun_prop) (fun x _ => sq_nonneg _)
        exact ⟨0, ⟨le_rfl, by positivity⟩, by simp⟩
      all_goals apply Continuous.intervalIntegrable <;> fun_prop
  · intro f c hp hs hc
    have hd (x : ℝ) := (hs.differentiable (by norm_num) x).hasDerivAt
    have h (x : ℝ) : HasDerivAt (fun y => exp (-f y) / c) (coeff f (fun _ => c) x) x := by
      simpa [coeff, Function.comp_def] using (hd x).neg.exp.div_const c
    have hg : Continuous (coeff f (fun _ => c)) := by
      unfold coeff
      have h1 := hs.continuous_deriv (by norm_num)
      have h2 := hs.continuous
      fun_prop (disch := intro x; exact hc)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hg.intervalIntegrable _ _)]
    simp [show f (2 * π) = f 0 by simpa using hp 0]
