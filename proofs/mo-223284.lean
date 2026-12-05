import OMAStatements.S_mo_223284
import Mathlib
open Set Filter Topology Metric
private noncomputable def term (f : ℂ → ℂ) (n : ℕ) (w : ℂ) := iteratedDeriv n f w / (n.factorial : ℂ)^2
private lemma bounds {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) : ∃ r > 0, ball z r ⊆ U ∧ ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, w ∈ ball z r → ‖term f n w‖ ≤ u n := by
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp ho z hz
  let r := s / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have h2 : closedBall z (2*r) ⊆ U := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hsub
  obtain ⟨C,hC⟩ := (isCompact_closedBall z (2*r)).exists_bound_of_continuousOn (hf.continuousOn.mono h2)
  refine ⟨r, hr, (ball_subset_ball (by dsimp [r]; linarith)).trans hsub, fun n => C * ((r⁻¹)^n / n.factorial), (Real.summable_pow_div_factorial _).mul_left _, ?_⟩
  intro n w hw
  have hin : closedBall w r ⊆ closedBall z (2*r) := by
    intro y hy
    exact (dist_triangle y w z).trans (by have := mem_closedBall.mp hy; have := mem_ball.mp hw; linarith)
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr ((hf.mono ((closure_ball_subset_closedBall.trans hin).trans h2)).diffContOnCl) (fun y hy => hC y (hin (sphere_subset_closedBall hy)))
  simp only [term, norm_div, norm_pow, Complex.norm_natCast, inv_pow]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right he (sq_nonneg _)
    _ = _ := by field_simp <;> ring
private lemma smooth' {U : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n f) U := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv ho
private lemma summ {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) : Summable (fun n => term f n z) := by
  obtain ⟨r,hr,_,u,hu,h⟩ := bounds ho hz hf
  exact Summable.of_norm_bounded hu (fun n => h n z (mem_ball_self hr))
theorem OMA.solution : type_of% @OMA.S_mo_223284.main := by
  refine ⟨fun f w => ∑' n, term f n w, ?_, ?_, ?_, ?_⟩
  · intro U ho f hf z hz
    obtain ⟨r,hr,hsub,u,hu,h⟩ := bounds ho hz hf
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableOn.differentiableAt (s := ball z r) _ (ball_mem_nhds z hr)
    exact Complex.differentiableOn_tsum_of_summable_norm hu (fun n => ((smooth' ho hf n).mono hsub).div_const _) isOpen_ball h
  · intro f g z h
    exact tsum_congr (fun n => by simp only [term, h.iteratedDeriv_eq])
  · intro U ho f g hf hg a z hz
    have he (n : ℕ) : EqOn (iteratedDeriv n (fun w => a * f w + g w)) (fun w => a * iteratedDeriv n f w + iteratedDeriv n g w) U := by
      induction n with
      | zero => intro w hw; simp
      | succ n ih =>
        intro w hw
        simp only [iteratedDeriv_succ]
        rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hw)).deriv_eq]
        exact (((smooth' ho hf n w hw).differentiableAt (ho.mem_nhds hw)).hasDerivAt.const_mul a |>.add (((smooth' ho hg n w hw).differentiableAt (ho.mem_nhds hw)).hasDerivAt)).deriv
    rw [← tsum_mul_left, ← ( (summ ho hz hf).mul_left a).tsum_add (summ ho hz hg)]
    exact tsum_congr (fun n => by simp only [term, he n hz]; ring)
  · intro k
    refine ⟨fun w => w^(k+1), fun _ => 0, by fun_prop, by fun_prop, ?_, ?_⟩
    · intro j hj
      simp [iteratedDeriv_pow, iteratedDeriv_const, show k+1-j ≠ 0 by omega]
    · have hzero (n : ℕ) : term (fun _ => 0) n 0 = 0 := by simp [term, iteratedDeriv_const]
      simp only [hzero, tsum_zero]
      rw [tsum_eq_single (k+1)]
      · simp [term, iteratedDeriv_pow, Nat.descFactorial_self, Nat.factorial_ne_zero]
      · intro n hn
        rcases lt_or_gt_of_ne hn with h|h
        · simp [term, iteratedDeriv_pow, show k+1-n ≠ 0 by omega]
        · simp [term, iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr h]