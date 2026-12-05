import OMAStatements.S_mo_209478
import Mathlib
open scoped Topology
open Filter OMA.S_mo_209478

theorem OMA.solution : type_of% @OMA.S_mo_209478.main := by
  constructor
  · intro d hd
    have ha : a 0 ≠ 0 := by
      have h := Real.log_neg (show (0:ℝ) < 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
      simp only [a, add_zero, sub_zero]; linarith
    have hb : b 0 = 0 := by simp [b]
    have ca : ContinuousAt a 0 := by unfold a; fun_prop (disch := norm_num)
    have cb : ContinuousAt b 0 := by unfold b; fun_prop (disch := norm_num)
    have hh : ∀ᶠ e in 𝓝 (0:ℝ), (b e)^2 < (a e)^2 ∧ 1-d < (a e)^2 / ((a e)^2 + (b e)^2) := by
      apply Filter.Eventually.and
      · apply ContinuousAt.eventually_lt (f := fun e => (b e)^2) (g := fun e => (a e)^2) (by fun_prop) (by fun_prop)
        simpa [hb] using sq_pos_of_ne_zero ha
      · apply ContinuousAt.eventually_lt (f := fun _ => 1-d) (g := fun e => (a e)^2 / ((a e)^2 + (b e)^2)) continuousAt_const
        · fun_prop (disch := simp [hb, ha])
        · simpa [hb, ha] using (show 1-d < 1 by linarith)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hh
    let e : ℝ := min (r/2) (1/4)
    have hep : 0 < e := lt_min (by positivity) (by norm_num)
    have heh : e < 1/2 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
    have he := hball (show dist e 0 < r by
      rw [Real.dist_eq, sub_zero, abs_of_pos hep]
      exact lt_of_le_of_lt (min_le_left ..) (by linarith))
    refine ⟨e, hep, heh, ?_, ?_, ?_, he.1, he.2, ?_⟩
    · intro θ; constructor
      · by_cases h : θ = 0 <;> simp [Fintype.sum_bool, p, h] <;> ring
      · intro x; unfold p; split <;> linarith
    · norm_num [Fintype.sum_bool,s]
    · norm_num [Fintype.sum_bool,s]
    · intro R
      let M := |R|+1
      have hM : 0 < M := by dsimp [M]; positivity
      have hne := hM.ne'
      have hlog : Real.log (1/2-e) < Real.log (1/2+e) := Real.log_lt_log (by linarith) (by linarith)
      have hle := hlog.le
      have hnle := not_le.mpr hlog
      refine ⟨M, hM, ?_, ?_, ?_, ?_⟩
      · intro x j; cases x <;> cases j <;> simp [L,p,grid,cut,a,b,s,hne] <;> ring
      · simp [Fintype.sum_bool,L,p,grid,hne,a,b]; ring
      · intro x
        cases x <;> simp [Maximizes,par,mle,approxMLE,grid,cut,L,p,hne,hle,hnle] <;> aesop
      · change R < |0 - M|
        rw [zero_sub, abs_neg, abs_of_pos hM]
        dsimp [M]; linarith [le_abs_self R]
  · intro X _ P ell g T t hnorm hp hP hg hs hroot hmean I A C hI hA
    let D := fun x => deriv (fun u => P u x) t
    have hn : ∑ x, D x = 0 := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => (hP x).hasDerivAt)
      simp only [hnorm] at h
      exact h.unique (hasDerivAt_const t (1:ℝ))
    have hm : ∑ x, D x * T x = deriv g t := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => (hP x).hasDerivAt.mul_const (T x))
      exact (h.congr_of_eventuallyEq (Filter.EventuallyEq.symm hmean)).unique hg.hasDerivAt
    have hroot' : ∑ x, (D x * deriv (ell x) (g t) + P t x * (deriv (deriv (ell x)) (g t) * deriv g t)) = 0 := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => (hP x).hasDerivAt.mul ((hs x).hasDerivAt.comp t hg.hasDerivAt))
      exact (h.congr_of_eventuallyEq (Filter.EventuallyEq.symm hroot)).unique (hasDerivAt_const t (0:ℝ))
    have hca : deriv g t = C / A := by
      rw [Finset.sum_add_distrib] at hroot'
      simp_rw [← mul_assoc, ← Finset.sum_mul] at hroot'
      apply (eq_div_iff hA).2
      change deriv g t * (-(∑ x, P t x * deriv (deriv (ell x)) (g t))) = ∑ x, D x * deriv (ell x) (g t)
      linarith only [hroot']
    refine ⟨hca, ?_⟩
    have hc : ∑ x, D x * (T x - g t) = deriv g t := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hn, hm, zero_mul, sub_zero]
    let V := ∑ x, P t x * (T x - g t)^2
    let k := deriv g t / I
    have hnq : 0 ≤ ∑ x, P t x * ((T x - g t) - k * D x / P t x)^2 := Finset.sum_nonneg fun x _ => mul_nonneg (hp x).le (sq_nonneg _)
    have hcalc : (∑ x, P t x * ((T x - g t) - k * D x / P t x)^2) = V - 2*k*deriv g t + k^2*I := by
      rw [← hc]
      change _ = (∑ x, P t x * (T x - g t)^2) - 2*k*(∑ x, D x * (T x-g t)) + k^2*(∑ x, D x ^ 2 / P t x)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      field_simp [(hp x).ne']
      ring
    rw [hcalc] at hnq
    have hz : V - 2*k*deriv g t + k^2*I = V - C^2 / (A^2*I) := by
      dsimp only [k]; rw [hca]; field_simp [hI.ne', hA]; ring
    rw [hz] at hnq
    exact sub_nonneg.mp hnq
