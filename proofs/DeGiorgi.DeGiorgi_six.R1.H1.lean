import OMAReductions.R_DeGiorgi_DeGiorgi_six_R1

-- Step DeGiorgi.DeGiorgi_six.R1.H1: hypothesis H1 of reduction DeGiorgi.DeGiorgi_six.R1
-- Maximum principle for bounded entire solutions of the Allen-Cahn equation in dimension 6.
-- Proof: if u x0 > 1, the penalised function u - eps * |x|^2 attains a global maximum at some x1,
-- where every pure second derivative of u is at most 2 * eps, so the Laplacian is at most 12 * eps,
-- while the equation forces it to be at least u x0 - 1. The lower bound follows by applying this to -u.

namespace OMA.DG6H1

open Filter Topology InnerProductSpace
open scoped Laplacian

/-- One-dimensional second derivative test with a quadratic penalty. -/
lemma second_le_of_localMax {h h' : ℝ → ℝ} {c eps a b : ℝ}
    (hh : ∀ t, HasDerivAt h (h' t) t) (hh' : HasDerivAt h' c 0)
    (hmax : IsLocalMax (fun t : ℝ => h t - eps * (a + b * t + t ^ 2)) 0) : c ≤ 2 * eps := by
  by_contra hc
  push Not at hc
  set k : ℝ → ℝ := fun t : ℝ => h t - eps * (a + b * t + t ^ 2) with hk
  have hk1 : ∀ t, HasDerivAt k (h' t - eps * (b + 2 * t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => a + b * t + t ^ 2) (b + 2 * t) t := by
      have h2 := ((hasDerivAt_id t).const_mul b).const_add a
      have h3 := (hasDerivAt_pow 2 t)
      have h4 := h2.add h3
      convert h4 using 1
      all_goals first | rfl | (simp; done) | (norm_num; done) | (simp; ring) | ring
    exact (hh t).sub (h1.const_mul eps)
  have hdk : deriv k = fun t => h' t - eps * (b + 2 * t) := funext fun t => (hk1 t).deriv
  have hk2 : HasDerivAt (fun t : ℝ => h' t - eps * (b + 2 * t)) (c - eps * 2) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => b + 2 * t) 2 0 := by
      have h2 := ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add b
      convert h2 using 1
      all_goals first | rfl | (simp; done) | (norm_num; done) | (simp; ring) | ring
    exact hh'.sub (h1.const_mul eps)
  have hdd : deriv (deriv k) 0 = c - eps * 2 := by
    rw [hdk]
    exact hk2.deriv
  have hd0 : deriv k 0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin k 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd]; linarith) hd0 (hk1 0).continuousAt
  have hconst : k =ᶠ[𝓝 0] fun _ => k 0 := by
    filter_upwards [hmax, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have h0 : deriv (deriv k) 0 = 0 := by
    have h1 := hconst.deriv.deriv_eq
    rw [h1]
    simp
  rw [hdd] at h0
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma line_hasDeriv {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  exact (hd _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const v).const_add x))

lemma line_hasDeriv2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v) v)
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v v) t := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hd : Differentiable ℝ (fderiv ℝ f) := h1.differentiable (by norm_num)
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • v))
      (fderiv ℝ (fderiv ℝ f) (x + t • v) v) t :=
    (hd _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const v).const_add x))
  have h3 := h2.clm_apply (hasDerivAt_const t v)
  simpa using h3

/-- At a global maximum of the penalised function, pure second derivatives are small. -/
lemma second_le_of_max {f : E → ℝ} (hf : ContDiff ℝ 2 f) {eps : ℝ} {x1 v : E} (hv : ‖v‖ = 1)
    (hmax : ∀ y, f y - eps * ‖y‖ ^ 2 ≤ f x1 - eps * ‖x1‖ ^ 2) :
    iteratedFDeriv ℝ 2 f x1 ![v, v] ≤ 2 * eps := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hh := line_hasDeriv hf x1 v
  have hh' := line_hasDeriv2 hf x1 v 0
  simp only [zero_smul, add_zero] at hh'
  refine second_le_of_localMax (a := ‖x1‖ ^ 2) (b := 2 * inner ℝ x1 v) hh hh' ?_
  refine Filter.Eventually.of_forall fun t => ?_
  have hn : ‖x1 + t • v‖ ^ 2 = ‖x1‖ ^ 2 + 2 * inner ℝ x1 v * t + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have h1 := hmax (x1 + t • v)
  simp only [zero_smul, add_zero, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    mul_zero]
  rw [hn] at h1
  linarith

abbrev E6 := EuclideanSpace ℝ (Fin 6)

lemma le_one (u : E6 → ℝ) (hu : DeGiorgi.IsBoundedSolution u) (x0 : E6) : u x0 ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨C, hC⟩ := hu.bounded
  set d : ℝ := u x0 - 1 with hd
  have hdpos : 0 < d := by linarith
  set N : ℝ := ‖x0‖ ^ 2 + 1 with hN
  have hNpos : 1 ≤ N := by have := sq_nonneg ‖x0‖; linarith
  set eps : ℝ := d / (32 * N) with heps
  have hepspos : 0 < eps := by positivity
  have hepsN : eps * N * 32 = d := by rw [heps]; field_simp
  have hcont : Continuous fun x : E6 => u x - eps * ‖x‖ ^ 2 :=
    hu.regular.continuous.sub (continuous_const.mul (continuous_norm.pow 2))
  have hlim : Tendsto (fun x : E6 => u x - eps * ‖x‖ ^ 2) (cocompact E6) atBot := by
    have h1 : Tendsto (fun x : E6 => ‖x‖ ^ 2) (cocompact E6) atTop :=
      (tendsto_pow_atTop (two_ne_zero)).comp tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun x : E6 => eps * ‖x‖ ^ 2) (cocompact E6) atTop :=
      h1.const_mul_atTop hepspos
    have h3 : Tendsto (fun x : E6 => C + -(eps * ‖x‖ ^ 2)) (cocompact E6) atBot :=
      tendsto_atBot_add_const_left _ C (tendsto_neg_atTop_atBot.comp h2)
    refine tendsto_atBot_mono (fun x => ?_) h3
    have := (le_abs_self _).trans (hC x)
    linarith
  obtain ⟨x1, hx1⟩ := hcont.exists_forall_ge hlim
  have hx0 := hx1 x0
  have hN2 : eps * ‖x0‖ ^ 2 ≤ eps * N := by
    apply mul_le_mul_of_nonneg_left _ hepspos.le
    rw [hN]; linarith
  have hx1n : 0 ≤ eps * ‖x1‖ ^ 2 := by positivity
  have hw : 1 + d / 2 ≤ u x1 := by nlinarith
  have hsec : ∀ i : Fin 6, iteratedFDeriv ℝ 2 u x1
      ![EuclideanSpace.basisFun (Fin 6) ℝ i, EuclideanSpace.basisFun (Fin 6) ℝ i] ≤ 2 * eps := by
    intro i
    exact second_le_of_max hu.regular ((EuclideanSpace.basisFun (Fin 6) ℝ).orthonormal.1 i) hx1
  have hL := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 6) ℝ)) x1
  have hsum : Δ u x1 ≤ 12 * eps := by
    rw [hL]
    calc _ ≤ ∑ _i : Fin 6, 2 * eps := Finset.sum_le_sum fun i _ => hsec i
      _ = 12 * eps := by simp; ring
  have hsol := hu.solution x1
  have hNe : eps ≤ eps * N := by nlinarith
  have hcube : d ≤ (u x1) ^ 3 - u x1 := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ u x1 - 1 - d / 2) (by linarith : (0:ℝ) ≤ u x1)) (by linarith : (0:ℝ) ≤ u x1 + 1), mul_nonneg hdpos.le (by linarith : (0:ℝ) ≤ u x1 - 1), mul_nonneg hdpos.le (mul_nonneg (by linarith : (0:ℝ) ≤ u x1 - 1) (by linarith : (0:ℝ) ≤ u x1 - 1))]
  linarith

lemma neg_solution (u : E6 → ℝ) (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-u) := by
  refine ⟨hu.regular.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun y => by simpa using hC y⟩
  · intro y
    have h2 := hu.solution y
    rw [laplacian_neg]
    simp only [Pi.neg_apply]
    linear_combination (-1 : ℝ) * h2

end OMA.DG6H1

theorem OMA.solution : OMA.R_DeGiorgi_DeGiorgi_six_R1.H1 := by
  intro u hu x
  rw [abs_le]
  refine ⟨?_, OMA.DG6H1.le_one u hu x⟩
  have h := OMA.DG6H1.le_one (-u) (OMA.DG6H1.neg_solution u hu) x
  simp only [Pi.neg_apply] at h
  linarith
