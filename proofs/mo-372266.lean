import OMAStatements.S_mo_372266

/-! Certified quadrature for a finite Fourier light curve, with no pairwise harmonic expansion. -/

section
open Set intervalIntegral
open OMA.S_mo_372266
open scoped Interval
namespace FelixArc
noncomputable section

private def vel (u : ℝ) := Real.sqrt (1+u^2)
private def ratio (u : ℝ) := u / vel u
private def d1 {N : ℕ} (P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) :=
  ∑ k, -(A k * (freq P k)^2) * Real.sin (freq P k*t+φ k)
private def d2 {N : ℕ} (P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) :=
  ∑ k, -(A k * (freq P k)^3) * Real.cos (freq P k*t+φ k)

private lemma slope_ok {N : ℕ} (c P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (light c P A φ) (harmonicSlope P A φ t) t := by
  unfold light harmonicSlope
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro k _
  convert ((((hasDerivAt_id t).const_mul (freq P k)).add_const (φ k)).sin.const_mul (A k)) using 1 <;> first | rfl | (simp; ring)
private lemma d1_ok {N : ℕ} (P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (harmonicSlope P A φ) (d1 P A φ t) t := by
  unfold harmonicSlope d1
  apply HasDerivAt.fun_sum
  intro k _
  convert ((((hasDerivAt_id t).const_mul (freq P k)).add_const (φ k)).cos.const_mul (A k*freq P k)) using 1 <;> first | rfl | (simp; ring)
private lemma d2_ok {N : ℕ} (P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) :
    HasDerivAt (d1 P A φ) (d2 P A φ t) t := by
  unfold d1 d2
  apply HasDerivAt.fun_sum
  intro k _
  convert ((((hasDerivAt_id t).const_mul (freq P k)).add_const (φ k)).sin.const_mul (-(A k*(freq P k)^2))) using 1 <;> first | rfl | (simp; ring)

private lemma velpos (u : ℝ) : 0 < vel u := by unfold vel; positivity
private lemma velsq (u : ℝ) : (vel u)^2 = 1+u^2 := Real.sq_sqrt (by positivity)
private lemma vel_ok (u : ℝ) : HasDerivAt vel (ratio u) u := by
  have h := ((hasDerivAt_pow 2 u).const_add 1).sqrt (show (1+u^2:ℝ) ≠ 0 by positivity)
  unfold vel ratio
  convert h using 1; simp [vel]; ring
private lemma ratio_ok (u : ℝ) : HasDerivAt ratio (1 / (vel u)^3) u := by
  have h := (hasDerivAt_id u).fun_div (vel_ok u) (velpos u).ne'
  change HasDerivAt (fun x => x / vel x) _ _
  have he : 1 / vel u ^ 3 = (1 * vel u - id u * ratio u) / vel u ^ 2 := by
    simp only [id_eq, one_mul, ratio]
    field_simp [(velpos u).ne']
    nlinarith [velsq u]
  rw [he]
  exact h

private lemma upper1 {N : ℕ} (P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) :
    |d1 P A φ t| ≤ size P A 2 := by
  unfold d1 size
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro k _
  simp only [abs_mul, abs_neg, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
private lemma upper2 {N : ℕ} (P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) :
    |d2 P A φ t| ≤ size P A 3 := by
  unfold d2 size
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro k _
  simp only [abs_mul,abs_neg, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

private theorem vbound {N : ℕ} (P : ℝ) (A φ : Fin N → ℝ) (t : ℝ) :
    |(1/vel (harmonicSlope P A φ t)^3) * d1 P A φ t * d1 P A φ t + ratio (harmonicSlope P A φ t) * d2 P A φ t| ≤
      size P A 2 ^ 2 + size P A 3 := by
  let u := harmonicSlope P A φ t
  have hv := velpos u
  have hsq := velsq u
  have hv1 : 1 ≤ vel u := by nlinarith [sq_nonneg u]
  have huv : |u| ≤ vel u := by nlinarith [sq_abs u, abs_nonneg u]
  have hr : |ratio u| ≤ 1 := by simp only [ratio,abs_div,abs_of_pos hv]; exact (div_le_one hv).2 huv
  have hc : |1/vel u^3| ≤ 1 := by
    rw [abs_of_pos (by positivity),div_le_one (by positivity)]
    exact one_le_pow₀ hv1
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, abs_mul, mul_assoc, ← sq]
    exact (mul_le_of_le_one_left (by positivity) hc).trans (pow_le_pow_left₀ (abs_nonneg _) (upper1 P A φ t) 2)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans (upper2 P A φ t)

theorem complete : type_of% @OMA.S_mo_372266.main := by
  intro N c P _ A φ m hm
  dsimp only
  let u := harmonicSlope P A φ
  let v := fun x => vel (u x)
  let w := fun x => ratio (u x) * d1 P A φ x
  have hvel (x : ℝ) : HasDerivAt v (w x) x := (vel_ok _).comp x (d1_ok P A φ x)
  have hw (x : ℝ) := (((ratio_ok _).comp x (d1_ok P A φ x)).mul (d2_ok P A φ x))
  have hdv : deriv v = w := funext fun x => (hvel x).deriv
  have hc : ContDiff ℝ 2 v := by
    dsimp [v,vel,u,harmonicSlope]
    apply ContDiff.sqrt
    · fun_prop
    · intro x; dsimp; positivity
  have hpos : 0 ≤ size P A 2 ^ 2 + size P A 3 := by unfold size; positivity
  have hbd (x : ℝ) : |iteratedDerivWithin 2 v [[(0:ℝ),1]] x| ≤ size P A 2 ^ 2 + size P A 3 := by
    by_cases hx : x ∈ [[(0:ℝ),1]]
    · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num : (0:ℝ) ≠ 1)) hc.contDiffAt hx,
          iteratedDeriv_succ, iteratedDeriv_one, hdv]
      exact (hw x).deriv ▸ vbound P A φ x
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure (by simpa [(isClosed_Icc (α := ℝ)).closure_eq, uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using hx)]
      simpa using hpos
  have herr := trapezoidal_error_le_of_c2 hc.contDiffOn hbd hm
  have hlight : deriv (light c P A φ) = harmonicSlope P A φ := funext fun t => (slope_ok c P A φ t).deriv
  rw [hlight]
  simpa [trapezoidal_error, v, u, vel] using herr
end
end FelixArc
end

theorem OMA.solution : type_of% @OMA.S_mo_372266.main := FelixArc.complete
