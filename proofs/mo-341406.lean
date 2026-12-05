import OMAStatements.S_mo_341406

-- Problem: mo-341406 (statement written in this run, statements/mo-341406.lean)
-- Credit: @julianibarz

open Complex Set
open scoped ContDiff Topology

namespace BeltramiCounterexample

private noncomputable def transitionDerivative : ℝ → ℝ := deriv Real.smoothTransition

private lemma transitionDerivative_smooth : ContDiff ℝ ∞ transitionDerivative := by
  exact (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2

private lemma transitionDerivative_eq_zero {x : ℝ} (hx : x < 0) :
    transitionDerivative x = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact Real.smoothTransition.zero_of_nonpos (le_of_lt (show y < 0 from hy))

private lemma transition_hasDerivAt (x : ℝ) :
    HasDerivAt Real.smoothTransition (transitionDerivative x) x := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hs.differentiable (by simp) x).hasDerivAt

-- The two transition terms have disjoint supports in the vertical direction.
private noncomputable def velocity (z : ℂ) : ℝ :=
  -transitionDerivative (-z.im - 1) * z.re ^ 2 +
    transitionDerivative (z.im - 1) / 2 * z.re ^ 3

private noncomputable def coefficient (z : ℂ) : ℂ :=
  (1 + I * (velocity z : ℂ)) / (1 - I * (velocity z : ℂ))

private lemma denominator_ne_zero (a : ℝ) : 1 - I * (a : ℂ) ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  simp [Complex.mul_re] at hr

private lemma coefficient_smooth : ContDiff ℝ ∞ coefficient := by
  have hx : ContDiff ℝ ∞ Complex.re := reCLM.contDiff
  have hy : ContDiff ℝ ∞ Complex.im := imCLM.contDiff
  have ha : ContDiff ℝ ∞ velocity := by
    unfold velocity
    exact ((transitionDerivative_smooth.comp (hy.neg.sub contDiff_const)).neg.mul
      (hx.pow 2)).add (((transitionDerivative_smooth.comp (hy.sub contDiff_const)).div_const 2).mul
      (hx.pow 3))
  have hc : ContDiff ℝ ∞ (fun z => I * (velocity z : ℂ)) :=
    contDiff_const.mul (ofRealCLM.contDiff.comp ha)
  have h₁ : ContDiff ℝ ∞ (fun _ : ℂ => (1 : ℂ)) := contDiff_const
  have hu : ContDiff ℝ ∞ (fun r : ℝ => (1 + r ^ 2)⁻¹) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv (fun r => by positivity)
  have hv : ContDiff ℝ ∞ (fun z => (((1 + velocity z ^ 2)⁻¹ : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp (hu.comp ha)
  have he : coefficient = fun z => (1 + I * (velocity z : ℂ)) ^ 2 *
      (((1 + velocity z ^ 2)⁻¹ : ℝ) : ℂ) := by
    funext z
    simp only [coefficient, ofReal_inv, ofReal_add, ofReal_one, ofReal_pow]
    have hz : (1 : ℂ) + (velocity z : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (show (1 : ℝ) + velocity z ^ 2 ≠ 0 by positivity)
    field_simp [denominator_ne_zero, hz]
    linear_combination (1 + I * (velocity z : ℂ)) * (velocity z : ℂ) ^ 2 * I_sq
  rw [he]
  exact ((h₁.add hc).pow 2).mul hv

private lemma coefficient_norm (z : ℂ) : ‖coefficient z‖ ≤ 1 := by
  let a := velocity z
  have hs : normSq (1 + I * (a : ℂ)) = normSq (1 - I * (a : ℂ)) := by
    simp [normSq_apply, mul_re, mul_im]
  rw [normSq_eq_norm_sq, normSq_eq_norm_sq] at hs
  have hn : ‖1 + I * (a : ℂ)‖ = ‖1 - I * (a : ℂ)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  change ‖(1 + I * (a : ℂ)) / (1 - I * (a : ℂ))‖ ≤ 1
  rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr (denominator_ne_zero a))]

private lemma coefficient_ne_neg_one (z : ℂ) : coefficient z ≠ -1 := by
  intro h
  have h' := (div_eq_iff (denominator_ne_zero (velocity z))).mp h
  have hr := congrArg Complex.re h'
  norm_num [mul_re, sub_re, add_re] at hr

private def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

@[simp] private lemma point_re (x y : ℝ) : (point x y).re = x := by
  simp [point, mul_re]

@[simp] private lemma point_im (x y : ℝ) : (point x y).im = y := by
  simp [point, mul_im]

open OMA.S_mo_341406 in
private lemma transport {f : ℂ → ℂ} {z : ℂ}
    (hn : dz f z ≠ 0) (h : dzbar f z / dz f z = coefficient z) :
    fderiv ℝ f z I = (velocity z : ℂ) * fderiv ℝ f z 1 ∧ fderiv ℝ f z 1 ≠ 0 := by
  have he := (div_eq_iff hn).mp h
  unfold dz dzbar coefficient at he
  field_simp [denominator_ne_zero] at he
  have he' : I * (fderiv ℝ f z I - (velocity z : ℂ) * fderiv ℝ f z 1) = 0 := by
    linear_combination he / 2
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left I_ne_zero)
  refine ⟨ht, fun hz => hn ?_⟩
  simp [dz, ht, hz]

private lemma along_path {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    {x y : ℝ → ℝ} {x' y' s : ℝ}
    (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) :
    HasDerivAt (fun t => f (point (x t) (y t)))
      ((x' : ℂ) * fderiv ℝ f (point (x s) (y s)) 1 +
        (y' : ℂ) * fderiv ℝ f (point (x s) (y s)) I) s := by
  have hp : HasDerivAt (fun t => point (x t) (y t)) (point x' y') s :=
    hx.ofReal_comp.add (hy.ofReal_comp.mul_const I)
  apply ((hf _).hasFDerivAt.comp_hasDerivAt s hp).congr_deriv
  let D := fderiv ℝ f (point (x s) (y s))
  calc
    D (point x' y') = D (x' • (1 : ℂ) + y' • I) := by simp [point, real_smul]
    _ = _ := by
      rw [map_add, D.map_smul, D.map_smul]
      rfl

private lemma along_trajectory {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (ht : ∀ z, fderiv ℝ f z I = (velocity z : ℂ) * fderiv ℝ f z 1)
    {x : ℝ → ℝ} {s : ℝ}
    (hx : HasDerivAt x (-velocity (point (x s) s)) s) :
    HasDerivAt (fun t => f (point (x t) t)) 0 s := by
  apply (along_path hf hx (hasDerivAt_id s)).congr_deriv
  simp [ht]

private lemma eq_of_zero_derivative {g : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hg : ∀ y ∈ Icc a b, HasDerivAt g 0 y) : g a = g b := by
  apply (convex_Icc a b).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
  · exact fun y hy => (hg y hy).differentiableAt.differentiableWithinAt
  · intro y hy
    rw [(hg y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hab y hy)]
    ext
    simp
  · exact ⟨le_rfl, hab.le⟩
  · exact ⟨hab.le, le_rfl⟩

-- The two trajectories meet at height zero and horizontal coordinate 1 / t.
private noncomputable def below (t y : ℝ) : ℝ :=
  (t + Real.smoothTransition (-y - 1))⁻¹

private noncomputable def above (t y : ℝ) : ℝ :=
  (Real.sqrt (t ^ 2 + Real.smoothTransition (y - 1)))⁻¹

private lemma below_derivative {t y : ℝ} (ht : 0 < t) (hy : y ≤ 0) :
    HasDerivAt (below t) (-velocity (point (below t y) y)) y := by
  have hlin : HasDerivAt (fun s : ℝ => -s - 1) (-1) y :=
    (hasDerivAt_id y).neg.sub_const 1
  have hd := ((transition_hasDerivAt (-y - 1)).comp y hlin).const_add t
  have hn : t + Real.smoothTransition (-y - 1) ≠ 0 := by
    linarith [Real.smoothTransition.nonneg (-y - 1)]
  apply (hd.inv hn).congr_deriv
  have hz : transitionDerivative (y - 1) = 0 :=
    transitionDerivative_eq_zero (by linarith)
  simp [velocity, below, hz, div_eq_mul_inv, inv_pow]

private lemma above_derivative {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    HasDerivAt (above t) (-velocity (point (above t y) y)) y := by
  have hlin : HasDerivAt (fun s : ℝ => s - 1) 1 y :=
    (hasDerivAt_id y).sub_const 1
  have hd := ((transition_hasDerivAt (y - 1)).comp y hlin).const_add (t ^ 2)
  have hp : 0 < t ^ 2 + Real.smoothTransition (y - 1) :=
    add_pos_of_pos_of_nonneg (pow_pos ht _) (Real.smoothTransition.nonneg _)
  have hs := (Real.sqrt_pos.2 hp).ne'
  apply ((hd.sqrt hp.ne').inv hs).congr_deriv
  have hz : transitionDerivative (-y - 1) = 0 :=
    transitionDerivative_eq_zero (by linarith)
  simp only [Function.comp_apply, mul_one, velocity, point_re, point_im, hz, neg_zero, zero_mul,
    zero_add, above]
  field_simp

private lemma endpoint_eq {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (ht : ∀ z, fderiv ℝ f z I = (velocity z : ℂ) * fderiv ℝ f z 1)
    {t : ℝ} (htp : 0 < t) :
    f (point ((t + 1)⁻¹) (-2)) = f (point ((Real.sqrt (t ^ 2 + 1))⁻¹) 2) := by
  have hl : f (point (below t (-2)) (-2)) = f (point (below t 0) 0) :=
    eq_of_zero_derivative (by norm_num) (fun _ hy => along_trajectory hf ht
      (below_derivative htp hy.2))
  have hu : f (point (above t 0) 0) = f (point (above t 2) 2) :=
    eq_of_zero_derivative (by norm_num) (fun _ hy => along_trajectory hf ht
      (above_derivative htp hy.1))
  have hmid : below t 0 = above t 0 := by
    norm_num [below, above, Real.smoothTransition.zero_of_nonpos,
      Real.sqrt_sq_eq_abs, abs_of_pos htp]
  rw [hmid, hu] at hl
  have hleft : Real.smoothTransition (-(-2 : ℝ) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hright : Real.smoothTransition ((2 : ℝ) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  simpa [below, above, hleft, hright] using hl

-- The endpoint curves agree under f for t > 0 but have different speeds at t = 0.
private lemma horizontal_derivative_zero {f : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hte : ∀ z, fderiv ℝ f z I = (velocity z : ℂ) * fderiv ℝ f z 1) :
    fderiv ℝ f (point 1 (-2)) 1 = 0 := by
  have hleft : HasDerivAt (fun t : ℝ => f (point ((t + 1)⁻¹) (-2)))
      (-fderiv ℝ f (point 1 (-2)) 1) 0 := by
    have h : HasDerivAt (fun t : ℝ => (t + 1)⁻¹) (-1) 0 := by
      apply (((hasDerivAt_id (0 : ℝ)).add_const 1).inv (by norm_num)).congr_deriv
      norm_num
    simpa using along_path hf h (hasDerivAt_const (0 : ℝ) (-2 : ℝ))
  have hright : HasDerivAt (fun t : ℝ => f (point ((Real.sqrt (t ^ 2 + 1))⁻¹) 2)) 0 0 := by
    have hg : HasDerivAt (fun t : ℝ => t ^ 2 + 1) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const 1)
    have h : HasDerivAt (fun t : ℝ => (Real.sqrt (t ^ 2 + 1))⁻¹) 0 0 := by
      apply ((hg.sqrt (by norm_num)).inv (by norm_num)).congr_deriv
      simp
    simpa using along_path hf h (hasDerivAt_const (0 : ℝ) (2 : ℝ))
  have he : EqOn (fun t : ℝ => f (point ((t + 1)⁻¹) (-2)))
      (fun t : ℝ => f (point ((Real.sqrt (t ^ 2 + 1))⁻¹) 2)) (Ioi 0) :=
    fun _ ht => endpoint_eq hf hte ht
  have he0 : f (point (((0 : ℝ) + 1)⁻¹) (-2)) =
      f (point ((Real.sqrt ((0 : ℝ) ^ 2 + 1))⁻¹) 2) := by
    have : Filter.NeBot (𝓝[Ioi (0 : ℝ)] 0) := inferInstance
    exact tendsto_nhds_unique_of_eventuallyEq
      hleft.continuousAt.continuousWithinAt.tendsto
      hright.continuousAt.continuousWithinAt.tendsto
      (Filter.mem_of_superset self_mem_nhdsWithin he)
  have hright' := hright.hasDerivWithinAt (s := Ioi 0) |>.congr he he0
  have hh := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq
    hleft.hasDerivWithinAt.hasFDerivWithinAt hright'.hasFDerivWithinAt
  have hh' := congrArg (fun D : ℝ →L[ℝ] ℂ => D 1) hh
  simpa using hh'

end BeltramiCounterexample

open BeltramiCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_341406.main) := by
  intro h
  obtain ⟨f, hf, hs⟩ := h coefficient coefficient_smooth coefficient_norm coefficient_ne_neg_one
  have ht := fun z => transport (hs z).1 (hs z).2
  exact (ht (point 1 (-2))).2
    (horizontal_derivative_zero (hf.differentiable (by simp)) (fun z => (ht z).1))
