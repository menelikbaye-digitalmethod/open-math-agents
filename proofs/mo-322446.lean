import OMAStatements.S_mo_322446

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

private def pull {M : Type*} [TopologicalSpace M] (Φ : Flow ℝ M) (t : ℝ) :
    C(M, ℂ) →L[ℂ] C(M, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨Φ t, Φ.continuous_toFun t⟩

section
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] (Φ : Flow ℝ M)

omit [CompactSpace M] in
private theorem pull_zero (f : C(M, ℂ)) : pull Φ 0 f = f := by
  ext x
  exact congrArg f (Φ.map_zero_apply x)

omit [CompactSpace M] in
private theorem pull_add (s t : ℝ) (f : C(M, ℂ)) :
    pull Φ (s + t) f = pull Φ t (pull Φ s f) := by
  ext x
  exact congrArg f (Φ.map_add s t x)

private theorem pull_norm_le (t : ℝ) (f : C(M, ℂ)) : ‖pull Φ t f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => f.norm_coe_le_norm (Φ t x)

omit [CompactSpace M] in
private theorem pull_cont (f : C(M, ℂ)) : Continuous fun t => pull Φ t f := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun p : ℝ × M => f (Φ p.1 p.2)
  exact f.continuous.comp Φ.cont'

end

private def kernel (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) - z) ^ 2)

private def tail (t : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * t ^ 2)

private theorem tail_integrable : Integrable tail :=
  integrable_exp_neg_mul_sq (by norm_num)

private theorem abs_tail_integrable : Integrable fun t => |t| * tail t := by
  have h := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).norm
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), tail] using h

private theorem kernel_le (z : ℂ) (t R : ℝ) (hR : ‖z‖ ≤ R) :
    ‖kernel z t‖ ≤ Real.exp (2 * R ^ 2) * tail t := by
  rw [kernel, Complex.norm_exp, tail, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hR0 := (norm_nonneg z).trans hR
  have hr : z.re ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hR0]
    exact (Complex.abs_re_le_norm z).trans hR)
  have hi : z.im ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg hR0]
    exact (Complex.abs_im_le_norm z).trans hR)
  simp only [Complex.neg_re, pow_two, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_sub]
  nlinarith [sq_nonneg (t - 2 * z.re), le_trans (norm_nonneg z) hR]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (f : ℝ → E) (B : ℝ)

omit [CompleteSpace E] in
private theorem gaussian_integrable (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) (z : ℂ) :
    Integrable fun t => kernel z t • f t := by
  apply (tail_integrable.const_mul (Real.exp (2 * ‖z‖ ^ 2) * B)).mono'
  · exact ((show Continuous (kernel z) by unfold kernel; fun_prop).smul hf).aestronglyMeasurable
  · refine ae_of_all _ fun t => ?_
    rw [norm_smul]
    calc
      ‖kernel z t‖ * ‖f t‖ ≤ (Real.exp (2 * ‖z‖ ^ 2) * tail t) * B :=
        mul_le_mul (kernel_le z t ‖z‖ le_rfl) (hb t) (norm_nonneg _) (by unfold tail; positivity)
      _ = Real.exp (2 * ‖z‖ ^ 2) * B * tail t := by ring

omit [CompleteSpace E] in
private theorem gaussian_differentiable (hf : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) :
    Differentiable ℂ fun z => ∫ t, kernel z t • f t := by
  intro z
  let R := ‖z‖ + 1
  let D := 2 * Real.exp (2 * R ^ 2) * B
  have local_bound : Integrable fun t => D * (|t| * tail t + R * tail t) :=
    (abs_tail_integrable.add (tail_integrable.const_mul R)).const_mul D
  let F' : ℂ → ℝ → E := fun w t => (kernel w t * (2 * ((t : ℂ) - w))) • f t
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w t => kernel w t • f t) (F' := F')
    (Metric.ball_mem_nhds z zero_lt_one) ?_ (gaussian_integrable f B hf hb z)
    ?_ ?_ local_bound ?_).2.differentiableAt
  · refine Eventually.of_forall fun w => ?_
    exact ((show Continuous (kernel w) by unfold kernel; fun_prop).smul hf).aestronglyMeasurable
  · exact ((show Continuous fun t => kernel z t * (2 * ((t : ℂ) - z)) by
      unfold kernel; fun_prop).smul hf).aestronglyMeasurable
  · refine ae_of_all _ fun t w hw => ?_
    have hw' : ‖w‖ ≤ R := by
      calc
        ‖w‖ ≤ ‖w - z‖ + ‖z‖ := norm_le_norm_sub_add w z
        _ ≤ R := by
          rw [Metric.mem_ball, dist_eq_norm] at hw
          dsimp [R]
          linarith
    have hdiff : ‖(t : ℂ) - w‖ ≤ |t| + R := by
      calc
        _ ≤ ‖(t : ℂ)‖ + ‖w‖ := norm_sub_le ..
        _ ≤ _ := by simpa using add_le_add_left hw' ‖(t : ℂ)‖
    have ht0 : 0 ≤ tail t := Real.exp_nonneg _
    have hR0 : 0 ≤ R := by positivity
    change ‖(kernel w t * (2 * ((t : ℂ) - w))) • f t‖ ≤ _
    rw [norm_smul, norm_mul, norm_mul]
    rw [show ‖(2 : ℂ)‖ = 2 by exact Complex.norm_natCast 2]
    calc
      _ ≤ (Real.exp (2 * R ^ 2) * tail t * (2 * (|t| + R))) * B := by
        gcongr
        · exact kernel_le w t R hw'
        · exact hb t
      _ = _ := by dsimp [D]; ring
  · refine ae_of_all _ fun t w _ => ?_
    have step := ((((hasDerivAt_id w).const_sub (t : ℂ)).pow 2).neg).cexp
    convert step.smul_const (f t) using 1
    · unfold kernel; rfl
    · dsimp [F', kernel]
      congr 1
      ring

end

section
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] (Φ : Flow ℝ M)
variable (f : C(M, ℂ))

private def gaussianCurve (ε : ℝ) (z : ℂ) : C(M, ℂ) :=
  ∫ t : ℝ, kernel (z / (ε : ℂ)) t • pull Φ (ε * t) f

private theorem gaussianCurve_diff (ε : ℝ) : Differentiable ℂ (gaussianCurve Φ f ε) :=
  (gaussian_differentiable _ ‖f‖ ((pull_cont Φ f).comp (continuous_const.mul continuous_id))
    (fun _ => pull_norm_le Φ _ f)).comp (differentiable_id.div_const _)

private theorem gaussianCurve_translate (ε : ℝ) (hε : ε ≠ 0) (z : ℂ) (u : ℝ) :
    gaussianCurve Φ f ε (z + u) = pull Φ u (gaussianCurve Φ f ε z) := by
  unfold gaussianCurve
  have hc : Continuous (fun t : ℝ => pull Φ (ε * t) f) :=
    (pull_cont Φ f).comp (continuous_const.mul continuous_id)
  have hi := gaussian_integrable _ ‖f‖ hc (fun _ => pull_norm_le Φ _ f) (z / (ε : ℂ))
  rw [← (pull Φ u).integral_comp_comm hi]
  rw [← integral_add_right_eq_self (fun t : ℝ =>
    kernel ((z + (u : ℂ)) / (ε : ℂ)) t • pull Φ (ε * t) f) (u / ε)]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [map_smul, ← pull_add, mul_add, mul_div_cancel₀ u hε]
  have harg : ((t + u / ε : ℝ) : ℂ) - (z + (u : ℂ)) / (ε : ℂ) =
      (t : ℂ) - z / (ε : ℂ) := by
    push_cast
    ring
  simp only [kernel, harg]

private def width (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

private theorem width_tendsto : Tendsto width atTop (𝓝 0) := by
  unfold width
  simpa [Nat.cast_add, Function.comp_def] using
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem kernel_zero (t : ℝ) :
    kernel 0 t = (Real.exp (-t ^ 2) : ℂ) := by
  rw [kernel, sub_zero, Complex.ofReal_exp]
  push_cast
  rfl

private theorem gaussianCurve_tendsto :
    Tendsto (fun n => gaussianCurve Φ f (width n) 0) atTop
      (𝓝 (Real.sqrt Real.pi • f)) := by
  have hgaussian : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
  have hlimit := tendsto_integral_of_dominated_convergence
    (fun t : ℝ => Real.exp (-t ^ 2) * ‖f‖)
    (F := fun n t => Real.exp (-t ^ 2) • pull Φ (width n * t) f)
    (f := fun t => Real.exp (-t ^ 2) • f)
    (fun n => ((by fun_prop : Continuous (fun t : ℝ => Real.exp (-t ^ 2))).smul
      ((pull_cont Φ f).comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (hgaussian.mul_const ‖f‖)
    (fun n => ae_of_all _ fun t => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_mul_of_nonneg_left (pull_norm_le Φ _ f) (Real.exp_nonneg _))
    (ae_of_all _ fun t => by
      have ht : Tendsto (fun n => width n * t) atTop (𝓝 0) := by
        simpa using width_tendsto.mul_const t
      simpa [pull_zero] using (pull_cont Φ f).continuousAt.tendsto.comp ht |>.const_smul
        (Real.exp (-t ^ 2)))
  rw [integral_smul_const] at hlimit
  have heq : (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian 1
  have smul_ofReal (r : ℝ) (g : C(M, ℂ)) : (r : ℂ) • g = r • g := by
    ext x
    rfl
  simpa only [gaussianCurve, zero_div, kernel_zero, smul_ofReal, heq] using hlimit

/-- Entire extensions of the real pullback orbits, closed under complex translation. -/
private def curves : Submodule ℂ (ℂ → C(M, ℂ)) where
  carrier := {G | Differentiable ℂ G ∧ ∀ z (u : ℝ), G (z + u) = pull Φ u (G z)}
  zero_mem' := ⟨differentiable_const _, fun _ _ => (map_zero _).symm⟩
  add_mem' hG hH := ⟨hG.1.add hH.1, fun z u => by
    change _ + _ = pull Φ u (_ + _)
    rw [map_add, hG.2 z u, hH.2 z u]⟩
  smul_mem' a G hG := ⟨hG.1.const_smul a, fun z u => by
    change a • G (z + u) = pull Φ u (a • G z)
    rw [map_smul, hG.2 z u]⟩

private def atZero : curves Φ →ₗ[ℂ] C(M, ℂ) where
  toFun G := G.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem atZero_injective : Function.Injective (atZero Φ) := by
  intro G H h
  apply Subtype.ext
  have hreal (t : ℝ) : G.1 (t : ℂ) = H.1 (t : ℂ) := by
    simpa using (G.2.2 0 t).trans (congrArg (pull Φ t) h |>.trans (H.2.2 0 t).symm)
  have hlim : Tendsto (fun n => (width n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp width_tendsto
  have hlim' : Tendsto (fun n => (width n : ℂ)) atTop (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun n => by simpa using (width_pos n).ne')
  apply AnalyticOnNhd.eq_of_frequently_eq
    (z₀ := 0) (fun z _ => G.2.1.analyticAt z) (fun z _ => H.2.1.analyticAt z)
  exact hlim'.frequently (Eventually.of_forall (fun n => hreal (width n))).frequently

private def shift (z : ℂ) : curves Φ →ₗ[ℂ] curves Φ where
  toFun G := ⟨fun w => G.1 (w + z), G.2.1.comp (differentiable_id.add_const z),
    fun w u => by
      have he : w + (u : ℂ) + z = (w + z) + (u : ℂ) := by ring
      change G.1 (w + u + z) = pull Φ u (G.1 (w + z))
      rw [he, G.2.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Gaussian smoothing gives entire orbits whose initial values approximate any function. -/
private theorem dense_range_atZero : Dense (LinearMap.range (atZero Φ) : Set C(M, ℂ)) := by
  intro f
  let c : ℝ := Real.sqrt Real.pi
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
  have ht := gaussianCurve_tendsto Φ (c⁻¹ • f)
  change Tendsto (fun n => gaussianCurve Φ (c⁻¹ • f) (width n) 0) atTop
    (𝓝 (c • (c⁻¹ • f))) at ht
  rw [smul_inv_smul₀ hc] at ht
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall fun n =>
    ⟨⟨gaussianCurve Φ (c⁻¹ • f) (width n), gaussianCurve_diff Φ _ _,
      fun z u => gaussianCurve_translate Φ _ _ (width_pos n).ne' z u⟩, rfl⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_322446.main := by
  intro M _ _ Φ
  let e := LinearEquiv.ofInjective (atZero Φ) (atZero_injective Φ)
  let U := fun z => e.toLinearMap.comp ((shift Φ z).comp e.symm.toLinearMap)
  have value (z : ℂ) (f : LinearMap.range (atZero Φ)) :
      (U z f : C(M, ℂ)) = (e.symm f).1 z := by
    change (e (shift Φ z (e.symm f))).1 = _
    change (e.symm f).1 (0 + z) = _
    rw [zero_add]
  refine ⟨_, dense_range_atZero Φ, U, ?_, ?_, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    rw [value]
    exact congrArg Subtype.val (e.apply_symm_apply f)
  · intro z w f
    change e (shift Φ (z + w) (e.symm f)) = e (shift Φ z (e.symm (e (shift Φ w (e.symm f)))))
    rw [e.symm_apply_apply]
    apply congrArg e
    apply Subtype.ext
    funext v
    change (e.symm f).1 (v + (z + w)) = (e.symm f).1 (v + z + w)
    rw [add_assoc]
  · intro f
    simpa only [value] using (e.symm f).2.1
  · intro t f x
    rw [value]
    have h := (e.symm f).2.2 0 t
    rw [zero_add] at h
    rw [h]
    have hf : (e.symm f).1 0 = (f : C(M, ℂ)) := congrArg Subtype.val (e.apply_symm_apply f)
    rw [hf]
    rfl
