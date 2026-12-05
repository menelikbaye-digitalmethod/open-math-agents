import OMAStatements.S_mo_300651

-- Problem: An upper bound for the solution of an integro-differential equation (MathOverflow 300651, posed by Fedor Nazarov)
-- Upstream: statements/mo-300651.lean (declaration OMA.S_mo_300651.main, formalized by Sudharsan Rajendiran)
-- Credit: @bdolan02 (Antigravity / Gemini)
-- Original disproof of OMA.S_mo_300651.main via the explicit super-exponential convex function
-- f(y) = max(0, exp(y - 60) * exp(exp(y - 60)) - exp(1)), global Banach fixed-point existence
-- on [0, 1] in an exponentially weighted norm, and an energy estimate in log coordinates.

namespace OMA.P_mo_300651

open Set Filter Topology MeasureTheory intervalIntegral

private noncomputable def g (y : ℝ) : ℝ :=
  Real.exp (y - 60) * Real.exp (Real.exp (y - 60)) - Real.exp 1

private noncomputable def g' (y : ℝ) : ℝ :=
  (Real.exp (y - 60) + Real.exp (y - 60) ^ 2) * Real.exp (Real.exp (y - 60))

private noncomputable def f (y : ℝ) : ℝ :=
  max 0 (g y)

private noncomputable def H (y : ℝ) : ℝ :=
  if y ≤ 60 then 0 else Real.exp (Real.exp (y - 60)) - Real.exp 1 - Real.exp 1 * (y - 60)

private lemma g_hasDerivAt (y : ℝ) : HasDerivAt g (g' y) y := by
  unfold g g'
  have h1 : HasDerivAt (fun t : ℝ => t - 60) 1 y := (hasDerivAt_id y).sub_const 60
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (t - 60)) (Real.exp (y - 60)) y := by
    simpa using h1.exp
  have h3 : HasDerivAt (fun t : ℝ => Real.exp (Real.exp (t - 60)))
      (Real.exp (Real.exp (y - 60)) * Real.exp (y - 60)) y := by
    simpa using h2.exp
  exact ((h2.mul h3).sub_const (Real.exp 1)).congr_deriv (by ring)

private lemma g_continuous : Continuous g :=
  continuous_iff_continuousAt.mpr fun y => (g_hasDerivAt y).continuousAt

private lemma g_mono : Monotone g := by
  intro a b hab
  unfold g
  have h1 : Real.exp (a - 60) ≤ Real.exp (b - 60) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (Real.exp (a - 60)) ≤ Real.exp (Real.exp (b - 60)) := Real.exp_le_exp.mpr h1
  have h3 := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
  linarith

private lemma g'_mono : Monotone g' := by
  intro a b hab
  unfold g'
  have h1 : Real.exp (a - 60) ≤ Real.exp (b - 60) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (a - 60) ^ 2 ≤ Real.exp (b - 60) ^ 2 := by
    nlinarith [Real.exp_pos (a - 60)]
  have h3 : Real.exp (Real.exp (a - 60)) ≤ Real.exp (Real.exp (b - 60)) := Real.exp_le_exp.mpr h1
  have h5 : 0 ≤ Real.exp (b - 60) + Real.exp (b - 60) ^ 2 := by positivity
  exact mul_le_mul (by linarith) h3 (Real.exp_pos _).le h5

private lemma g_at_60 : g 60 = 0 := by
  unfold g
  simp

private lemma g_nonpos_of_le {y : ℝ} (hy : y ≤ 60) : g y ≤ 0 := by
  calc g y ≤ g 60 := g_mono hy
    _ = 0 := g_at_60

private lemma g_nonneg_of_ge {y : ℝ} (hy : 60 ≤ y) : 0 ≤ g y := by
  calc (0 : ℝ) = g 60 := g_at_60.symm
    _ ≤ g y := g_mono hy

private lemma f_eq_zero_of_le {y : ℝ} (hy : y ≤ 60) : f y = 0 :=
  max_eq_left (g_nonpos_of_le hy)

private lemma f_eq_g_of_ge {y : ℝ} (hy : 60 ≤ y) : f y = g y :=
  max_eq_right (g_nonneg_of_ge hy)

private lemma f_nonneg (y : ℝ) : 0 ≤ f y := le_max_left _ _

private lemma f_mono : Monotone f := fun _ _ hab => max_le_max_left 0 (g_mono hab)

private lemma f_continuous : Continuous f := continuous_const.max g_continuous

private lemma g_convex : ConvexOn ℝ Set.univ g := by
  refine MonotoneOn.convexOn_of_deriv convex_univ g_continuous.continuousOn
    (fun x _ => (g_hasDerivAt x).differentiableAt.differentiableWithinAt) ?_
  intro x _ y _ hxy
  rw [(g_hasDerivAt x).deriv, (g_hasDerivAt y).deriv]
  exact g'_mono hxy

private lemma f_convex : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  show max 0 (g (a • x + b • y)) ≤ a • max 0 (g x) + b • max 0 (g y)
  refine max_le ?_ ?_
  · exact add_nonneg (smul_nonneg ha (le_max_left _ _)) (smul_nonneg hb (le_max_left _ _))
  · calc g (a • x + b • y) ≤ a • g x + b • g y := g_convex.2 trivial trivial ha hb hab
      _ ≤ a • max 0 (g x) + b • max 0 (g y) :=
        add_le_add (smul_le_smul_of_nonneg_left (le_max_right _ _) ha)
          (smul_le_smul_of_nonneg_left (le_max_right _ _) hb)

private lemma f_superlinear : Tendsto (fun t : ℝ => f t / t) atTop atTop := by
  have hlin : Tendsto (fun t : ℝ => t - 120) atTop atTop :=
    tendsto_id.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (62 : ℝ)] with t ht
  have hz : 2 ≤ t - 60 := by linarith
  have h1 : (t - 60) + 1 ≤ Real.exp (t - 60) := by linarith [Real.add_one_le_exp (t - 60)]
  have h2 : (t - 60) + 2 ≤ Real.exp (Real.exp (t - 60)) := by
    linarith [Real.add_one_le_exp (Real.exp (t - 60))]
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hprod : ((t - 60) + 1) * ((t - 60) + 2) ≤ Real.exp (t - 60) * Real.exp (Real.exp (t - 60)) :=
    mul_le_mul h1 h2 (by linarith) (Real.exp_pos _).le
  have hgt : (t - 60) ^ 2 ≤ f t := by
    rw [f_eq_g_of_ge (by linarith)]
    unfold g
    nlinarith
  have htpos : 0 < t := by linarith
  rw [le_div_iff₀ htpos]
  nlinarith

private lemma H_hasDerivAt (y : ℝ) : HasDerivAt H (f y) y := by
  set H₁ : ℝ → ℝ := fun t => Real.exp (Real.exp (t - 60)) - Real.exp 1 - Real.exp 1 * (t - 60)
  have hH₁ : ∀ t : ℝ, HasDerivAt H₁ (g t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s - 60) 1 t := (hasDerivAt_id t).sub_const 60
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (s - 60)) (Real.exp (t - 60)) t := by
      simpa using h1.exp
    have h3 : HasDerivAt (fun s : ℝ => Real.exp (Real.exp (s - 60)))
        (Real.exp (Real.exp (t - 60)) * Real.exp (t - 60)) t := by
      simpa using h2.exp
    have h4 : HasDerivAt (fun s : ℝ => Real.exp 1 * (s - 60)) (Real.exp 1 * 1) t :=
      h1.const_mul (Real.exp 1)
    have h5 : HasDerivAt ((fun s => Real.exp (Real.exp (s - 60)) - Real.exp 1) -
        fun s => Real.exp 1 * (s - 60)) (g t) t :=
      ((h3.sub_const (Real.exp 1)).sub h4).congr_deriv (by unfold g; ring)
    exact h5.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  rcases lt_trichotomy y 60 with hy | rfl | hy
  · rw [f_eq_zero_of_le hy.le]
    have heq : H =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_lt_nhds hy] with t ht
      simp [H, ht.le]
    exact (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq heq
  · rw [f_eq_zero_of_le le_rfl]
    have hleft : HasDerivWithinAt H 0 (Iic 60) 60 := by
      have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Iic 60) 60 := hasDerivWithinAt_const _ _ _
      refine h0.congr (fun t ht => ?_) (by simp [H])
      simp [H, Set.mem_Iic.mp ht]
    have hright : HasDerivWithinAt H 0 (Ici 60) 60 := by
      have h1 : HasDerivWithinAt H₁ 0 (Ici 60) 60 := by
        simpa [g_at_60] using (hH₁ 60).hasDerivWithinAt
      refine h1.congr (fun t ht => ?_) (by simp [H, H₁])
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt
      · simp [H, H₁]
      · simp [H, H₁, not_le.mpr hlt]
    have hunion : HasDerivWithinAt H 0 (Iic 60 ∪ Ici 60) 60 := hleft.union hright
    rw [Set.Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rw [f_eq_g_of_ge hy.le]
    have heq : H =ᶠ[𝓝 y] H₁ := by
      filter_upwards [eventually_gt_nhds hy] with t ht
      simp [H, H₁, not_le.mpr ht]
    exact (hH₁ y).congr_of_eventuallyEq heq

private lemma H_continuous : Continuous H :=
  continuous_iff_continuousAt.mpr fun y => (H_hasDerivAt y).continuousAt

private lemma H_mono : Monotone H :=
  monotone_of_deriv_nonneg (fun y => (H_hasDerivAt y).differentiableAt)
    (fun y => by rw [(H_hasDerivAt y).deriv]; exact f_nonneg y)

private lemma H_eq_zero_of_le {y : ℝ} (hy : y ≤ 60) : H y = 0 := by
  simp [H, hy]

private lemma H_nonneg (y : ℝ) : 0 ≤ H y := by
  by_cases hy : y ≤ 60
  · rw [H_eq_zero_of_le hy]
  · calc (0 : ℝ) = H 60 := (H_eq_zero_of_le le_rfl).symm
      _ ≤ H y := H_mono (le_of_not_ge hy)

private lemma H_le_exp_exp {y : ℝ} (_hy : 60 ≤ y) : H y ≤ Real.exp (Real.exp (y - 60)) := by
  by_cases hle : y ≤ 60
  · rw [H_eq_zero_of_le hle]
    exact (Real.exp_pos _).le
  · simp only [H, hle, ↓reduceIte]
    have h1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have h2 : 0 ≤ Real.exp 1 * (y - 60) := mul_nonneg h1 (by linarith)
    linarith

private lemma H_le_two_exp_neg_mul_f {R y : ℝ} (hR : 1 ≤ R) (hy : 60 + R ≤ y) :
    H y ≤ 2 * Real.exp (-R) * f y := by
  set z : ℝ := y - 60
  have hzR : R ≤ z := by linarith
  have hz1 : 1 ≤ z := le_trans hR hzR
  have hy60 : 60 ≤ y := by linarith
  have hH : H y ≤ Real.exp (Real.exp z) := H_le_exp_exp hy60
  have hf : f y = Real.exp z * Real.exp (Real.exp z) - Real.exp 1 := by
    rw [f_eq_g_of_ge hy60]; rfl
  have hexp_neg : Real.exp (-z) ≤ Real.exp (-R) := Real.exp_le_exp.mpr (by linarith)
  have hstep1 : 2 * Real.exp (-z) * f y ≤ 2 * Real.exp (-R) * f y :=
    mul_le_mul_of_nonneg_right (by linarith) (f_nonneg y)
  have hcalc : 2 * Real.exp (-z) * f y = 2 * Real.exp (Real.exp z) - 2 * Real.exp (1 - z) := by
    rw [hf, mul_sub]
    congr 1
    · rw [mul_assoc, ← mul_assoc (Real.exp (-z)), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    · rw [mul_assoc, ← Real.exp_add]
      ring_nf
  have h1z : Real.exp (1 - z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hez : Real.exp 1 ≤ Real.exp (Real.exp z) :=
    Real.exp_le_exp.mpr (le_trans (by linarith : (1 : ℝ) ≤ z + 1) (by linarith [Real.add_one_le_exp z]))
  linarith

/-! ### Global ODE existence on `[0, 1]` via weighted Banach contraction -/

section Existence

variable (u₀ : ℝ)

private noncomputable def fc (y : ℝ) : ℝ := f (min y u₀)

private lemma fc_nonneg (y : ℝ) : 0 ≤ fc u₀ y := f_nonneg _

private lemma fc_continuous : Continuous (fc u₀) :=
  f_continuous.comp (continuous_id.min continuous_const)

private lemma fc_lipschitz : ∃ L : NNReal, LipschitzWith L (fc u₀) := by
  have hg'_nonneg : 0 ≤ g' u₀ := by unfold g'; positivity
  let L : NNReal := ⟨g' u₀, hg'_nonneg⟩
  refine ⟨L, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  change dist (fc u₀ a) (fc u₀ b) ≤ g' u₀ * dist a b
  rw [Real.dist_eq, Real.dist_eq]
  set a' := min a u₀
  set b' := min b u₀
  have ha' : a' ≤ u₀ := min_le_right _ _
  have hb' : b' ≤ u₀ := min_le_right _ _
  have hdist_min : |a' - b'| ≤ |a - b| := by
    simpa [Real.dist_eq] using
      (LipschitzWith.id.min (LipschitzWith.const u₀)).dist_le_mul a b
  have h_g_lip : |g a' - g b'| ≤ g' u₀ * |a' - b'| := by
    have hle : ∀ x y : ℝ, x ≤ y → y ≤ u₀ → |g y - g x| ≤ g' u₀ * (y - x) := by
      intro x y hxy hyu
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · simp
      · obtain ⟨c, ⟨hxc, hcy⟩, hc⟩ := exists_hasDerivAt_eq_slope g g' hlt
          g_continuous.continuousOn (fun t _ => g_hasDerivAt t)
        have hgc : g y - g x = g' c * (y - x) := by
          have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
          field_simp [hne] at hc
          linarith
        rw [hgc, abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
        have hcpos : 0 ≤ g' c := by unfold g'; positivity
        rw [abs_of_nonneg hcpos]
        exact mul_le_mul_of_nonneg_right (g'_mono (le_trans hcy.le hyu)) (sub_nonneg.mpr hxy)
    rcases le_total a' b' with h | h
    · rw [abs_sub_comm, abs_sub_comm a' b', abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle a' b' h hb'
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle b' a' h ha'
  have h_max_lip : |max 0 (g a') - max 0 (g b')| ≤ |g a' - g b'| := by
    simpa [Real.dist_eq] using
      ((LipschitzWith.const (0 : ℝ)).max LipschitzWith.id).dist_le_mul (g a') (g b')
  calc |fc u₀ a - fc u₀ b| = |max 0 (g a') - max 0 (g b')| := rfl
    _ ≤ |g a' - g b'| := h_max_lip
    _ ≤ g' u₀ * |a' - b'| := h_g_lip
    _ ≤ g' u₀ * |a - b| := mul_le_mul_of_nonneg_left hdist_min hg'_nonneg

/-- Clamp a real number to `[0, 1]`. -/
private def clamp01 (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min x 1), ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩⟩

private lemma clamp01_continuous : Continuous clamp01 :=
  Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _

private lemma clamp01_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (clamp01 x : ℝ) = x := by
  simp [clamp01, min_eq_left hx.2, max_eq_right hx.1]

/-- For `w : C([0, 1], ℝ)` and weight `Λ`, define the unscaled continuous extension on `ℝ`. -/
private noncomputable def unscale (Λ : ℝ) (w : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  Real.exp (Λ * (clamp01 x : ℝ)) * w (clamp01 x)

private lemma unscale_continuous (Λ : ℝ) (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    Continuous (unscale Λ w) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.comp clamp01_continuous))).mul
    (w.continuous.comp clamp01_continuous)

/-- The continuous average `r ↦ (1 / r) ∫_0^r fc(u(s)) ds` (with value `fc(u(0))` for `r ≤ 0`). -/
private noncomputable def avgFun (u : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then fc u₀ (u 0) else (1 / r) * ∫ s in (0 : ℝ)..r, fc u₀ (u s)

private lemma avgFun_nonneg (u : ℝ → ℝ) (r : ℝ) : 0 ≤ avgFun u₀ u r := by
  unfold avgFun
  split_ifs with hr
  · exact fc_nonneg u₀ _
  · have hrpos : 0 < r := lt_of_not_ge hr
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hrpos.le fun s _ => fc_nonneg u₀ _)

private lemma avgFun_continuous (u : ℝ → ℝ) (hu : Continuous u) : Continuous (avgFun u₀ u) := by
  have hfc : Continuous (fun s => fc u₀ (u s)) := (fc_continuous u₀).comp hu
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have heq : avgFun u₀ u =ᶠ[𝓝 r] fun _ => fc u₀ (u 0) := by
      filter_upwards [eventually_lt_nhds hr] with s hs
      simp [avgFun, hs.le]
    exact continuousAt_const.congr heq.symm
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousAt_iff.mp hfc.continuousAt (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs => ?_⟩
    simp only [Real.dist_eq, sub_zero] at hs
    have hval0 : avgFun u₀ u 0 = fc u₀ (u 0) := by simp [avgFun]
    rw [hval0, Real.dist_eq]
    by_cases hs0 : s ≤ 0
    · simp [avgFun, hs0, hε]
    · have hspos : 0 < s := lt_of_not_ge hs0
      simp only [avgFun, hs0, ↓reduceIte]
      have hsub : (1 / s) * (∫ t in (0 : ℝ)..s, fc u₀ (u t)) - fc u₀ (u 0) =
          (1 / s) * ∫ t in (0 : ℝ)..s, (fc u₀ (u t) - fc u₀ (u 0)) := by
        rw [intervalIntegral.integral_sub (hfc.intervalIntegrable 0 s) intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
        field_simp [hspos.ne']
        ring
      rw [hsub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / s)]
      have hnorm : ‖∫ t in (0 : ℝ)..s, (fc u₀ (u t) - fc u₀ (u 0))‖ ≤ (ε / 2) * |s - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [Set.uIoc_of_le hspos.le] at ht
        have htdist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
          exact lt_of_le_of_lt ht.2 (by rwa [abs_of_pos hspos] at hs)
        have hlt := hδball htdist
        rw [Real.dist_eq] at hlt
        exact hlt.le
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hspos] at hnorm
      calc (1 / s) * |∫ t in (0 : ℝ)..s, (fc u₀ (u t) - fc u₀ (u 0))|
          ≤ (1 / s) * ((ε / 2) * s) := mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = ε / 2 := by field_simp [hspos.ne']
        _ < ε := half_lt_self hε
  · have hint_cont : Continuous (fun s => ∫ t in (0 : ℝ)..s, fc u₀ (u t)) :=
      intervalIntegral.continuous_primitive (fun a b => hfc.intervalIntegrable a b) 0
    have hpos_cont : ContinuousAt (fun s => (1 / s) * ∫ t in (0 : ℝ)..s, fc u₀ (u t)) r :=
      (continuousAt_const.div continuousAt_id hr.ne').mul hint_cont.continuousAt
    have heq : avgFun u₀ u =ᶠ[𝓝 r] fun s => (1 / s) * ∫ t in (0 : ℝ)..s, fc u₀ (u t) := by
      filter_upwards [eventually_gt_nhds hr] with s hs
      simp [avgFun, not_le.mpr hs]
    exact hpos_cont.congr heq.symm

private noncomputable def contrOp (Λ : ℝ) (w : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := Real.exp (-Λ * (x : ℝ)) * (u₀ - ∫ r in (0 : ℝ)..(x : ℝ), avgFun u₀ (unscale Λ w) r)
  continuous_toFun := by
    have havg : Continuous (avgFun u₀ (unscale Λ w)) :=
      avgFun_continuous u₀ _ (unscale_continuous Λ w)
    have hint : Continuous (fun y : ℝ => ∫ r in (0 : ℝ)..y, avgFun u₀ (unscale Λ w) r) :=
      intervalIntegral.continuous_primitive (fun a b => havg.intervalIntegrable a b) 0
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).mul
      (continuous_const.sub (hint.comp continuous_subtype_val))

private lemma exists_ode_solution :
    ∃ u : ℝ → ℝ,
      u 0 = u₀ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ u₀) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (-avgFun u₀ u x) x) ∧
      Continuous u ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, avgFun u₀ u x =
        if x ≤ 0 then f (u 0) else (1 / x) * ∫ s in (0 : ℝ)..x, f (u s)) := by
  obtain ⟨L, hL⟩ := fc_lipschitz u₀
  set Λ : ℝ := 2 * (L : ℝ) + 1
  have hΛpos : 0 < Λ := by positivity
  have hcontr : ContractingWith (1 / 2 : NNReal) (contrOp u₀ Λ) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro w₁ w₂
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x => ?_
    change ‖contrOp u₀ Λ w₁ x - contrOp u₀ Λ w₂ x‖ ≤ (1 / 2 : ℝ) * dist w₁ w₂
    rw [Real.norm_eq_abs]
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    set u₁ := unscale Λ w₁
    set u₂ := unscale Λ w₂
    have hu₁_cont : Continuous u₁ := unscale_continuous Λ w₁
    have hu₂_cont : Continuous u₂ := unscale_continuous Λ w₂
    have havg₁_cont : Continuous (avgFun u₀ u₁) := avgFun_continuous u₀ u₁ hu₁_cont
    have havg₂_cont : Continuous (avgFun u₀ u₂) := avgFun_continuous u₀ u₂ hu₂_cont
    have hu_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, |u₁ s - u₂ s| ≤ Real.exp (Λ * s) * dist w₁ w₂ := by
      intro s hs
      unfold u₁ u₂ unscale
      rw [clamp01_val_of_mem hs, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hd : |w₁ (clamp01 s) - w₂ (clamp01 s)| ≤ dist w₁ w₂ := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := w₁) (g := w₂) (clamp01 s)
      exact mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
    have havg_diff : ∀ r ∈ Set.Icc (0 : ℝ) 1,
        |avgFun u₀ u₁ r - avgFun u₀ u₂ r| ≤ (L : ℝ) * Real.exp (Λ * r) * dist w₁ w₂ := by
      intro r hr
      by_cases hr0 : r ≤ 0
      · have hr_eq : r = 0 := le_antisymm hr0 hr.1
        subst hr_eq
        simp only [avgFun, le_refl, ↓reduceIte, mul_zero, Real.exp_zero, mul_one]
        have h1 : |fc u₀ (u₁ 0) - fc u₀ (u₂ 0)| ≤ (L : ℝ) * |u₁ 0 - u₂ 0| := by
          simpa [Real.dist_eq] using hL.dist_le_mul (u₁ 0) (u₂ 0)
        have h2 := hu_diff 0 ⟨le_rfl, by norm_num⟩
        simp only [mul_zero, Real.exp_zero, one_mul] at h2
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
      · have hrpos : 0 < r := lt_of_not_ge hr0
        simp only [avgFun, hr0, ↓reduceIte]
        rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / r)]
        have hint₁ : IntervalIntegrable (fun s => fc u₀ (u₁ s)) volume 0 r :=
          ((fc_continuous u₀).comp hu₁_cont).intervalIntegrable 0 r
        have hint₂ : IntervalIntegrable (fun s => fc u₀ (u₂ s)) volume 0 r :=
          ((fc_continuous u₀).comp hu₂_cont).intervalIntegrable 0 r
        rw [← intervalIntegral.integral_sub hint₁ hint₂]
        have hnorm : ‖∫ s in (0 : ℝ)..r, (fc u₀ (u₁ s) - fc u₀ (u₂ s))‖ ≤
            ((L : ℝ) * Real.exp (Λ * r) * dist w₁ w₂) * |r - 0| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
          rw [Set.uIoc_of_le hrpos.le] at hs
          have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, le_trans hs.2 hr.2⟩
          rw [Real.norm_eq_abs]
          have h1 : |fc u₀ (u₁ s) - fc u₀ (u₂ s)| ≤ (L : ℝ) * |u₁ s - u₂ s| := by
            simpa [Real.dist_eq] using hL.dist_le_mul (u₁ s) (u₂ s)
          have h2 := hu_diff s hs_mem
          have h3 : Real.exp (Λ * s) ≤ Real.exp (Λ * r) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hΛpos.le)
          calc |fc u₀ (u₁ s) - fc u₀ (u₂ s)|
              ≤ (L : ℝ) * (Real.exp (Λ * s) * dist w₁ w₂) :=
                le_trans h1 (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
            _ ≤ (L : ℝ) * (Real.exp (Λ * r) * dist w₁ w₂) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 dist_nonneg) L.coe_nonneg
            _ = (L : ℝ) * Real.exp (Λ * r) * dist w₁ w₂ := by ring
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hrpos] at hnorm
        calc (1 / r) * |∫ s in (0 : ℝ)..r, (fc u₀ (u₁ s) - fc u₀ (u₂ s))|
            ≤ (1 / r) * (((L : ℝ) * Real.exp (Λ * r) * dist w₁ w₂) * r) :=
              mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = (L : ℝ) * Real.exp (Λ * r) * dist w₁ w₂ := by field_simp [hrpos.ne']
    have hexp_int : ∫ r in (0 : ℝ)..(x : ℝ), Real.exp (Λ * r) = (Real.exp (Λ * (x : ℝ)) - 1) / Λ := by
      have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) (x : ℝ),
          HasDerivAt (fun t : ℝ => Real.exp (Λ * t) / Λ) (Real.exp (Λ * r)) r := by
        intro r _
        have h1 : HasDerivAt (fun t : ℝ => Λ * t) Λ r := by simpa using (hasDerivAt_id r).const_mul Λ
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (Λ * t)) (Real.exp (Λ * r) * Λ) r := h1.exp
        have h3 := h2.div_const Λ
        exact h3.congr_deriv (mul_div_cancel_right₀ (Real.exp (Λ * r)) hΛpos.ne')
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 x)]
      simp only [mul_zero, Real.exp_zero]
      ring
    have hdiff_eq : contrOp u₀ Λ w₁ x - contrOp u₀ Λ w₂ x =
        Real.exp (-Λ * (x : ℝ)) *
          ∫ r in (0 : ℝ)..(x : ℝ), (avgFun u₀ u₂ r - avgFun u₀ u₁ r) := by
      unfold contrOp
      simp only [ContinuousMap.coe_mk]
      rw [← mul_sub, sub_sub_sub_cancel_left,
        ← intervalIntegral.integral_sub (havg₂_cont.intervalIntegrable 0 x)
          (havg₁_cont.intervalIntegrable 0 x)]
    rw [hdiff_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hint_bound : |∫ r in (0 : ℝ)..(x : ℝ), (avgFun u₀ u₂ r - avgFun u₀ u₁ r)| ≤
        ((L : ℝ) * dist w₁ w₂) * ((Real.exp (Λ * (x : ℝ)) - 1) / Λ) := by
      have h1 : |∫ r in (0 : ℝ)..(x : ℝ), (avgFun u₀ u₂ r - avgFun u₀ u₁ r)| ≤
          ∫ r in (0 : ℝ)..(x : ℝ), |avgFun u₀ u₂ r - avgFun u₀ u₁ r| :=
        intervalIntegral.abs_integral_le_integral_abs hx0
      have h2 : ∫ r in (0 : ℝ)..(x : ℝ), |avgFun u₀ u₂ r - avgFun u₀ u₁ r| ≤
          ∫ r in (0 : ℝ)..(x : ℝ), ((L : ℝ) * dist w₁ w₂) * Real.exp (Λ * r) := by
        refine intervalIntegral.integral_mono_on hx0
          ((havg₂_cont.sub havg₁_cont).abs.intervalIntegrable 0 x)
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 x)
          fun r hr => ?_
        have hrmem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1, le_trans hr.2 hx1⟩
        rw [abs_sub_comm]
        calc |avgFun u₀ u₁ r - avgFun u₀ u₂ r|
            ≤ (L : ℝ) * Real.exp (Λ * r) * dist w₁ w₂ := havg_diff r hrmem
          _ = ((L : ℝ) * dist w₁ w₂) * Real.exp (Λ * r) := by ring
      rw [intervalIntegral.integral_const_mul, hexp_int] at h2
      exact le_trans h1 h2
    have hle_exp : (Real.exp (Λ * (x : ℝ)) - 1) / Λ ≤ Real.exp (Λ * (x : ℝ)) / Λ := by
      exact div_le_div_of_nonneg_right (by linarith) hΛpos.le
    have hcoeff : (L : ℝ) / Λ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hΛpos (by norm_num : (0 : ℝ) < 2)]
      change (L : ℝ) * 2 ≤ 1 * (2 * (L : ℝ) + 1)
      linarith
    calc Real.exp (-Λ * (x : ℝ)) * |∫ r in (0 : ℝ)..(x : ℝ), (avgFun u₀ u₂ r - avgFun u₀ u₁ r)|
        ≤ Real.exp (-Λ * (x : ℝ)) * (((L : ℝ) * dist w₁ w₂) * (Real.exp (Λ * (x : ℝ)) / Λ)) :=
          mul_le_mul_of_nonneg_left
            (le_trans hint_bound (mul_le_mul_of_nonneg_left hle_exp (by positivity)))
            (Real.exp_pos _).le
      _ = ((L : ℝ) / Λ) * dist w₁ w₂ := by
          have hexp_cancel : Real.exp (-Λ * (x : ℝ)) * Real.exp (Λ * (x : ℝ)) = 1 := by
            rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          calc Real.exp (-Λ * (x : ℝ)) * (((L : ℝ) * dist w₁ w₂) * (Real.exp (Λ * (x : ℝ)) / Λ))
              = (Real.exp (-Λ * (x : ℝ)) * Real.exp (Λ * (x : ℝ))) * ((L : ℝ) / Λ * dist w₁ w₂) := by ring
            _ = (L : ℝ) / Λ * dist w₁ w₂ := by rw [hexp_cancel, one_mul]
      _ ≤ (1 / 2 : ℝ) * dist w₁ w₂ := mul_le_mul_of_nonneg_right hcoeff dist_nonneg
  let w : C(Set.Icc (0 : ℝ) 1, ℝ) := hcontr.fixedPoint (contrOp u₀ Λ)
  have hw_fix : contrOp u₀ Λ w = w := hcontr.fixedPoint_isFixedPt
  set G : ℝ → ℝ := avgFun u₀ (unscale Λ w)
  have hG_cont : Continuous G := avgFun_continuous u₀ _ (unscale_continuous Λ w)
  set u : ℝ → ℝ := fun x => u₀ - ∫ r in (0 : ℝ)..x, G r
  have hu0 : u 0 = u₀ := by simp [u]
  have hu_eq_unscale : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = unscale Λ w x := by
    intro x hx
    have hpt : contrOp u₀ Λ w ⟨x, hx⟩ = w ⟨x, hx⟩ := congrArg (fun φ => φ ⟨x, hx⟩) hw_fix
    unfold contrOp at hpt
    simp only [ContinuousMap.coe_mk] at hpt
    unfold unscale
    have hcl : clamp01 x = ⟨x, hx⟩ := by
      ext; exact clamp01_val_of_mem hx
    rw [hcl]
    change u x = Real.exp (Λ * x) * w ⟨x, hx⟩
    rw [← hpt]
    change u x = Real.exp (Λ * x) * (Real.exp (-Λ * x) * u x)
    rw [← mul_assoc, ← Real.exp_add]
    have : Λ * x + -Λ * x = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  have hu_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, u x ≤ u₀ := by
    intro x hx
    have hint : 0 ≤ ∫ r in (0 : ℝ)..x, G r :=
      intervalIntegral.integral_nonneg hx.1 fun r _ => avgFun_nonneg u₀ _ r
    show u₀ - ∫ r in (0 : ℝ)..x, G r ≤ u₀
    linarith
  have hG_eq_avg : ∀ x ∈ Set.Icc (0 : ℝ) 1, G x = avgFun u₀ u x := by
    intro x hx
    unfold G avgFun
    split_ifs with hx0
    · rw [hu_eq_unscale 0 ⟨le_rfl, by norm_num⟩]
    · congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hxpos : 0 < x := lt_of_not_ge hx0
      rw [Set.uIcc_of_le hxpos.le] at hs
      rw [hu_eq_unscale s ⟨hs.1, le_trans hs.2 hx.2⟩]
  have hu_hasDeriv : ∀ x : ℝ, HasDerivAt u (-G x) x := by
    intro x
    have hint_deriv : HasDerivAt (fun t : ℝ => ∫ r in (0 : ℝ)..t, G r) (G x) x :=
      intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 x)
        (hG_cont.stronglyMeasurableAtFilter _ _) hG_cont.continuousAt
    have hsub : HasDerivAt ((fun _ : ℝ => u₀) - fun t : ℝ => ∫ r in (0 : ℝ)..t, G r) (-G x) x := by
      simpa using (hasDerivAt_const x u₀).sub hint_deriv
    exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  refine ⟨u, hu0, hu_le, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hG_eq_avg x hx]
    exact hu_hasDeriv x
  · exact continuous_iff_continuousAt.mpr fun x => (hu_hasDeriv x).continuousAt
  · intro x hx
    unfold avgFun
    split_ifs with hx0
    · simp only [fc, min_eq_left (hu_le 0 ⟨le_rfl, by norm_num⟩)]
    · congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      have hxpos : 0 < x := lt_of_not_ge hx0
      rw [Set.uIcc_of_le hxpos.le] at hs
      simp only [fc, min_eq_left (hu_le s ⟨hs.1, le_trans hs.2 hx.2⟩)]

end Existence

/-! ### Energy estimate proving positivity `u(x) > 0` on `[0, 1]` for all `u₀ ≥ 61` -/

private lemma quadratic_exp_bound {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-(t / 2)) ≤ 8 := by
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ t / 2) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have h1 : t ^ 2 / 8 ≤ Real.exp (t / 2) := by
    norm_num at hsum
    nlinarith
  have h2 : t ^ 2 ≤ 8 * Real.exp (t / 2) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(t / 2))).le
  calc t ^ 2 * Real.exp (-(t / 2))
      ≤ 8 * Real.exp (t / 2) * Real.exp (-(t / 2)) := h3
    _ = 8 * (Real.exp (t / 2) * Real.exp (-(t / 2))) := by ring
    _ = 8 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma energy_bound_lt_60 {t₀ m : ℝ} (ht₀ : 0 < t₀) (hm : 0 ≤ m)
    (hineq : ∀ R : ℝ, 1 ≤ R → (1 / 2) * m ^ 2 ≤ Real.exp (-t₀) * Real.exp (Real.exp R) + 2 * Real.exp (-R) * m) :
    t₀ * m < 60 := by
  by_cases hbig : 2 * Real.exp 1 ≤ t₀
  · set R : ℝ := Real.log (t₀ / 2)
    have ht2 : Real.exp 1 ≤ t₀ / 2 := by linarith
    have ht2_pos : 0 < t₀ / 2 := by linarith [Real.exp_pos 1]
    have hR : 1 ≤ R := by
      have := Real.log_le_log (Real.exp_pos 1) ht2
      rwa [Real.log_exp] at this
    have h1 := hineq R hR
    have hexpR : Real.exp R = t₀ / 2 := Real.exp_log ht2_pos
    have hexpNegR : Real.exp (-R) = 2 / t₀ := by
      rw [Real.exp_neg, hexpR]
      field_simp [ht₀.ne']
    rw [hexpR, hexpNegR] at h1
    have hmul : Real.exp (-t₀) * Real.exp (t₀ / 2) = Real.exp (-(t₀ / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hmul] at h1
    have h2 : (t₀ * m) ^ 2 ≤ 2 * (t₀ ^ 2 * Real.exp (-(t₀ / 2))) + 8 * (t₀ * m) := by
      have hsq := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * t₀ ^ 2)
      have hne : t₀ ≠ 0 := ht₀.ne'
      have hL : 2 * t₀ ^ 2 * ((1 / 2) * m ^ 2) = (t₀ * m) ^ 2 := by ring
      have hR' : 2 * t₀ ^ 2 * (Real.exp (-(t₀ / 2)) + 2 * (2 / t₀) * m) =
          2 * (t₀ ^ 2 * Real.exp (-(t₀ / 2))) + 8 * (t₀ * m) := by
        field_simp [hne]
        ring
      linarith
    have hq := quadratic_exp_bound ht₀.le
    nlinarith
  · have hbig : t₀ < 2 * Real.exp 1 := lt_of_not_ge hbig
    have h1 := hineq 1 le_rfl
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_neg_t₀ : Real.exp (-t₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_neg_1 : 2 * Real.exp (-1) ≤ 1 := by
      rw [Real.exp_neg]
      have : 2 * (Real.exp 1)⁻¹ ≤ 1 ↔ 2 ≤ Real.exp 1 := by
        rw [← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]
      exact this.mpr h2e
    have hee : Real.exp (Real.exp 1) ≤ 27 := by
      have h3 : Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr he1.le
      have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have h27 : Real.exp 3 < 27 := by
        rw [he3]
        have hp : 0 < Real.exp 1 := Real.exp_pos 1
        nlinarith
      linarith
    have hbound : (1 / 2) * m ^ 2 ≤ 27 + m := by
      have ha : Real.exp (-t₀) * Real.exp (Real.exp 1) ≤ 27 :=
        le_trans (mul_le_mul_of_nonneg_right hexp_neg_t₀ (Real.exp_pos _).le) (by linarith)
      have hb : 2 * Real.exp (-1) * m ≤ m := by
        calc 2 * Real.exp (-1) * m ≤ 1 * m := mul_le_mul_of_nonneg_right hexp_neg_1 hm
          _ = m := one_mul m
      linarith
    have hm9 : m < 9 := by nlinarith
    have ht6 : t₀ < 6 := by linarith
    nlinarith

private lemma solution_for_large_initial (u₀ : ℝ) (hu₀ : 61 ≤ u₀) :
    ∃ u : ℝ → ℝ,
      u 0 = u₀ ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x) ∧
      DifferentiableOn ℝ u (Set.Icc 0 1) ∧
      derivWithin u (Set.Icc 0 1) 0 = -f (u 0) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1,
        derivWithin u (Set.Icc 0 1) x = -(1 / x) * ∫ s in (0 : ℝ)..x, f (u s)) := by
  obtain ⟨u, hu0, hu_le, hu_deriv, hu_cont, havg_eq⟩ := exists_ode_solution u₀
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hu_diffOn : DifferentiableOn ℝ u (Set.Icc 0 1) :=
    fun x hx => (hu_deriv x hx).differentiableAt.differentiableWithinAt
  have hu_deriv0 : derivWithin u (Set.Icc 0 1) 0 = -f (u 0) := by
    have h0mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, by norm_num⟩
    rw [(hu_deriv 0 h0mem).hasDerivWithinAt.derivWithin (huniq 0 h0mem), havg_eq 0 h0mem]
    simp
  have hu_derivIoc : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
      derivWithin u (Set.Icc 0 1) x = -(1 / x) * ∫ s in (0 : ℝ)..x, f (u s) := by
    intro x hx
    have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rw [(hu_deriv x hxmem).hasDerivWithinAt.derivWithin (huniq x hxmem), havg_eq x hxmem]
    simp only [not_le.mpr hx.1, ↓reduceIte]
    ring
  have hu_anti : AntitoneOn u (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hu_cont.continuousOn
      (hu_diffOn.mono interior_subset) fun x hx => ?_
    rw [interior_Icc] at hx
    have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    rw [(hu_deriv x hxmem).deriv]
    exact neg_nonpos.mpr (avgFun_nonneg u₀ u x)
  have hu1_pos : 0 < u 1 := by
    by_cases h60 : 60 ≤ u 1
    · linarith
    · have h60 : u 1 < 60 := lt_of_not_ge h60
      have h60_mem : (60 : ℝ) ∈ Set.Icc (u 1) (u 0) := ⟨h60.le, by linarith⟩
      obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ :=
        intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hu_cont.continuousOn h60_mem
      have hx₀_pos : 0 < x₀ := by
        rcases eq_or_lt_of_le hx₀_mem.1 with rfl | hlt
        · linarith
        · exact hlt
      have hx₀_lt1 : x₀ < 1 := by
        rcases eq_or_lt_of_le hx₀_mem.2 with rfl | hlt
        · linarith
        · exact hlt
      set F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, f (u s)
      have hfu_cont : Continuous (fun s => f (u s)) := f_continuous.comp hu_cont
      have hF_deriv : ∀ x : ℝ, HasDerivAt F (f (u x)) x := fun x =>
        intervalIntegral.integral_hasDerivAt_right (hfu_cont.intervalIntegrable 0 x)
          (hfu_cont.stronglyMeasurableAtFilter _ _) hfu_cont.continuousAt
      have hF_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ F x := fun x hx =>
        intervalIntegral.integral_nonneg hx fun s _ => f_nonneg _
      set m : ℝ := F x₀
      have hm_nonneg : 0 ≤ m := hF_nonneg x₀ hx₀_pos.le
      set t₀ : ℝ := -Real.log x₀
      have ht₀_pos : 0 < t₀ := neg_pos.mpr (Real.log_neg hx₀_pos hx₀_lt1)
      have hexp_t₀ : Real.exp (-t₀) = x₀ := by
        simp [t₀, Real.exp_log hx₀_pos]
      -- On `[x₀, 1]`, `u(s) ≤ 60`, so `f(u(s)) = 0` and `F(x) = m`.
      have hF_const : ∀ x ∈ Set.Icc x₀ 1, F x = m := by
        intro x hx
        have hsplit : F x - F x₀ = ∫ s in x₀..x, f (u s) := by
          unfold F
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hfu_cont.intervalIntegrable 0 x₀) (hfu_cont.intervalIntegrable x₀ x)]
          ring
        have hzero : ∫ s in x₀..x, f (u s) = 0 := by
          have hcongr : ∫ s in x₀..x, f (u s) = ∫ _ in x₀..x, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun s hs => ?_
            rw [Set.uIcc_of_le hx.1] at hs
            have hsmem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hx₀_pos.le hs.1, le_trans hs.2 hx.2⟩
            have hus : u s ≤ 60 := by
              calc u s ≤ u x₀ := hu_anti hx₀_mem hsmem hs.1
                _ = 60 := hx₀_eq
            exact f_eq_zero_of_le hus
          rw [hcongr]
          simp
        linarith
      -- On `[x₀, 1]`, `u(x) + m * log x` is constant, giving `u(1) = 60 - t₀ * m`.
      have hu1_formula : u 1 = 60 - t₀ * m := by
        set ψ : ℝ → ℝ := fun x => u x + m * Real.log x
        have hψ_cont : ContinuousOn ψ (Set.Icc x₀ 1) :=
          hu_cont.continuousOn.add
            (continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le hx₀_pos hx.1)))
        have hψ_deriv : ∀ x ∈ Set.Ioo x₀ 1, HasDerivAt ψ 0 x := by
          intro x hx
          have hx_pos : 0 < x := lt_trans hx₀_pos hx.1
          have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_pos.le, hx.2.le⟩
          have hu_dx : HasDerivAt u (-(1 / x) * m) x := by
            have hd := hu_deriv x hx_mem
            rw [havg_eq x hx_mem] at hd
            simp only [not_le.mpr hx_pos, ↓reduceIte] at hd
            rw [show (∫ s in (0 : ℝ)..x, f (u s)) = m from hF_const x ⟨hx.1.le, hx.2.le⟩] at hd
            convert hd using 1
            ring
          have hlog_dx : HasDerivAt (fun t : ℝ => m * Real.log t) (m * x⁻¹) x :=
            (Real.hasDerivAt_log hx_pos.ne').const_mul m
          exact (hu_dx.add hlog_dx).congr_deriv (by rw [one_div]; ring)
        obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope ψ (fun _ => 0) hx₀_lt1 hψ_cont hψ_deriv
        have hne : (1 : ℝ) - x₀ ≠ 0 := sub_ne_zero.mpr hx₀_lt1.ne'
        have hψ_eq : ψ 1 = ψ x₀ := by
          have : (ψ 1 - ψ x₀) / (1 - x₀) = 0 := hc.symm
          exact sub_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hne)
        simp only [ψ, Real.log_one, mul_zero, add_zero, hx₀_eq] at hψ_eq
        have : m * Real.log x₀ = -(t₀ * m) := by simp [t₀]; ring
        linarith
      -- Energy function `E(t) = (1/2) * F(e^{-t})^2 + e^{-t} * H(u(e^{-t}))`.
      set v : ℝ → ℝ := fun t => u (Real.exp (-t))
      set E : ℝ → ℝ := fun t => (1 / 2) * (F (Real.exp (-t))) ^ 2 + Real.exp (-t) * H (v t)
      have hv_deriv : ∀ t : ℝ, 0 < t → HasDerivAt v (F (Real.exp (-t))) t := by
        intro t ht
        have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
        have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hexp_mem : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 := ⟨hexp_pos.le, hexp_le1⟩
        have h_inner : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg).exp
        have hu_d : HasDerivAt u (-(1 / Real.exp (-t)) * F (Real.exp (-t))) (Real.exp (-t)) := by
          have hd := hu_deriv (Real.exp (-t)) hexp_mem
          rw [havg_eq (Real.exp (-t)) hexp_mem] at hd
          simp only [not_le.mpr hexp_pos, ↓reduceIte] at hd
          convert hd using 1
          ring
        have hcomp : HasDerivAt v (-(1 / Real.exp (-t)) * F (Real.exp (-t)) * -Real.exp (-t)) t :=
          hu_d.comp t h_inner
        refine hcomp.congr_deriv ?_
        rw [one_div]
        calc
          -(Real.exp (-t))⁻¹ * F (Real.exp (-t)) * -Real.exp (-t)
              = (Real.exp (-t))⁻¹ * Real.exp (-t) * F (Real.exp (-t)) := by ring
          _ = F (Real.exp (-t)) := by rw [inv_mul_cancel₀ hexp_pos.ne', one_mul]
      have hFexp_deriv : ∀ t : ℝ, HasDerivAt (fun s => F (Real.exp (-s)))
          (-(Real.exp (-t) * f (v t))) t := by
        intro t
        have h_inner : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg).exp
        have hcomp := (hF_deriv (Real.exp (-t))).comp t h_inner
        exact hcomp.congr_deriv (by dsimp only [v]; ring)
      have hE_deriv : ∀ t : ℝ, 0 < t → HasDerivAt E (-(Real.exp (-t) * H (v t))) t := by
        intro t ht
        have h_inner : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using ((hasDerivAt_id t).neg).exp
        have h1 : HasDerivAt (fun s => (1 / 2) * (F (Real.exp (-s))) ^ 2)
            ((1 / 2) * (2 * F (Real.exp (-t)) * (-(Real.exp (-t) * f (v t))))) t := by
          have hsq := (hFexp_deriv t).pow 2
          simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using hsq.const_mul (1 / 2 : ℝ)
        have hHcomp : HasDerivAt (fun s => H (v s)) (f (v t) * F (Real.exp (-t))) t :=
          (H_hasDerivAt (v t)).comp t (hv_deriv t ht)
        have h2 : HasDerivAt (fun s => Real.exp (-s) * H (v s))
            ((-Real.exp (-t)) * H (v t) + Real.exp (-t) * (f (v t) * F (Real.exp (-t)))) t :=
          h_inner.mul hHcomp
        exact (h1.add h2).congr_deriv (by ring)
      have hEt₀ : E t₀ = (1 / 2) * m ^ 2 := by
        simp only [E, v, hexp_t₀, hx₀_eq, H_eq_zero_of_le le_rfl, mul_zero, add_zero, m]
      have hE_tendsto : Tendsto E atTop (𝓝 0) := by
        have hexp0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have hF_bound : ∀ t : ℝ, 0 ≤ t → ‖F (Real.exp (-t))‖ ≤ Real.exp (-t) * f u₀ := by
          intro t ht
          have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
          have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg _ hexp_pos.le)]
          calc F (Real.exp (-t))
              ≤ ∫ _ in (0 : ℝ)..Real.exp (-t), f u₀ := by
                refine intervalIntegral.integral_mono_on hexp_pos.le
                  (hfu_cont.intervalIntegrable _ _) intervalIntegrable_const fun s hs => ?_
                exact f_mono (hu_le s ⟨hs.1, le_trans hs.2 hexp_le1⟩)
            _ = Real.exp (-t) * f u₀ := by simp
        have hF_t0 : Tendsto (fun t : ℝ => F (Real.exp (-t))) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using hexp0.mul_const (f u₀))
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          exact hF_bound t ht
        have hH_t0 : Tendsto (fun t : ℝ => Real.exp (-t) * H (v t)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (by simpa using hexp0.mul_const (H u₀))
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
          have hexp_le1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hexp_pos.le (H_nonneg _))]
          exact mul_le_mul_of_nonneg_left
            (H_mono (hu_le _ ⟨hexp_pos.le, hexp_le1⟩)) hexp_pos.le
        have hpart1 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * (F (Real.exp (-t))) ^ 2) atTop (𝓝 0) := by
          simpa using (hF_t0.pow 2).const_mul (1 / 2 : ℝ)
        have hadd := hpart1.add hH_t0
        rw [add_zero] at hadd
        exact hadd
      have hineq : ∀ R : ℝ, 1 ≤ R →
          (1 / 2) * m ^ 2 ≤ Real.exp (-t₀) * Real.exp (Real.exp R) + 2 * Real.exp (-R) * m := by
        intro R hR
        have hfin : ∀ T : ℝ, t₀ ≤ T →
            E t₀ - E T ≤ Real.exp (-t₀) * Real.exp (Real.exp R) + 2 * Real.exp (-R) * m := by
          intro T hT
          have h1 : ∫ t in t₀..T, Real.exp (-t) * H (v t) = E t₀ - E T := by
            have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -E)
              (f' := fun t => Real.exp (-t) * H (v t))
              (fun t ht => by
                rw [Set.uIcc_of_le hT] at ht
                exact (hE_deriv t (lt_of_lt_of_le ht₀_pos ht.1)).neg.congr_deriv (by ring))
              (((Real.continuous_exp.comp continuous_neg).mul
                (H_continuous.comp (hu_cont.comp (Real.continuous_exp.comp continuous_neg)))).intervalIntegrable t₀ T)
            simp only [Pi.neg_apply] at hneg
            linarith
          have h2 : ∫ t in t₀..T, Real.exp (-t) * f (v t) = F (Real.exp (-t₀)) - F (Real.exp (-T)) := by
            have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := -(fun t => F (Real.exp (-t))))
              (f' := fun t => Real.exp (-t) * f (v t))
              (fun t _ => (hFexp_deriv t).neg.congr_deriv (by ring))
              (((Real.continuous_exp.comp continuous_neg).mul
                (hfu_cont.comp (Real.continuous_exp.comp continuous_neg))).intervalIntegrable t₀ T)
            simp only [Pi.neg_apply] at hneg
            linarith
          have h3 : ∫ t in t₀..T, Real.exp (-t) * Real.exp (Real.exp R) =
              Real.exp (Real.exp R) * (Real.exp (-t₀) - Real.exp (-T)) := by
            have hneg := intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := -(fun t => Real.exp (Real.exp R) * Real.exp (-t)))
              (f' := fun t => Real.exp (-t) * Real.exp (Real.exp R))
              (fun t _ => by
                have hd : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
                  simpa using ((hasDerivAt_id t).neg).exp
                exact (hd.const_mul (Real.exp (Real.exp R))).neg.congr_deriv (by ring))
              (((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable t₀ T)
            simp only [Pi.neg_apply] at hneg
            linarith
          have hpt : ∀ t ∈ Set.Icc t₀ T,
              Real.exp (-t) * H (v t) ≤
                Real.exp (-t) * Real.exp (Real.exp R) +
                  2 * Real.exp (-R) * (Real.exp (-t) * f (v t)) := by
            intro t _
            have hexp_pos : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
            have hterm1 : 0 ≤ Real.exp (-t) * Real.exp (Real.exp R) := by positivity
            have hterm2 : 0 ≤ 2 * Real.exp (-R) * (Real.exp (-t) * f (v t)) :=
              mul_nonneg (by positivity) (mul_nonneg hexp_pos (f_nonneg _))
            by_cases hvR : v t ≤ 60 + R
            · have hHle : H (v t) ≤ Real.exp (Real.exp R) := by
                calc H (v t) ≤ H (60 + R) := H_mono hvR
                  _ ≤ Real.exp (Real.exp ((60 + R) - 60)) := H_le_exp_exp (by linarith)
                  _ = Real.exp (Real.exp R) := by ring_nf
              have := mul_le_mul_of_nonneg_left hHle hexp_pos
              linarith
            · have hvR : 60 + R < v t := lt_of_not_ge hvR
              have hHle := H_le_two_exp_neg_mul_f hR hvR.le
              have := mul_le_mul_of_nonneg_left hHle hexp_pos
              linarith
          have hint_H : IntervalIntegrable (fun t => Real.exp (-t) * H (v t)) volume t₀ T :=
            ((Real.continuous_exp.comp continuous_neg).mul
              (H_continuous.comp (hu_cont.comp (Real.continuous_exp.comp continuous_neg)))).intervalIntegrable t₀ T
          have hint_c1 : IntervalIntegrable (fun t => Real.exp (-t) * Real.exp (Real.exp R)) volume t₀ T :=
            ((Real.continuous_exp.comp continuous_neg).mul continuous_const).intervalIntegrable t₀ T
          have hint_c2 : IntervalIntegrable (fun t => 2 * Real.exp (-R) * (Real.exp (-t) * f (v t))) volume t₀ T :=
            (continuous_const.mul ((Real.continuous_exp.comp continuous_neg).mul
              (hfu_cont.comp (Real.continuous_exp.comp continuous_neg)))).intervalIntegrable t₀ T
          have hmono := intervalIntegral.integral_mono_on hT hint_H (hint_c1.add hint_c2) hpt
          rw [h1, intervalIntegral.integral_add hint_c1 hint_c2,
            intervalIntegral.integral_const_mul, h2, h3] at hmono
          have hFT_nonneg : 0 ≤ F (Real.exp (-T)) := hF_nonneg _ (Real.exp_pos _).le
          have hE_part1 : Real.exp (Real.exp R) * (Real.exp (-t₀) - Real.exp (-T)) ≤
              Real.exp (-t₀) * Real.exp (Real.exp R) := by
            have : 0 ≤ Real.exp (Real.exp R) * Real.exp (-T) := by positivity
            linarith
          have hE_part2 : 2 * Real.exp (-R) * (F (Real.exp (-t₀)) - F (Real.exp (-T))) ≤
              2 * Real.exp (-R) * m := by
            rw [hexp_t₀]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        rw [← hEt₀]
        have hlim : Tendsto (fun T : ℝ => E t₀ - E T) atTop (𝓝 (E t₀)) := by
          simpa using tendsto_const_nhds.sub hE_tendsto
        exact le_of_tendsto hlim (by
          filter_upwards [eventually_ge_atTop t₀] with T hT
          exact hfin T hT)
      have hlt60 := energy_bound_lt_60 ht₀_pos hm_nonneg hineq
      linarith
  have hu_pos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < u x := fun x hx =>
    lt_of_lt_of_le hu1_pos (hu_anti hx ⟨by norm_num, le_rfl⟩ hx.2)
  exact ⟨u, hu0, hu_pos, hu_diffOn, hu_deriv0, hu_derivIoc⟩

end OMA.P_mo_300651

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300651.main) := by
  intro hmain
  obtain ⟨M, hM⟩ := hmain OMA.P_mo_300651.f OMA.P_mo_300651.f_nonneg OMA.P_mo_300651.f_mono
    OMA.P_mo_300651.f_convex OMA.P_mo_300651.f_superlinear
  set u₀ : ℝ := max M 0 + 61
  have hu₀ : 61 ≤ u₀ := by
    dsimp [u₀]
    linarith [le_max_right M 0]
  obtain ⟨u, hu0, hu_pos, hu_diff, hu_d0, hu_dIoc⟩ := OMA.P_mo_300651.solution_for_large_initial u₀ hu₀
  have hle : u 0 ≤ M := hM u hu_pos hu_diff hu_d0 hu_dIoc
  rw [hu0] at hle
  dsimp [u₀] at hle
  linarith [le_max_left M 0]
