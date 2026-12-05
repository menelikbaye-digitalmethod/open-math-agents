import OMAStatements.S_mo_369299
import Mathlib

open OMA.S_mo_369299

namespace OMA.P_mo_369299

open Set Filter Topology
open scoped NNReal

/-- Fundamental theorem of calculus for an integral equation read along `projIcc`. -/
theorem deriv_proj {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {τ : ℝ} (hτ : 0 < τ) (φ : Icc (0 : ℝ) τ → F) (x0 : F) (G : ℝ → F) (hG : Continuous G)
    (h : ∀ t : Icc (0 : ℝ) τ, φ t = x0 + ∫ s in (0 : ℝ)..(t : ℝ), G s) (r : ℝ) (hr : r ∈ Ico 0 τ) :
    HasDerivWithinAt (fun r => φ (projIcc 0 τ hτ.le r)) (G r) (Ici r) r := by
  have hD : HasDerivAt (fun u => x0 + ∫ s in (0 : ℝ)..u, G s) (G r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt).const_add x0
  refine hD.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · have : Ico r τ ∈ 𝓝[Ici r] r := Ico_mem_nhdsGE hr.2
    filter_upwards [this] with u hu
    have hu' : u ∈ Icc 0 τ := ⟨hr.1.trans hu.1, hu.2.le⟩
    rw [h, projIcc_of_mem _ hu']
  · have hr' : r ∈ Icc 0 τ := ⟨hr.1, hr.2.le⟩
    rw [h, projIcc_of_mem _ hr']

theorem gb_le (K : ℝ≥0) (ε x : ℝ) (hε : 0 ≤ ε) (hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * Real.exp (K * x) := by
  unfold gronwallBound
  split_ifs with hK
  · rw [hK]; simp
  · have hKp : 0 < (K : ℝ) := lt_of_le_of_ne K.2 (Ne.symm hK)
    have h1 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have := Real.add_one_le_exp (-(K * x))
      have he : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (K * x)]
    have h2 : ε / K * (Real.exp (K * x) - 1) ≤ ε / K * (K * x * Real.exp (K * x)) :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg hε hKp.le)
    have h3 : ε / K * (K * x * Real.exp (K * x)) = ε * x * Real.exp (K * x) := by
      field_simp
    simp only [zero_mul, zero_add]
    linarith

end OMA.P_mo_369299

open OMA.P_mo_369299 Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_369299.main := by
  intro E _ _ _ τ hτ v hLip hC1 hcont X Y c hX hY x
  obtain ⟨K, hK⟩ := hLip
  have hvc : Continuous v := hK.continuous
  have hc : Continuous c := continuous_projIcc
  let Dv : Icc (0 : ℝ) τ → E → (E →L[ℝ] E) := fun s z => fderiv ℝ (fun z => v z s) z
  -- uniform differentiability along the trajectory
  have unif : ∀ ε' > 0, ∃ η > 0, ∀ (s : Icc (0 : ℝ) τ) (w : E), ‖w‖ < η →
      ‖v (X x s + w) s - v (X x s) s - Dv s (X x s) w‖ ≤ ε' * ‖w‖ := by
    intro ε' hε'
    have hf : Continuous (Function.uncurry fun (w : E) (s : Icc (0 : ℝ) τ) => Dv s (X x s + w)) :=
      hcont.comp (continuous_snd.prodMk (((X x).continuous.comp continuous_snd).add continuous_fst))
    obtain ⟨V, hV, hV'⟩ := IsCompact.mem_uniformity_of_prod (k := univ) isCompact_univ
      hf.continuousOn (mem_univ (0 : E)) (Metric.dist_mem_uniformity hε')
    rw [nhdsWithin_univ] at hV
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨η, hη, fun s w hw => ?_⟩
    have hd : ∀ z ∈ Metric.ball (X x s) η,
        HasFDerivWithinAt (fun z => v z s) (Dv s z) (Metric.ball (X x s) η) z := fun z _ =>
      (((hC1 s).differentiable one_ne_zero) z).hasFDerivAt.hasFDerivWithinAt
    have hb : ∀ z ∈ Metric.ball (X x s) η, ‖Dv s z - Dv s (X x s)‖ ≤ ε' := by
      intro z hz
      have hz' : z - X x s ∈ V := hball (by simpa [dist_eq_norm] using hz)
      have := hV' _ hz' s (mem_univ _)
      simp only [Set.mem_ofPred_eq, add_sub_cancel, add_zero] at this
      rw [← dist_eq_norm]; exact this.le
    have hw' : X x s + w ∈ Metric.ball (X x s) η := by simpa [dist_eq_norm] using hw
    have := (convex_ball (X x s) η).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd hb
      (Metric.mem_ball_self hη) hw'
    simpa using this
  -- the candidate derivative
  set M : ℝ := ‖Y x‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg (Y x)
  let Dlin : E →ₗ[ℝ] C(Icc (0 : ℝ) τ, E) :=
    { toFun := fun h => ⟨fun t => Y x t h, (Y x).continuous.clm_apply continuous_const⟩
      map_add' := fun h1 h2 => by ext t; simp
      map_smul' := fun a h => by ext t; simp }
  have hYb : ∀ (t : Icc (0 : ℝ) τ) (h : E), ‖Y x t h‖ ≤ M * ‖h‖ := fun t h =>
    ((Y x t).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right ((Y x).norm_coe_le_norm t) (norm_nonneg h))
  let D : E →L[ℝ] C(Icc (0 : ℝ) τ, E) := Dlin.mkContinuous M (fun h =>
    (ContinuousMap.norm_le _ (by positivity)).2 fun t => hYb t h)
  refine ⟨D, ?_, fun h t => rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  set B : ℝ := τ * Real.exp (K * τ) with hB
  have hB0 : 0 ≤ B := by positivity
  set ε' : ℝ := ε / ((M + 1) * (B + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨η, hη, hunif⟩ := unif ε' hε'0
  have hball : Metric.ball (0 : E) (η / (M + 1)) ∈ 𝓝 (0 : E) :=
    Metric.ball_mem_nhds 0 (by positivity)
  filter_upwards [hball] with h hh
  have hh' : ‖h‖ < η / (M + 1) := by simpa using hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  -- the ODE comparison
  have hv : ∀ r, LipschitzWith K (fun z => v z (c r)) := fun r =>
    LipschitzWith.of_dist_le_mul fun a b =>
      (ContinuousMap.dist_apply_le_dist (c r)).trans (hK.dist_le_mul a b)
  have hGX : ∀ x' : E, Continuous (fun s : ℝ => v (X x' (c s)) (c s)) := fun x' =>
    continuous_eval.comp ((hvc.comp ((X x').continuous.comp hc)).prodMk hc)
  have hGY : Continuous (fun s : ℝ => (Dv (c s) (X x (c s))).comp (Y x (c s))) :=
    (hcont.comp (hc.prodMk ((X x).continuous.comp hc))).clm_comp ((Y x).continuous.comp hc)
  have hf' : ∀ r ∈ Ico (0 : ℝ) τ, HasDerivWithinAt (fun r => X (x + h) (c r))
      (v (X (x + h) (c r)) (c r)) (Ici r) r := fun r hr =>
    deriv_proj hτ (X (x + h)) (x + h) _ (hGX (x + h)) (hX (x + h)) r hr
  have hgY : ∀ r ∈ Ico (0 : ℝ) τ, HasDerivWithinAt (fun r => Y x (c r))
      ((Dv (c r) (X x (c r))).comp (Y x (c r))) (Ici r) r := fun r hr =>
    deriv_proj hτ (Y x) (ContinuousLinearMap.id ℝ E) _ hGY (hY x) r hr
  have hg' : ∀ r ∈ Ico (0 : ℝ) τ, HasDerivWithinAt (fun r => X x (c r) + Y x (c r) h)
      (v (X x (c r)) (c r) + Dv (c r) (X x (c r)) (Y x (c r) h)) (Ici r) r := fun r hr =>
    (deriv_proj hτ (X x) x _ (hGX x) (hX x) r hr).add
      ((ContinuousLinearMap.apply ℝ E h).hasFDerivAt.comp_hasDerivWithinAt r (hgY r hr))
  have gb : ∀ r ∈ Ico (0 : ℝ) τ, dist (v (X x (c r)) (c r) + Dv (c r) (X x (c r)) (Y x (c r) h))
      (v (X x (c r) + Y x (c r) h) (c r)) ≤ ε' * (M * ‖h‖) := by
    intro r _
    have hw : ‖Y x (c r) h‖ < η := by
      calc ‖Y x (c r) h‖ ≤ M * ‖h‖ := hYb _ h
        _ ≤ (M + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
        _ < η := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < M + 1)).mp hh'
          linarith
    have := hunif (c r) (Y x (c r) h) hw
    rw [dist_eq_norm]
    calc _ = ‖v (X x (c r) + Y x (c r) h) (c r) - v (X x (c r)) (c r)
          - Dv (c r) (X x (c r)) (Y x (c r) h)‖ := by
            rw [← norm_neg]; congr 1; abel
      _ ≤ ε' * ‖Y x (c r) h‖ := this
      _ ≤ ε' * (M * ‖h‖) := mul_le_mul_of_nonneg_left (hYb _ h) hε'0.le
  have h0 : c 0 = ⟨0, le_rfl, hτ.le⟩ := projIcc_of_mem _ ⟨le_rfl, hτ.le⟩
  have ha : dist (X (x + h) (c 0)) (X x (c 0) + Y x (c 0) h) ≤ 0 := by
    rw [hX (x + h), hX x, hY x, h0]
    simp
  have key := dist_le_of_approx_trajectories_ODE (v := fun r z => v z (c r)) (K := K)
    (f := fun r => X (x + h) (c r)) (g := fun r => X x (c r) + Y x (c r) h)
    (f' := fun r => v (X (x + h) (c r)) (c r))
    (g' := fun r => v (X x (c r)) (c r) + Dv (c r) (X x (c r)) (Y x (c r) h))
    (εf := 0) (εg := ε' * (M * ‖h‖)) (δ := 0) (a := 0) (b := τ) hv
    ((X (x + h)).continuous.comp hc).continuousOn hf' (fun r _ => by simp)
    (((X x).continuous.comp hc).add ((Y x).continuous.comp hc |>.clm_apply continuous_const)).continuousOn
    hg' gb ha t.1 t.2
  have hct : c t.1 = t := projIcc_val _ t
  simp only [hct, sub_zero, zero_add] at key
  have hgb := gb_le K (ε' * (M * ‖h‖)) t.1 (by positivity) t.2.1
  have ht1 : (t : ℝ) * Real.exp (K * t) ≤ B := by
    rw [hB]
    exact mul_le_mul t.2.2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 K.2))
      (Real.exp_pos _).le hτ.le
  have hfin : ε' * (M * ‖h‖) * t * Real.exp (K * t) ≤ ε * ‖h‖ := by
    have e1 : ε' * (M * ‖h‖) * t * Real.exp (K * t) = ε' * M * ‖h‖ * ((t : ℝ) * Real.exp (K * t)) := by
      ring
    have e2 : ε' * ((M + 1) * (B + 1)) = ε := by
      rw [hε']; field_simp
    rw [e1]
    have hMB : M * ((t : ℝ) * Real.exp (K * t)) ≤ (M + 1) * (B + 1) := by
      nlinarith [ht1, mul_nonneg hM0 (mul_nonneg t.2.1 (Real.exp_pos (K * (t : ℝ))).le)]
    calc ε' * M * ‖h‖ * ((t : ℝ) * Real.exp (K * t))
        = ε' * (M * ((t : ℝ) * Real.exp (K * t))) * ‖h‖ := by ring
      _ ≤ ε' * ((M + 1) * (B + 1)) * ‖h‖ := by
          gcongr
      _ = ε * ‖h‖ := by rw [e2]
  have : ‖(X (x + h) - X x - D h) t‖ = dist (X (x + h) t) (X x t + Y x t h) := by
    rw [dist_eq_norm]
    simp only [ContinuousMap.sub_apply]
    congr 1
    show X (x + h) t - X x t - Y x t h = _
    abel
  rw [this]
  linarith
