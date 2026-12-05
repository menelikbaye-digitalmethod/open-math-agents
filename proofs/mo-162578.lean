import OMAStatements.S_mo_162578

open Filter Set OMA.S_mo_162578
open scoped Manifold Topology ContDiff

private theorem curve_derivative_in_axes (c : ℝ → ℝ × ℝ) (h₀ : c 0 = 0)
    (hAxes : ∀ t, inAxes (c t)) (v : ℝ × ℝ) (hv : HasDerivAt c v 0) :
    inAxes v := by
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (c t - c 0)) (𝓝[≠] (0 : ℝ)) (𝓝 v) :=
    by simpa only [zero_add] using hv.tendsto_slope_zero
  have hfst := continuous_fst.continuousAt.tendsto.comp hs
  have hsnd := continuous_snd.continuousAt.tendsto.comp hs
  have ht := hfst.mul hsnd
  have ho : (fun t : ℝ => (t⁻¹ • (c t - c 0)).1 * (t⁻¹ • (c t - c 0)).2) = fun _ => 0 := by
    funext t
    have hz := hAxes t
    change (c t).1 * (c t).2 = 0 at hz
    rcases mul_eq_zero.mp hz with hl | hr
    · simp [h₀, hl]
    · simp [h₀, hr]
  change Tendsto (fun t : ℝ => (t⁻¹ • (c t - c 0)).1 * (t⁻¹ • (c t - c 0)).2)
    (𝓝[≠] (0 : ℝ)) (𝓝 (v.1 * v.2)) at ht
  rw [ho] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private theorem obstruction_in_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E → ℝ × ℝ) (A B : ℝ → E) (x : E)
    (hP : DifferentiableAt ℝ P x) (hA : DifferentiableAt ℝ A 0) (hB : DifferentiableAt ℝ B 0)
    (hA₀ : A 0 = x) (hB₀ : B 0 = x) (hP₀ : P x = 0)
    (hAxes : ∀ z, inAxes (P z))
    (hPA : P ∘ A =ᶠ[𝓝 0] fun t => (t, 0))
    (hPB : P ∘ B =ᶠ[𝓝 0] fun t => (0, t)) : False := by
  let L : E →L[ℝ] ℝ × ℝ := fderiv ℝ P x
  let u := fderiv ℝ A 0 1
  let v := fderiv ℝ B 0 1
  have hPL : HasFDerivAt P L x := hP.hasFDerivAt
  have hLeft : HasFDerivAt (fun t : ℝ => (t, (0 : ℝ))) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).hasFDerivAt
  have hRight : HasFDerivAt (fun t : ℝ => ((0 : ℝ), t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
  have hLA : L u = (1, 0) := by
    have hQ : HasFDerivAt P L (A 0) := hA₀.symm ▸ hPL
    have hQ' := (hQ.comp 0 hA.hasFDerivAt).congr_of_eventuallyEq hPA.symm
    exact congrArg (fun D : ℝ →L[ℝ] ℝ × ℝ => D 1) (hQ'.unique hLeft)
  have hLB : L v = (0, 1) := by
    have hQ : HasFDerivAt P L (B 0) := hB₀.symm ▸ hPL
    have hQ' := (hQ.comp 0 hB.hasFDerivAt).congr_of_eventuallyEq hPB.symm
    exact congrArg (fun D : ℝ →L[ℝ] ℝ × ℝ => D 1) (hQ'.unique hRight)
  let c (t : ℝ) := P (x + t • (u + v))
  have h₀ : c 0 = 0 := by simpa [c] using hP₀
  have hLine : HasDerivAt (fun t : ℝ => x + t • (u + v)) (u + v) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (u + v)).const_add x)
  have hPL' : HasFDerivAt P L (x + (0 : ℝ) • (u + v)) := by simpa using hPL
  have hc : HasDerivAt c (L (u + v)) 0 :=
    hPL'.comp_hasDerivAt 0 hLine
  have hV : L (u + v) = ((1 : ℝ), (1 : ℝ)) := by simp [map_add, hLA, hLB]
  have hBad := curve_derivative_in_axes c h₀ (fun t => hAxes _) (L (u + v)) hc
  rw [hV] at hBad
  norm_num [inAxes] at hBad

private theorem plot_equalizer_impossible {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Q] [ChartedSpace E Q] (p : Q → ℝ × ℝ) :
    ¬ PlotEqualizer E p := by
  rintro ⟨hp, hAxes, hLift⟩
  have hpInj : Function.Injective p := by
    intro x y he
    have H := hLift (fun _ => p x) contDiff_const (fun _ => hAxes x)
    have hx : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (fun _ : ℝ => x) ∧
        p ∘ (fun _ : ℝ => x) = fun _ => p x :=
      ⟨contMDiff_const, rfl⟩
    have hy : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ (fun _ : ℝ => y) ∧
        p ∘ (fun _ : ℝ => y) = fun _ => p x :=
      ⟨contMDiff_const, funext fun _ => he.symm⟩
    exact congrFun (H.unique hx hy) 0
  have hL : ContDiff ℝ ∞ (fun t : ℝ => (t, (0 : ℝ))) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).contDiff
  have hR : ContDiff ℝ ∞ (fun t : ℝ => ((0 : ℝ), t)) :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).contDiff
  obtain ⟨a, ⟨ha, haP⟩, _⟩ := hLift _ hL (by simp [inAxes])
  obtain ⟨b, ⟨hb, hbP⟩, _⟩ := hLift _ hR (by simp [inAxes])
  let q := a 0
  have hq : p q = 0 := congrFun haP 0
  have hbq : b 0 = q := hpInj ((congrFun hbP 0).trans hq.symm)
  let e := extChartAt (𝓘(ℝ, E)) q
  let A (t : ℝ) := e (a t)
  let B (t : ℝ) := e (b t)
  let P (x : E) := p (e.symm x)
  have he : q ∈ e.source := mem_extChartAt_source _
  have hsource : e.source ∈ 𝓝 q := extChartAt_source_mem_nhds _
  have hP : DifferentiableAt ℝ P (e q) := by
    have h := (hp q).differentiableWithinAt_writtenInExtChartAt
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id] at h
    simp only [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ,
      PartialEquiv.refl_coe, Function.id_comp] at h
    exact h
  have hcurve (u : ℝ → Q) (hu : ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, E)) ∞ u) :
      DifferentiableAt ℝ (fun t => extChartAt (𝓘(ℝ, E)) (u 0) (u t)) 0 := by
    have hu' := hu.mdifferentiable (by simp)
    have h := (hu' 0).differentiableWithinAt_writtenInExtChartAt
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id] at h
    simp only [modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ,
      PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.comp_id] at h
    exact h
  have hA : DifferentiableAt ℝ A 0 := hcurve a ha
  have hB : DifferentiableAt ℝ B 0 := by
    simpa only [B, e, hbq] using hcurve b hb
  have hP₀ : P (e q) = 0 := by
    change p (e.symm (e q)) = 0
    rw [e.left_inv he, hq]
  have hPA : P ∘ A =ᶠ[𝓝 0] fun t => (t, 0) := by
    have hne : a ⁻¹' e.source ∈ 𝓝 0 :=
      ha.continuous.continuousAt.preimage_mem_nhds hsource
    filter_upwards [hne] with t ht
    change p (e.symm (e (a t))) = (t, 0)
    rw [e.left_inv ht]
    exact congrFun haP t
  have hPB : P ∘ B =ᶠ[𝓝 0] fun t => (0, t) := by
    have hne : b ⁻¹' e.source ∈ 𝓝 0 := hb.continuous.continuousAt.preimage_mem_nhds (hbq.symm ▸ hsource)
    filter_upwards [hne] with t ht
    change p (e.symm (e (b t))) = (0, t)
    rw [e.left_inv ht]
    exact congrFun hbP t
  exact obstruction_in_chart P A B (e q) hP hA hB rfl (congrArg e hbq) hP₀ (fun x => hAxes _) hPA hPB

open CategoryTheory CategoryTheory.Limits

private theorem criterion (C J : Type) [Category C] [Category J] (D : J ⥤ C) :
    HasLimit D ↔ D.cones.IsRepresentable := by
  constructor
  · intro h
    let _ := h
    exact (limit.isLimit D).representableBy.isRepresentable
  · intro h
    let _ := h
    exact HasLimit.mk ⟨_, IsLimit.ofRepresentableBy D.cones.representableBy⟩

theorem OMA.solution : type_of% @OMA.S_mo_162578.main := by
  refine ⟨fun _ _ _ _ _ _ p => plot_equalizer_impossible p, ⟨?_, ?_⟩, criterion⟩
  · intro T f
    constructor
    · intro h
      funext x
      have H := h x
      rw [pow_two] at H
      exact (mul_eq_zero.mp H).elim id id
    · rintro rfl x
      norm_num
  · simpa using (hasDerivAt_pow (n := 2) (x := (0 : ℝ)))
