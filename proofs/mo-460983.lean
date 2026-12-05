import OMAStatements.S_mo_460983

open OMA.S_mo_460983 MeasureTheory
open scoped ENNReal

noncomputable section

private def mask {d n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {O : Set (Point d)} (hO : MeasurableSet O) (f : AmbientL2 d 𝕜 n) :
    AmbientL2 d 𝕜 n :=
  (Lp.memLp f).indicator hO |>.toLp (O.indicator f)

private theorem mask_ae {d n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {O : Set (Point d)} (hO : MeasurableSet O) (f : AmbientL2 d 𝕜 n) :
    mask hO f =ᵐ[volume] O.indicator f :=
  MemLp.coeFn_toLp _

private theorem norm_mask_le {d n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {O : Set (Point d)} (hO : MeasurableSet O) (f : AmbientL2 d 𝕜 n) :
    ‖mask hO f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (mask_ae hO f),
    eLpNorm_indicator_eq_eLpNorm_restrict hO]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

private def maskOperator {d n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {O : Set (Point d)} (hO : MeasurableSet O) :
    AmbientL2 d 𝕜 n →L[𝕜] AmbientL2 d 𝕜 n :=
  LinearMap.mkContinuous
    { toFun := mask hO
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [mask_ae hO (f + g), mask_ae hO f, mask_ae hO g,
          Lp.coeFn_add f g, Lp.coeFn_add (mask hO f) (mask hO g)]
            with x hfg hf hg hsum hmaskSum
        rw [hfg, hmaskSum]
        change O.indicator (⇑(f + g)) x = mask hO f x + mask hO g x
        rw [hf, hg]
        by_cases hx : x ∈ O
        · simpa only [Set.indicator_of_mem hx, Pi.add_apply] using hsum
        · simp only [Set.indicator_of_notMem hx, zero_add]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [mask_ae hO (c • f), mask_ae hO f,
          Lp.coeFn_smul c f, Lp.coeFn_smul c (mask hO f)]
            with x hcf hf hmul hmaskMul
        change mask hO (c • f) x = (c • mask hO f) x
        rw [hcf, hmaskMul]
        change O.indicator (⇑(c • f)) x = c • mask hO f x
        rw [hf]
        by_cases hx : x ∈ O
        · simpa only [Set.indicator_of_mem hx, Pi.smul_apply] using hmul
        · simp only [Set.indicator_of_notMem hx, smul_zero] }
    1 (fun f ↦ by
      change ‖mask hO f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using norm_mask_le hO f)

private theorem restrict_mask {d n : ℕ} {𝕜 : Type} [RCLike 𝕜]
    {O : Set (Point d)} (hO : MeasurableSet O) (f : AmbientL2 d 𝕜 n) :
    restrictTo O 𝕜 (maskOperator hO f) = restrictTo O 𝕜 f := by
  apply Lp.ext
  change LpToLpRestrictCLM _ _ 𝕜 volume 2 O (mask hO f) =ᵐ[volume.restrict O]
    LpToLpRestrictCLM _ _ 𝕜 volume 2 O f
  filter_upwards [LpToLpRestrictCLM_coeFn 𝕜 O (mask hO f),
    LpToLpRestrictCLM_coeFn 𝕜 O f, ae_restrict_of_ae (mask_ae hO f),
    indicator_ae_eq_restrict (f := (f : Point d → Fiber 𝕜 n)) hO]
      with x hmasked hplain hmask hind
  exact hmasked.trans (hmask.trans (hind.trans hplain.symm))

theorem OMA.solution : type_of% @OMA.S_mo_460983.main := by
  intro d n m O hO 𝕜 _ b g _ _ R hR
  let hmeas := hO.1.measurableSet
  refine ⟨ContinuousLinearMap.id 𝕜 _, maskOperator hmeas,
    ContinuousLinearMap.norm_id_le, ?_, rfl, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖mask hmeas f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using norm_mask_le hmeas f
  · exact hR
  · intro f
    rw [restrict_mask hmeas f]
    exact hR (restrictTo O 𝕜 f)
  · exact mask_ae hmeas
