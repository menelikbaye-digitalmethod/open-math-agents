import OMAStatements.S_mo_478387

-- Problem: mo-478387 (statement written in this run, statements/mo-478387.lean)
-- Credit: @julianibarz

open MeasureTheory Set Filter
open scoped unitInterval ENNReal Topology BigOperators

namespace KernelExample

private theorem unitAtomless : OMA.S_mo_478387.Atomless (volume : Measure I) := by
  classical
  intro s hs hpos
  have hex (x : I) : ∃ U : Set I, x ∈ U ∧ IsOpen U ∧ volume U < volume s := by
    obtain ⟨U, hsub, ho, hm⟩ := ({x} : Set I).exists_isOpen_lt_of_lt (μ := volume)
      (volume s) (by simp [hpos])
    exact ⟨U, hsub (mem_singleton x), ho, hm⟩
  choose U hx ho hm using hex
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  by_contra! h
  have hz (i : I) : volume (s ∩ U i) = 0 := by
    by_contra hne
    exact (measure_mono inter_subset_right |>.trans_lt (hm i)).not_ge
      (h _ (hs.inter (ho i).measurableSet) inter_subset_left (pos_iff_ne_zero.mpr hne))
  have hzero : volume (⋃ i ∈ (F : Set I), s ∩ U i) = 0 :=
    (measure_biUnion_null_iff F.finite_toSet.countable).mpr (fun i _ => hz i)
  have hsub : s ⊆ ⋃ i ∈ (F : Set I), s ∩ U i := by
    intro x hxs
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hF (mem_univ x))
    obtain ⟨hiF, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiF, hxs, hxi⟩⟩
  exact hpos.not_ge ((measure_mono hsub).trans_eq hzero)

private noncomputable def label (y : I) : ℕ :=
  Nat.floor (y.1⁻¹) - 1

private theorem labelMeasurable : Measurable label :=
  (measurable_of_countable (fun n : ℕ => n - 1)).comp
    (Nat.measurable_floor.comp measurable_subtype_coe.inv)

private theorem labelPositive (n : ℕ) : 0 < (volume : Measure I) (label ⁻¹' {n}) := by
  let pt (m : ℕ) : I := ⟨((m : ℝ) + 1)⁻¹, by
    constructor
    · positivity
    · exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])⟩
  have hpt : (pt (n+1) : ℝ) < (pt n : ℝ) :=
    (inv_lt_inv₀ (by positivity) (by positivity)).2 (by push_cast; linarith)
  have hsub : Ioo (pt (n+1)) (pt n) ⊆ label ⁻¹' {n} := by
    intro y hy
    have hypos : 0 < (y : ℝ) := lt_trans (show 0 < (pt (n+1) : ℝ) by dsimp [pt]; positivity) hy.1
    have hlow : ((n : ℝ) + 1) ≤ (y : ℝ)⁻¹ := by
      have hh : (y : ℝ) < ((n : ℝ) + 1)⁻¹ := hy.2
      have h := (inv_lt_inv₀
        (show 0 < ((n : ℝ) + 1)⁻¹ by positivity) hypos).2 hh
      simpa using h.le
    have hupp : (y : ℝ)⁻¹ < ((n : ℝ) + 1) + 1 := by
      have hh : (((n+1 : ℕ) : ℝ) + 1)⁻¹ < (y : ℝ) := hy.1
      have h := (inv_lt_inv₀ hypos
        (show 0 < (((n+1 : ℕ) : ℝ) + 1)⁻¹ by positivity)).2 hh
      simpa using h
    have hf : Nat.floor ((y : ℝ)⁻¹) = n + 1 :=
      (Nat.floor_eq_iff (by positivity)).2 (by push_cast; exact ⟨hlow, hupp⟩)
    simp [label, hf]
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [unitInterval.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hpt)

private noncomputable abbrev E := Lp ℝ 1 (volume : Measure I)

private theorem separableE : TopologicalSpace.SeparableSpace E :=
  (ContinuousMap.toLp_denseRange ℝ (volume : Measure I) ℝ
    (p := 1) ENNReal.one_ne_top).separableSpace
      (ContinuousMap.toLp 1 (volume : Measure I) ℝ).continuous

private theorem denseColumns :
    ∃ d : ℕ → Metric.closedBall (0 : E) 1, DenseRange d := by
  let := separableE
  let : Nonempty (Metric.closedBall (0 : E) 1) :=
    ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  exact ⟨TopologicalSpace.denseSeq _, TopologicalSpace.denseRange_denseSeq _⟩

section Kernel

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure ν]
  {k : X × Y → ℝ}

private theorem kernelProduct [IsFiniteMeasure μ]
    (hm : Measurable k) (hi : ∀ y, Integrable (fun x => k (x, y)) μ)
    (hb : ∀ y, (∫ x, ‖k (x, y)‖ ∂μ) ≤ 1) {g : Y → ℝ} (hg : Integrable g ν) :
    Integrable (fun z : X × Y => g z.2 * k z) (μ.prod ν) := by
  have hme : AEStronglyMeasurable (fun z : X × Y => g z.2 * k z) (μ.prod ν) :=
    hg.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable
  refine (integrable_prod_iff' hme).2 ⟨Eventually.of_forall ?_, ?_⟩
  · intro y
    change Integrable (fun x => g y * k (x, y)) μ
    exact (hi y).const_mul (g y)
  apply hg.norm.mono hme.norm.prod_swap.integral_prod_right'
  filter_upwards with y
  change ‖∫ x, ‖g y * k (x, y)‖ ∂μ‖ ≤ ‖‖g y‖‖
  have hn : 0 ≤ ∫ x, ‖g y * k (x, y)‖ ∂μ :=
    integral_nonneg (fun _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (norm_nonneg (g y))]
  simp_rw [norm_mul]
  rw [integral_const_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb y)

private noncomputable def kernelValue
    (h : ∀ g : Lp ℝ 1 ν, Integrable (fun z : X × Y => g z.2 * k z) (μ.prod ν))
    (g : Lp ℝ 1 ν) : Lp ℝ 1 μ :=
  (memLp_one_iff_integrable.mpr (h g).integral_prod_left).toLp _

private theorem kernelValueAE
    (h : ∀ g : Lp ℝ 1 ν, Integrable (fun z : X × Y => g z.2 * k z) (μ.prod ν))
    (g : Lp ℝ 1 ν) :
    (kernelValue h g : X → ℝ) =ᵐ[μ] fun x => ∫ y, g y * k (x, y) ∂ν :=
  MemLp.coeFn_toLp _

private noncomputable def kernelLinear [IsFiniteMeasure μ]
    (h : ∀ g : Lp ℝ 1 ν, Integrable (fun z : X × Y => g z.2 * k z) (μ.prod ν)) :
    Lp ℝ 1 ν →ₗ[ℝ] Lp ℝ 1 μ where
  toFun := kernelValue h
  map_add' f g := by
    apply Lp.ext
    filter_upwards [kernelValueAE h (f + g), kernelValueAE h f, kernelValueAE h g,
      (h f).prod_right_ae, (h g).prod_right_ae,
      Lp.coeFn_add (kernelValue h f) (kernelValue h g)] with x hfg hf hg hfi hgi hs
    rw [hfg, hs]
    change _ = kernelValue h f x + kernelValue h g x
    rw [hf, hg, ← integral_add hfi hgi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with y hy
    change (f + g) y = f y + g y at hy
    rw [hy, add_mul]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [kernelValueAE h (c • f), kernelValueAE h f,
      Lp.coeFn_smul c (kernelValue h f)] with x hcf hf hs
    rw [hcf]
    change _ = (c • kernelValue h f) x
    rw [hs]
    change _ = c * kernelValue h f x
    rw [hf, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with y hy
    change (c • f) y = c * f y at hy
    rw [hy, mul_assoc]

private theorem kernelNorm [IsFiniteMeasure μ]
    (h : ∀ g : Lp ℝ 1 ν, Integrable (fun z : X × Y => g z.2 * k z) (μ.prod ν))
    (hb : ∀ y, (∫ x, ‖k (x, y)‖ ∂μ) ≤ 1) (g : Lp ℝ 1 ν) :
    ‖kernelValue h g‖ ≤ ‖g‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm g]
  have he : (fun x => ‖kernelValue h g x‖) =ᵐ[μ]
      fun x => ‖∫ y, g y * k (x, y) ∂ν‖ :=
    (kernelValueAE h g).mono fun _ hx => congrArg (fun r : ℝ => ‖r‖) hx
  rw [integral_congr_ae he]
  calc
    (∫ x, ‖∫ y, g y * k (x, y) ∂ν‖ ∂μ) ≤
        ∫ x, ∫ y, ‖g y * k (x, y)‖ ∂ν ∂μ :=
      integral_mono (h g).integral_prod_left.norm (h g).integral_norm_prod_left
        (fun x => norm_integral_le_integral_norm _)
    _ = ∫ y, ∫ x, ‖g y * k (x, y)‖ ∂μ ∂ν := by
      exact integral_integral_swap (h g).norm
    _ ≤ ∫ y, ‖g y‖ ∂ν := by
      apply integral_mono (h g).integral_norm_prod_right (L1.integrable_coeFn g).norm
      intro y
      simp_rw [norm_mul]
      rw [integral_const_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb y)

private theorem kernelOperator [IsFiniteMeasure μ]
    (hm : Measurable k) (hi : ∀ y, Integrable (fun x => k (x, y)) μ)
    (hb : ∀ y, (∫ x, ‖k (x, y)‖ ∂μ) ≤ 1) :
    Integrable k (μ.prod ν) ∧
    ∃ T : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ,
      ∀ g : Lp ℝ 1 ν, (∀ᵐ x ∂μ, Integrable (fun y => g y * k (x, y)) ν) ∧
        (T g : X → ℝ) =ᵐ[μ] fun x => ∫ y, g y * k (x, y) ∂ν := by
  let H (g : Lp ℝ 1 ν) := kernelProduct hm hi hb (L1.integrable_coeFn g)
  have hk : Integrable k (μ.prod ν) := by
    simpa using kernelProduct hm hi hb (integrable_const (μ := ν) (1 : ℝ))
  refine ⟨hk, (kernelLinear H).mkContinuous 1 ?_, ?_⟩
  · intro g
    change ‖kernelValue H g‖ ≤ 1 * ‖g‖
    simpa only [one_mul] using kernelNorm H hb g
  · intro g
    exact ⟨(H g).prod_right_ae, kernelValueAE H g⟩

end Kernel

private theorem surjectiveOfApprox {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F)
    (ha : ∀ y, ∃ x, ‖y - T x‖ ≤ (1/2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ ‖y‖) :
    Function.Surjective T := by
  classical
  choose g hg using ha
  let h (y : F) := y - T (g y)
  intro y
  have hn : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1/2 : ℝ)^n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact ((hg _).1).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  let u (n : ℕ) := g (h^[n] y)
  have su : Summable u := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hg _).2.trans (hn n))
    exact summable_geometric_two.mul_right ‖y‖
  refine ⟨∑' n, u n, ?_⟩
  have heq : ∀ n : ℕ, T (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, T.map_add, ih, Function.iterate_succ_apply']
      simp only [h, u, sub_sub_eq_add_sub]
      abel
  have ht : Tendsto (fun n => h^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hn ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1)).mul (tendsto_const_nhds (x := ‖y‖))
  have hs : Tendsto (fun n : ℕ => T (∑ i ∈ Finset.range n, u i)) atTop
      (𝓝 (T (∑' n, u n))) :=
    (T.continuous.tendsto _).comp su.hasSum.tendsto_sum_nat
  simp only [heq] at hs
  exact tendsto_nhds_unique hs
    (by simpa only [sub_zero] using (tendsto_const_nhds (x := y)).sub ht)

private theorem surjectiveOfColumns {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (d : ℕ → Metric.closedBall (0 : F) 1) (hd : DenseRange d)
    (hl : ∀ n, ∃ x, T x = (d n : F) ∧ ‖x‖ ≤ 1) : Function.Surjective T := by
  apply surjectiveOfApprox T
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨0, by simp⟩
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let v : F := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖‖y‖⁻¹‖ * ‖y‖ from norm_smul _ _, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact inv_mul_cancel₀ hp.ne'
  let w : Metric.closedBall (0 : F) 1 :=
    ⟨v, by simp only [Metric.mem_closedBall, dist_zero_right, hv, le_rfl]⟩
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hd w (1/2) (by norm_num)
  change dist v (d n : F) < (1/2 : ℝ) at hn
  obtain ⟨x, hx, hnx⟩ := hl n
  have hrescale : ‖y‖ • v = y := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  refine ⟨‖y‖ • x, ?_, ?_⟩
  · have he : y - ‖y‖ • (d n : F) = ‖y‖ • (v - (d n : F)) := by
      rw [smul_sub, hrescale]
    rw [T.map_smul, hx, he, norm_smul, Real.norm_of_nonneg hp.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hn.le) hp.le
  · rw [norm_smul, Real.norm_of_nonneg hp.le]
    exact mul_le_of_le_one_right hp.le hnx

private theorem kernelOnInterval :
    ∃ k : I × I → ℝ, Integrable k ((volume : Measure I).prod volume) ∧
      ∃ T : E →L[ℝ] E,
        (∀ g : E,
          (∀ᵐ x ∂(volume : Measure I), Integrable (fun y => g y * k (x, y)) volume) ∧
            (T g : I → ℝ) =ᵐ[(volume : Measure I)] fun x => ∫ y, g y * k (x, y)) ∧
        Function.Surjective T := by
  obtain ⟨d, hd⟩ := denseColumns
  let k (z : I × I) : ℝ := (d (label z.2) : E) z.1
  have km : Measurable k := by
    have h : Measurable (fun z : I × ℕ => (d z.2 : E) z.1) :=
      measurable_from_prod_countable_left (fun n => (Lp.stronglyMeasurable (d n : E)).measurable)
    exact h.comp (measurable_fst.prodMk (labelMeasurable.comp measurable_snd))
  obtain ⟨hk, T, hT⟩ :=
    kernelOperator (μ := (volume : Measure I)) (ν := (volume : Measure I)) km
      (fun y => L1.integrable_coeFn (d (label y) : E))
      (fun y => by
        change (∫ x, ‖(d (label y) : E) x‖) ≤ 1
        rw [← L1.norm_eq_integral_norm]
        simpa only [Metric.mem_closedBall, dist_zero_right] using (d (label y)).property)
  refine ⟨k, hk, T, hT, surjectiveOfColumns T d hd ?_⟩
  intro n
  let s : Set I := label ⁻¹' {n}
  let μ : Measure I := volume
  have hms : MeasurableSet s := labelMeasurable (measurableSet_singleton n)
  have hm : 0 < μ.real s := ENNReal.toReal_pos (labelPositive n).ne' (measure_ne_top μ s)
  let v : E := indicatorConstLp 1 hms (measure_ne_top μ s) (μ.real s)⁻¹
  refine ⟨v, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [(hT v).2] with x hx
    rw [hx]
    calc
      (∫ y, v y * k (x, y)) =
          ∫ y, s.indicator (fun _ => (μ.real s)⁻¹ * (d n : E) x) y := by
        apply integral_congr_ae
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hms)
          (hμs := measure_ne_top μ s) (c := (μ.real s)⁻¹)] with y hy
        change v y = s.indicator (fun _ => (μ.real s)⁻¹) y at hy
        rw [hy]
        by_cases hys : y ∈ s
        · have hlabel : label y = n := hys
          simp [hys, k, hlabel]
        · simp [hys]
      _ = (d n : E) x := by
        rw [integral_indicator_const _ hms, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ hm.ne', one_mul]
  · change ‖indicatorConstLp 1 hms (measure_ne_top μ s) (μ.real s)⁻¹‖ ≤ 1
    rw [norm_indicatorConstLp (by norm_num) ENNReal.one_ne_top]
    simp [Real.norm_of_nonneg (inv_nonneg.mpr hm.le), hm.ne']

end KernelExample

theorem OMA.solution : type_of% @OMA.S_mo_478387.main := by
  obtain ⟨k, hk, T, hT, hsurj⟩ := KernelExample.kernelOnInterval
  have hn : (volume : Measure I) ≠ 0 := by
    intro h
    have he := congrArg (fun m : Measure I => m Set.univ) h
    simp at he
  exact ⟨I, I, inferInstance, inferInstance, volume, volume, inferInstance, inferInstance,
    k, hn, hn, KernelExample.unitAtomless, KernelExample.unitAtomless, hk, T, hT, hsurj⟩
