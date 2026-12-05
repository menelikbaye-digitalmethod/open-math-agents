import OMAStatements.S_mo_441448
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_441448.main := by
  intro Ω _ P _ X Y hX hY C hC
  have hS : MeasurableSet {ω | Y ω ∈ C} := hY hC
  set μ : Measure ℝ := P.map X with hμdef
  set ν : Measure ℝ := (P.restrict {ω | Y ω ∈ C}).map X with hνdef
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hX.aemeasurable
  have : IsFiniteMeasure ν := by rw [hνdef]; infer_instance
  have hν : ν = μ.withDensity (fun x => condDistrib Y X P x C) := by
    ext A hA
    rw [withDensity_apply _ hA, hνdef, Measure.map_apply hX hA, Measure.restrict_apply (hX hA),
      ← Measure.compProd_apply_prod hA hC, compProd_map_condDistrib hY.aemeasurable,
      Measure.map_apply (hX.prodMk hY) (hA.prod hC)]
    rfl
  have hrn : ν.rnDeriv μ =ᵐ[μ] fun x => condDistrib Y X P x C := by
    rw [hν]; exact Measure.rnDeriv_withDensity μ ((condDistrib Y X P).measurable_coe hC)
  have hνB : ∀ B, MeasurableSet B →
      P.real ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ B}) = ν.real B := by
    intro B hB
    rw [measureReal_def, measureReal_def, hνdef, Measure.map_apply hX hB,
      Measure.restrict_apply (hX hB), Set.inter_comm]
    rfl
  have hμB : ∀ B, MeasurableSet B → P.real {ω | X ω ∈ B} = μ.real B := by
    intro B hB
    rw [measureReal_def, measureReal_def, hμdef, Measure.map_apply hX hB]
    rfl
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν μ, μ.support_mem_ae,
    Measure.rnDeriv_lt_top ν μ, hrn] with x hx hxs hxf hxr
  rw [← hxr]
  have hpos : ∀ s ∈ 𝓝 x, 0 < μ.real s := fun s hs =>
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall x).1 hxs s hs).ne' (measure_ne_top _ _)
  have hfun : (fun ε : ℝ => P.real ({ω | Y ω ∈ C} ∩ {ω | X ω ∈ Metric.ball x ε}) /
      P.real {ω | X ω ∈ Metric.ball x ε}) =
      fun ε => ν.real (Metric.ball x ε) / μ.real (Metric.ball x ε) := by
    funext ε
    rw [hνB _ Metric.isOpen_ball.measurableSet, hμB _ Metric.isOpen_ball.measurableSet]
  rw [hfun]
  set L := (ν.rnDeriv μ x).toReal
  have hg : Tendsto (fun r => ν.real (Metric.closedBall x r) / μ.real (Metric.closedBall x r))
      (𝓝[>] 0) (𝓝 L) := by
    have := (ENNReal.tendsto_toReal hxf.ne).comp hx
    refine this.congr (fun r => ?_)
    simp only [Function.comp, ENNReal.toReal_div, measureReal_def]
  rw [Metric.tendsto_nhdsWithin_nhds] at hg ⊢
  intro e he
  obtain ⟨δ, hδ, hδg⟩ := hg (e / 2) (by positivity)
  refine ⟨δ, hδ, fun {ε} hε hεδ => ?_⟩
  have hε0 : 0 < ε := hε
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hεδ
  set r : ℕ → ℝ := fun n => ε - ε / (n + 2) with hrdef
  have hr_small : ∀ n : ℕ, 0 < ε / (n + 2) ∧ ε / (n + 2) < ε := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by positivity, div_lt_self hε0 (by linarith)⟩
  have hr_pos : ∀ n, 0 < r n := fun n => by
    simp only [hrdef]; linarith [(hr_small n).2]
  have hr_lt : ∀ n, r n < ε := fun n => by
    simp only [hrdef]; linarith [(hr_small n).1]
  have hr_mono : Monotone fun n => Metric.closedBall x (r n) := by
    intro m n hmn
    apply Metric.closedBall_subset_closedBall
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    simp only [hrdef]
    gcongr
  have hU : ⋃ n, Metric.closedBall x (r n) = Metric.ball x ε := by
    ext y
    simp only [Set.mem_iUnion, Metric.mem_closedBall, Metric.mem_ball]
    constructor
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (hr_lt n)
    · intro hy
      have h1 : 0 < ε - dist y x := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (ε / (ε - dist y x))
      refine ⟨n, ?_⟩
      have h2 : ε / (n + 2) ≤ ε - dist y x := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ h1] at hn
        nlinarith
      simp only [hrdef]
      linarith
  have ha : Tendsto (fun n => ν.real (Metric.closedBall x (r n))) atTop
      (𝓝 (ν.real (Metric.ball x ε))) := by
    have := tendsto_measure_iUnion_atTop (μ := ν) hr_mono
    rw [hU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hb : Tendsto (fun n => μ.real (Metric.closedBall x (r n))) atTop
      (𝓝 (μ.real (Metric.ball x ε))) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) hr_mono
    rw [hU] at this
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have hq := ha.div hb (hpos _ (Metric.ball_mem_nhds x hε0)).ne'
  have hle : dist (ν.real (Metric.ball x ε) / μ.real (Metric.ball x ε)) L ≤ e / 2 := by
    refine le_of_tendsto' (hq.dist tendsto_const_nhds) (fun n => ?_)
    refine (hδg (show r n ∈ Set.Ioi 0 from hr_pos n) ?_).le
    rw [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)]
    linarith [hr_lt n]
  linarith
