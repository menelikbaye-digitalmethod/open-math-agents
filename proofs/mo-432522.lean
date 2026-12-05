import OMAStatements.S_mo_432522

/-!
Proof for mo-432522. It is enough to show that every sphere {w : dist w x = r} is a null set; then
the indicators of the balls of radius r' converge almost everywhere as r' -> r.

Fix a cut time s > 0 and look at the tail supremum of |w(t) - x(t)| over t >= s. With
Z = w(s) and Y the path of later increments, this is the sup norm of Z + Y - x on [s, T]. For a
fixed Y it equals r for at most two values of Z. Since Z is Gaussian with variance s > 0 and
independent of Y, the event that the tail supremum equals r is null (Fubini).

If dist w x = r > 0, the distance is attained at a time t0 > 0, because both paths start at 0, so
the tail supremum from the cut T/(n+1) equals r for large n. For r = 0 use the cut T.
-/

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_432522

/-- Null spheres give continuity of the measure of the ball in the radius. -/
theorem OMA.mo432522_cont {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (x : α)
    (h : ∀ r : ℝ, μ {w | dist w x = r} = 0) :
    Continuous fun r : ℝ => μ (Metric.ball x r) := by
  rw [continuous_iff_continuousAt]
  intro r
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 r)
    Metric.isOpen_ball.measurableSet (fun r' => Metric.isOpen_ball.measurableSet) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (h r)] with w hw
  rcases lt_or_gt_of_ne (show dist w x ≠ r from hw) with hlt | hgt
  · filter_upwards [Ioi_mem_nhds hlt] with r' hr'
    exact ⟨fun _ => hlt, fun _ => hr'⟩
  · filter_upwards [Iio_mem_nhds hgt] with r' hr'
    exact ⟨fun h1 => absurd (Metric.mem_ball.mp h1) (not_lt.mpr (le_of_lt hr')),
      fun h1 => absurd (Metric.mem_ball.mp h1) (not_lt.mpr hgt.le)⟩

/-- For a fixed continuous `g` on a compact space, `sup |z + g|` equals `r` for at most two `z`. -/
theorem OMA.mo432522_section {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (g : C(K, ℝ)) (r : ℝ) :
    ∃ a b : ℝ, {z : ℝ | ‖ContinuousMap.const K z + g‖ = r} ⊆ {a, b} := by
  obtain ⟨tM, -, hM⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  obtain ⟨tm, -, hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
  refine ⟨r - g tM, -r - g tm, fun z hz => ?_⟩
  have hz' : ‖ContinuousMap.const K z + g‖ = r := hz
  have hle : ∀ t, |z + g t| ≤ r := fun t => by
    have h := (ContinuousMap.const K z + g).norm_coe_le_norm t
    rw [hz'] at h
    exact h
  by_contra hne
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
  have h1 : z + g tM < r :=
    lt_of_le_of_ne (le_of_abs_le (hle tM)) (fun h => hne.1 (by linarith))
  have h2 : -r < z + g tm :=
    lt_of_le_of_ne (neg_le_of_abs_le (hle tm)) (fun h => hne.2 (by linarith))
  have hlt : ‖ContinuousMap.const K z + g‖ < r := by
    rw [ContinuousMap.norm_lt_iff_of_nonempty]
    intro t
    have a1 : g t ≤ g tM := isMaxOn_iff.mp hM t (Set.mem_univ t)
    have a2 : g tm ≤ g t := isMinOn_iff.mp hm t (Set.mem_univ t)
    show |z + g t| < r
    rw [abs_lt]
    constructor <;> linarith
  exact absurd hz' hlt.ne

/-- The Fubini step: if `Z` has a law without atoms and is independent of the random continuous
function `Y`, then `sup |Z + Y - xr| = r` has probability zero. -/
theorem OMA.mo432522_null {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (Y : Ω → C(K, ℝ)) (Z : Ω → ℝ) (hY : Measurable Y) (hZ : Measurable Z)
    (hind : IndepFun Y Z μ) (hlaw : μ.map Z ≪ volume) (xr : C(K, ℝ)) (r : ℝ) :
    μ {ω | ‖ContinuousMap.const K (Z ω) + (Y ω - xr)‖ = r} = 0 := by
  have hΨ : Continuous fun p : C(K, ℝ) × ℝ => ‖ContinuousMap.const K p.2 + (p.1 - xr)‖ :=
    continuous_norm.comp ((ContinuousMap.continuous_const'.comp continuous_snd).add
      (continuous_fst.sub continuous_const))
  have hA : MeasurableSet {p : C(K, ℝ) × ℝ | ‖ContinuousMap.const K p.2 + (p.1 - xr)‖ = r} :=
    (isClosed_eq hΨ continuous_const).measurableSet
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable).mp hind
  have hpre : {ω | ‖ContinuousMap.const K (Z ω) + (Y ω - xr)‖ = r} =
      (fun ω => (Y ω, Z ω)) ⁻¹'
        {p : C(K, ℝ) × ℝ | ‖ContinuousMap.const K p.2 + (p.1 - xr)‖ = r} := rfl
  rw [hpre, ← Measure.map_apply (hY.prodMk hZ) hA, hprod, Measure.prod_apply hA]
  have hzero : ∀ y : C(K, ℝ), (μ.map Z) (Prod.mk y ⁻¹'
      {p : C(K, ℝ) × ℝ | ‖ContinuousMap.const K p.2 + (p.1 - xr)‖ = r}) = 0 := by
    intro y
    obtain ⟨a, b, hab⟩ := OMA.mo432522_section (y - xr) r
    refine measure_mono_null hab ?_
    exact hlaw ((Set.toFinite {a, b}).measure_zero volume)
  simp only [hzero, lintegral_zero]

/-- The paths whose distance to `x` over the times `t ≥ s` is exactly `r`. -/
def OMA.mo432522_E (T : ℝ) (x : Path T) (r : ℝ) (s : Set.Icc (0 : ℝ) T) : Set (Path T) :=
  {w | (∀ t : Set.Icc (0 : ℝ) T, s ≤ t → |w.1 t - x.1 t| ≤ r) ∧
    ∃ t : Set.Icc (0 : ℝ) T, s ≤ t ∧ |w.1 t - x.1 t| = r}

theorem OMA.mo432522_E_null (T : ℝ) (hT : 0 < T) (μ : Measure (Path T)) [IsProbabilityMeasure μ]
    (hinc : ∀ s t : Set.Icc (0 : ℝ) T, s ≤ t →
      Measure.map (fun w : Path T => w.1 t - w.1 s) μ =
        gaussianReal 0 (Real.toNNReal ((t : ℝ) - (s : ℝ))))
    (hsplit : ∀ s : Set.Icc (0 : ℝ) T,
      IndepFun (fun w : Path T => past s w.1) (fun w : Path T => future s w.1) μ)
    (x : Path T) (r : ℝ) (s : Set.Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) :
    μ (OMA.mo432522_E T x r s) = 0 := by
  have : CompactSpace (Set.Ici s) := isCompact_iff_compactSpace.mp isClosed_Ici.isCompact
  have : Nonempty (Set.Ici s) := ⟨⟨s, Set.self_mem_Ici⟩⟩
  have hYc : Continuous fun w : Path T => future s w.1 := by
    have h1 : Continuous fun w : C(Set.Icc (0 : ℝ) T, ℝ) =>
        w.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Ici s, Set.Icc (0 : ℝ) T)) -
          ContinuousMap.const (Set.Ici s) (w s) :=
      (ContinuousMap.continuous_precomp _).sub
        (ContinuousMap.continuous_const'.comp (continuous_eval_const s))
    exact (h1.comp continuous_subtype_val).congr fun w => ContinuousMap.ext fun t => rfl
  have hZc : Continuous fun w : Path T => w.1 s :=
    (continuous_eval_const s).comp continuous_subtype_val
  have hind : IndepFun (fun w : Path T => future s w.1) (fun w : Path T => w.1 s) μ :=
    (hsplit s).symm.comp measurable_id
      (continuous_eval_const (⟨s, Set.self_mem_Iic⟩ : Set.Iic s)).measurable
  have hlaw : μ.map (fun w : Path T => w.1 s) ≪ volume := by
    have h0 := hinc ⟨0, le_rfl, hT.le⟩ s s.2.1
    have hfun : (fun w : Path T => w.1 s - w.1 ⟨0, le_rfl, hT.le⟩) = fun w : Path T => w.1 s := by
      funext w
      rw [w.2 ⟨0, le_rfl, hT.le⟩ rfl, sub_zero]
    rw [hfun] at h0
    rw [h0]
    refine gaussianReal_absolutelyContinuous 0 ?_
    simpa using hs
  have hnull := OMA.mo432522_null μ (fun w : Path T => future s w.1) (fun w : Path T => w.1 s)
    hYc.measurable hZc.measurable hind hlaw
    (x.1.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Ici s, Set.Icc (0 : ℝ) T))) r
  refine measure_mono_null (fun w hw => ?_) hnull
  obtain ⟨hle, t0, ht0, heq⟩ := hw
  have hval : ∀ t : Set.Ici s, (ContinuousMap.const (Set.Ici s) (w.1 s) + (future s w.1 -
      x.1.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Ici s, Set.Icc (0 : ℝ) T)))) t =
      w.1 t.1 - x.1 t.1 := by
    intro t
    show w.1 s + (w.1 t.1 - w.1 s - x.1 t.1) = _
    ring
  have hr0 : 0 ≤ r := heq ▸ abs_nonneg _
  show ‖ContinuousMap.const (Set.Ici s) (w.1 s) + (future s w.1 -
      x.1.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Set.Ici s, Set.Icc (0 : ℝ) T)))‖ = r
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ hr0]
    intro t
    rw [hval, Real.norm_eq_abs]
    exact hle t.1 t.2
  · have h := (ContinuousMap.const (Set.Ici s) (w.1 s) + (future s w.1 -
      x.1.comp (⟨Subtype.val, continuous_subtype_val⟩ :
        C(Set.Ici s, Set.Icc (0 : ℝ) T)))).norm_coe_le_norm ⟨t0, ht0⟩
    rw [hval, Real.norm_eq_abs, heq] at h
    exact h

theorem OMA.solution : type_of% @OMA.S_mo_432522.main := by
  intro T hT μ hμ hinc hsplit x
  have := hμ
  refine OMA.mo432522_cont μ x fun r => ?_
  have hE := OMA.mo432522_E_null T hT μ hinc hsplit x r
  rcases lt_trichotomy r 0 with hr | hr | hr
  · refine measure_mono_null (fun w hw => ?_) measure_empty
    have hw' : dist w x = r := hw
    exact absurd (hw' ▸ dist_nonneg : (0 : ℝ) ≤ r) (not_le.mpr hr)
  · refine measure_mono_null (fun w hw => ?_) (hE ⟨T, hT.le, le_rfl⟩ hT)
    have hw' : dist w x = r := hw
    have hwx : w = x := dist_eq_zero.mp (hw'.trans hr)
    refine ⟨fun t _ => ?_, ⟨T, hT.le, le_rfl⟩, le_rfl, ?_⟩
    · rw [hwx, sub_self, abs_zero, hr]
    · rw [hwx, sub_self, abs_zero, hr]
  · have hsmem : ∀ n : ℕ, T / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) T := fun n =>
      ⟨by positivity, div_le_self hT.le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
    refine measure_mono_null (t := ⋃ n : ℕ, OMA.mo432522_E T x r ⟨T / ((n : ℝ) + 1), hsmem n⟩) ?_
      (measure_iUnion_null fun n => hE _ (by positivity))
    intro w hw
    have hw' : ‖w.1 - x.1‖ = r := by
      rw [← dist_eq_norm]
      exact hw
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
    obtain ⟨t0, -, ht0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (continuous_abs.comp (w.1 - x.1).continuous).continuousOn
    have hmax : ∀ t, |w.1 t - x.1 t| ≤ |w.1 t0 - x.1 t0| := fun t =>
      isMaxOn_iff.mp ht0 t (Set.mem_univ t)
    have hle : ∀ t, |w.1 t - x.1 t| ≤ r := fun t => by
      have h := (w.1 - x.1).norm_coe_le_norm t
      rw [hw'] at h
      exact h
    have heq : |w.1 t0 - x.1 t0| = r := by
      apply le_antisymm (hle t0)
      rw [← hw', ContinuousMap.norm_le _ (abs_nonneg _)]
      exact fun t => hmax t
    have ht0pos : 0 < (t0 : ℝ) := by
      rcases t0.2.1.lt_or_eq with h | h
      · exact h
      · exfalso
        rw [w.2 t0 h.symm, x.2 t0 h.symm, sub_zero, abs_zero] at heq
        exact hr.ne heq
    obtain ⟨n, hn⟩ := exists_nat_gt (T / t0)
    have hn' : T / ((n : ℝ) + 1) ≤ t0 := by
      rw [div_le_iff₀ (by positivity)]
      have h := (div_lt_iff₀ ht0pos).mp hn
      nlinarith
    exact Set.mem_iUnion.mpr ⟨n, fun t _ => hle t, t0, hn', heq⟩
