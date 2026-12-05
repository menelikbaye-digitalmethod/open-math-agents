import OMAStatements.S_mo_426390
import Mathlib

-- The local generator graph detects immediate departure at the origin.
-- Credit: @i-kacba

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace OMA.S_mo_426390

/-- For a right-continuous path, immediate exit is determined by its values at
positive rational times. This gives a countable description of the exit event. -/
theorem exitsImmediately_iff_rat (w : ℝ≥0 → E)
    (hw : ∀ t, ContinuousWithinAt w (Ioi t) t) :
    ExitsImmediately w ↔
      ∀ ε : ℚ, 0 < (ε : ℝ).toNNReal →
        ∃ q : ℚ, (q : ℝ).toNNReal ∈ Ioo 0 (ε : ℝ).toNNReal ∧
          w (q : ℝ).toNNReal ≠ origin := by
  constructor
  · intro h ε hε
    obtain ⟨t, ⟨ht₀, htε⟩, ht⟩ := h (ε : ℝ).toNNReal hε
    have hne : {s | w s ≠ origin} ∈ 𝓝[>] t :=
      (hw t).tendsto (isOpen_compl_singleton.mem_nhds ht)
    obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hne
    obtain ⟨q, _, htq, hq⟩ :=
      (NNReal.lt_iff_exists_rat_btwn t (min u (ε : ℝ).toNNReal)).mp (lt_min htu htε)
    exact ⟨q, ⟨ht₀.trans htq, hq.trans_le (min_le_right _ _)⟩,
      hu ⟨htq, hq.trans_le (min_le_left _ _)⟩⟩
  · intro h ε hε
    obtain ⟨r, _, hr₀, hrε⟩ := (NNReal.lt_iff_exists_rat_btwn 0 ε).mp hε
    obtain ⟨q, ⟨hq₀, hqr⟩, hq⟩ := h r hr₀
    exact ⟨(q : ℝ).toNNReal, ⟨hq₀, hqr.trans hrε⟩, hq⟩

end OMA.S_mo_426390

end

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal

namespace OMA.S_mo_426390

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The time zero and all successive partial sums of the gaps. -/
def gridTimes (gaps : List ℝ≥0) : List ℝ≥0 :=
  gaps.scanl (· + ·) 0

theorem gridTimes_append_singleton (gaps : List ℝ≥0) (h : ℝ≥0) :
    gridTimes (gaps ++ [h]) = gridTimes gaps ++ [gaps.sum + h] := by
  have fold_eq (l : List ℝ≥0) (b : ℝ≥0) : l.foldl (· + ·) b = b + l.sum := by
    induction l generalizing b with
    | nil => simp
    | cons a l ih => simp [ih, add_assoc]
  simp [gridTimes, List.scanl_append, fold_eq]

theorem sum_mem_gridTimes (gaps : List ℝ≥0) : gaps.sum ∈ gridTimes gaps := by
  induction gaps using List.reverseRecOn with
  | nil => simp [gridTimes]
  | append_singleton gaps h _ => simp [gridTimes_append_singleton]

theorem mem_gridTimes_le_sum {gaps : List ℝ≥0} {t : ℝ≥0}
    (ht : t ∈ gridTimes gaps) : t ≤ gaps.sum := by
  induction gaps using List.reverseRecOn with
  | nil => simpa [gridTimes] using ht
  | append_singleton gaps h ih =>
    simp only [gridTimes_append_singleton, List.mem_append, List.mem_singleton,
      List.sum_append, List.sum_singleton] at ht ⊢
    rcases ht with ht | rfl
    · exact (ih ht).trans (le_add_of_nonneg_right (show 0 ≤ h by positivity))
    · exact le_rfl

/-- The event that the process is at the origin at every node, including time zero. -/
def gridEvent (P : FellerProcess Ω) (gaps : List ℝ≥0) : Set Ω :=
  {ω | ∀ t ∈ gridTimes gaps, P.X t ω = origin}

/-- The probability of observing the origin after time `h` when starting there. -/
noncomputable def returnProb (P : FellerProcess Ω) (h : ℝ≥0) : ℝ :=
  ((P.law origin : Measure Ω) (P.X h ⁻¹' {origin})).toReal

theorem gridEvent_append_singleton (P : FellerProcess Ω) (gaps : List ℝ≥0) (h : ℝ≥0) :
    gridEvent P (gaps ++ [h]) = gridEvent P gaps ∩ P.X (gaps.sum + h) ⁻¹' {origin} := by
  ext ω
  simp [gridEvent, gridTimes_append_singleton, or_imp, forall_and]

private theorem gridEvent_measurable_in_filtration (P : FellerProcess Ω) (gaps : List ℝ≥0) :
    MeasurableSet[Filtration.natural P.X
      (fun r => (P.measurable_X r).stronglyMeasurable) gaps.sum] (gridEvent P gaps) := by
  have event_eq : gridEvent P gaps = ⋂ t ∈ (gridTimes gaps).toFinset, P.X t ⁻¹' {origin} := by
    ext ω
    simp [gridEvent]
  rw [event_eq]
  refine (gridTimes gaps).toFinset.measurableSet_biInter fun t ht => ?_
  change MeasurableSet[⨆ r ≤ gaps.sum, MeasurableSpace.comap (P.X r) inferInstance]
    (P.X t ⁻¹' {origin})
  have hle : t ≤ gaps.sum := mem_gridTimes_le_sum (List.mem_toFinset.mp ht)
  have hcomap : MeasurableSpace.comap (P.X t) inferInstance ≤
      ⨆ r ≤ gaps.sum, MeasurableSpace.comap (P.X r) inferInstance :=
    le_iSup_of_le t (le_iSup_of_le hle le_rfl)
  exact hcomap _ ⟨{origin}, measurableSet_singleton _, rfl⟩

theorem measurableSet_gridEvent (P : FellerProcess Ω) (gaps : List ℝ≥0) :
    MeasurableSet (gridEvent P gaps) :=
  (Filtration.natural P.X (fun r => (P.measurable_X r).stronglyMeasurable)).le gaps.sum
    _ (gridEvent_measurable_in_filtration P gaps)

/-- Integrate the conditional expectation over the past event and use the fact
that the process is at the origin at time `s` on that event. -/
private theorem grid_markov_step (P : FellerProcess Ω) (s h : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[Filtration.natural P.X
      (fun r => (P.measurable_X r).stronglyMeasurable) s] A)
    (hstate : A ⊆ P.X s ⁻¹' {origin}) :
    ((P.law origin : Measure Ω) (A ∩ P.X (s + h) ⁻¹' {origin})).toReal =
      ((P.law origin : Measure Ω) A).toReal * returnProb P h := by
  let μ : Measure Ω := P.law origin
  let F := Filtration.natural P.X (fun r => (P.measurable_X r).stronglyMeasurable)
  let B : Set Ω := P.X (s + h) ⁻¹' {origin}
  let f := B.indicator (fun _ => (1 : ℝ))
  have hB : MeasurableSet B := P.measurable_X _ (measurableSet_singleton _)
  have hA' : MeasurableSet A := F.le s _ hA
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P.law origin : Measure Ω))
  have hf : Integrable f μ := (integrable_const _).indicator hB
  have hconst : μ[f | F s] =ᵐ[μ.restrict A] fun _ => returnProb P h := by
    have hcond := ae_restrict_of_ae (s := A) (P.markov origin s h {origin}
      (measurableSet_singleton _))
    filter_upwards [hcond, ae_restrict_mem hA'] with ω hω hmem
    have hx : P.X s ω = origin := hstate hmem
    simpa only [hx, returnProb] using hω
  change (μ (A ∩ B)).toReal = (μ A).toReal * returnProb P h
  calc
    (μ (A ∩ B)).toReal = ∫ ω in A, f ω ∂μ := by
      rw [show f = B.indicator (fun _ => (1 : ℝ)) from rfl, setIntegral_indicator hB]
      simp [measureReal_def]
    _ = ∫ ω in A, μ[f | F s] ω ∂μ := (setIntegral_condExp (F.le s) hf hA).symm
    _ = ∫ _ω in A, returnProb P h ∂μ := integral_congr_ae hconst
    _ = (μ A).toReal * returnProb P h := by simp [measureReal_def, smul_eq_mul]

/-- Under the law starting at the origin, the mass of the finite observation
event is the product of the diagonal transition probabilities for the gaps. -/
theorem gridEvent_probability (P : FellerProcess Ω) (gaps : List ℝ≥0) :
    ((P.law origin : Measure Ω) (gridEvent P gaps)).toReal =
      (gaps.map (returnProb P)).prod := by
  induction gaps using List.reverseRecOn with
  | nil =>
    have hstart : gridEvent P [] ∈ ae (P.law origin : Measure Ω) := by
      change ∀ᵐ ω ∂(P.law origin : Measure Ω), ω ∈ gridEvent P []
      simpa [gridEvent, gridTimes] using P.starts_at origin
    rw [(mem_ae_iff_prob_eq_one (measurableSet_gridEvent P [])).mp hstart]
    simp
  | append_singleton gaps h ih =>
    rw [gridEvent_append_singleton,
      grid_markov_step P gaps.sum h (gridEvent_measurable_in_filtration P gaps)
        (fun _ hω => hω _ (sum_mem_gridTimes gaps)), ih]
    simp

end OMA.S_mo_426390

end

noncomputable section

namespace FellerHoldingGrid

/-- The probability of observing the starting point at every time on a finite grid
is the product of the diagonal transition probabilities for successive time gaps. -/
def gridProduct (p : ℝ → ℝ) (gaps : List ℝ) : ℝ := (gaps.map p).prod

private theorem pow_loss (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    (n : ℝ) * (1 - a) * a ^ n ≤ 1 - a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih ha
    have hpow : a ^ (n+1) ≤ 1 := pow_le_one₀ ha ha'
    have hrem := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr ha')
    rw [pow_succ] at hpow hrem ⊢
    push_cast
    nlinarith only [h, hrem]

theorem grid_loss_le {p : ℝ → ℝ} (hp : ∀ x, 0 < x → p x ∈ Set.Icc (0 : ℝ) 1)
    {C : ℝ} (gaps : List ℝ) (h : ∀ x ∈ gaps, 0 < x ∧ 1 - p x ≤ C * x) :
    gridProduct p gaps ≤ 1 ∧ 1 - gridProduct p gaps ≤ C * gaps.sum := by
  induction gaps with
  | nil => simp [gridProduct]
  | cons a gaps ih =>
    obtain ⟨ha, hl⟩ := h a (by simp)
    obtain ⟨hprod, htail⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hpa, hpa'⟩ := hp a ha
    have hmul := mul_le_mul_of_nonneg_left hprod hpa
    have hrest := mul_le_mul_of_nonneg_right hprod (sub_nonneg.mpr hpa')
    change p a * gridProduct p gaps ≤ 1 ∧ 1 - p a * gridProduct p gaps ≤ C * (a + gaps.sum)
    exact ⟨by linarith, by nlinarith only [htail, hrest, hl]⟩

/-- Uniform positive probability of holding at every time of an arbitrary finite
grid up to some horizon is equivalent to a linear small-time bound on leaving
the point at a single observation. The constants are uniform over all grids. -/
theorem positive_grid_iff_diagonal_bound {p : ℝ → ℝ}
    (hp : ∀ x, 0 < x → p x ∈ Set.Icc (0 : ℝ) 1) :
    (∃ T r : ℝ, 0 < T ∧ 0 < r ∧ ∀ g : List ℝ,
      (∀ x ∈ g, 0 < x) → g.sum ≤ T → r ≤ gridProduct p g) ↔
    ∃ T C : ℝ, 0 < T ∧ 0 ≤ C ∧ ∀ x ∈ Set.Ioc (0 : ℝ) T, 1 - p x ≤ C * x := by
  constructor
  · rintro ⟨T, r, hT, hr, hb⟩
    refine ⟨T/2, 2 / (r*T), by positivity, by positivity, ?_⟩
    rintro x ⟨hx, hxt⟩
    let n := ⌊T / x⌋₊
    have hlo : (n : ℝ) * x ≤ T := (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
    have hhi : T < ((n : ℝ) + 1) * x := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
    have hhalf : T / 2 ≤ (n : ℝ) * x := by linarith
    have hg := hb (List.replicate n x) (by simp [hx]) (by simpa [nsmul_eq_mul] using hlo)
    have hpow : r ≤ (p x)^n := by simpa [gridProduct] using hg
    obtain ⟨hpa, hpa'⟩ := hp x hx
    have hnloss : (n : ℝ) * (1-p x) * r ≤ 1 := by
      calc
        _ ≤ (n : ℝ) * (1-p x) * (p x)^n :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        _ ≤ 1 - (p x)^n := pow_loss _ hpa hpa' _
        _ ≤ 1 := by linarith [pow_nonneg hpa n]
    have hfirst := mul_le_mul_of_nonneg_right hhalf (mul_nonneg (sub_nonneg.mpr hpa') hr.le)
    have hsecond := mul_le_mul_of_nonneg_right hnloss hx.le
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hr hT)]
    nlinarith only [hfirst, hsecond]
  · rintro ⟨T, C, hT, hC, hb⟩
    let t := min T (1/(2*(C+1)))
    have ht : 0 < t := lt_min hT (by positivity)
    refine ⟨t, 1/2, ht, by norm_num, ?_⟩
    intro g hpos hsum
    have hle : ∀ a ∈ g, a ≤ g.sum := by
      intro a ha
      exact List.single_le_sum (fun x hx => (hpos x hx).le) _ ha
    have hl := (grid_loss_le hp g (fun a ha => ⟨hpos a ha,
      hb a ⟨hpos a ha, ((hle a ha).trans hsum).trans (min_le_left ..)⟩⟩)).2
    have hb' : g.sum * (2 * (C+1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (hsum.trans (min_le_right ..))
    have hg : 0 ≤ g.sum := List.sum_nonneg (fun a ha => (hpos a ha).le)
    linarith

end FellerHoldingGrid

end

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FellerCountableHolding

/-- Countably many observations have a common event of positive probability
exactly when all finite collections have a common uniform positive lower bound. -/
theorem positive_all_iff_finite {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : ι → Set Ω) (hm : ∀ i, MeasurableSet (A i)) :
    0 < μ (⋂ i, A i) ↔ ∃ r : ℝ≥0∞, 0 < r ∧ ∀ I : Finset ι, r ≤ μ (⋂ i ∈ I, A i) := by
  classical
  let B : Finset ι → Set Ω := fun I => ⋂ i ∈ I, A i
  have hall : (⋂ I, B I) = ⋂ i, A i := by
    ext w
    simp only [B, mem_iInter]
    exact ⟨fun h i => h {i} i (by simp), fun h _ i _ => h i⟩
  have hd : Directed (· ⊇ ·) B := by
    intro I J
    refine ⟨I ∪ J, ?_, ?_⟩ <;> intro w hw <;>
      simp only [B, mem_iInter] at hw ⊢
    · exact fun i hi => hw i (Finset.mem_union_left _ hi)
    · exact fun i hi => hw i (Finset.mem_union_right _ hi)
  have hb : ∀ I, NullMeasurableSet (B I) μ := fun I =>
    (MeasurableSet.biInter I.countable_toSet (fun i _ => hm i)).nullMeasurableSet
  have he := hd.measure_iInter hb ⟨∅, measure_ne_top _ _⟩
  rw [hall] at he
  constructor
  · intro h
    refine ⟨_, h, fun I => ?_⟩
    exact he.trans_le (iInf_le _ I)
  · rintro ⟨r, hr, h⟩
    exact hr.trans_le (he ▸ le_iInf h)

end FellerCountableHolding

end

noncomputable section

/-!
# Time averages of a strongly continuous contraction semigroup

The generator is represented by its graph, given by the right-hand
difference quotient in the Banach-space norm.
-/


open Filter MeasureTheory Set
open scoped NNReal Topology

namespace FellerGeneratorAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The normalized Bochner integral of an orbit over `[0, t]`. -/
def average (P : ℝ≥0 → E →L[ℝ] E) (t : ℝ≥0) (f : E) : E :=
  (t : ℝ)⁻¹ • ∫ s in (0 : ℝ)..(t : ℝ), P s.toNNReal f

/-- `g` is the value of the norm generator on `f`. -/
def HasGeneratorValue (P : ℝ≥0 → E →L[ℝ] E) (f g : E) : Prop :=
  Tendsto (fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (P h f - f)) (𝓝[>] 0) (𝓝 g)

variable {P : ℝ≥0 → E →L[ℝ] E}

omit [CompleteSpace E] in
private theorem tendsto_right_slope {F : ℝ → E} {g : E} (h : HasDerivAt F g 0) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • (F t - F 0)) (𝓝[>] 0) (𝓝 g) := by
  have h_slope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ))
    (lt_irrefl (0 : ℝ))).1 h.hasDerivWithinAt
  have h_coe : Tendsto NNReal.toReal (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) := by
    simp [Tendsto]
  simpa only [Function.comp_def, slope_def_module, sub_zero] using h_slope.comp h_coe

/-- The time average is in the generator domain, with the indicated generator value. -/
theorem average_hasGeneratorValue
    (h_zero : ∀ f, P 0 f = f) (h_add : ∀ s t f, P (s + t) f = P s (P t f))
    (h_cont : ∀ f, Continuous (fun t ↦ P t f)) (t : ℝ≥0) (f : E) :
    HasGeneratorValue P (average P t f) ((t : ℝ)⁻¹ • (P t f - f)) := by
  let orbit : ℝ → E := fun s ↦ P s.toNNReal f
  have horbit : Continuous orbit := (h_cont f).comp continuous_real_toNNReal
  let inc : ℝ → E := fun h ↦ (t : ℝ)⁻¹ •
    ((∫ s in (0 : ℝ)..h, orbit (s + t)) - ∫ s in (0 : ℝ)..h, orbit s)
  -- Move the operator under the integral and translate the interval.
  have h_inc (h : ℝ≥0) : inc (h : ℝ) = P h (average P t f) - average P t f := by
    have h_shift :
        P h (∫ s in (0 : ℝ)..(t : ℝ), orbit s) = ∫ s in (h : ℝ)..(h + t : ℝ), orbit s := by
      rw [← (P h).intervalIntegral_comp_comm (horbit.intervalIntegrable 0 (t : ℝ))]
      calc
        (∫ s in (0 : ℝ)..(t : ℝ), P h (orbit s))
            = ∫ s in (0 : ℝ)..(t : ℝ), orbit (↑h + s) := by
          apply intervalIntegral.integral_congr
          intro s hs
          rw [uIcc_of_le t.coe_nonneg] at hs
          simp [orbit, Real.toNNReal_add h.coe_nonneg hs.1, h_add]
        _ = _ := by rw [intervalIntegral.integral_comp_add_left, add_zero]
    change inc (h : ℝ) = P h ((t : ℝ)⁻¹ • ∫ s in (0 : ℝ)..(t : ℝ), orbit s) -
      (t : ℝ)⁻¹ • ∫ s in (0 : ℝ)..(t : ℝ), orbit s
    rw [map_smul, ← smul_sub, h_shift, intervalIntegral.integral_interval_sub_interval_comm'
      (horbit.intervalIntegrable _ _) (horbit.intervalIntegrable _ _)
      (horbit.intervalIntegrable _ _)]
    simp only [inc, intervalIntegral.integral_comp_add_right, zero_add]
  -- The fundamental theorem of calculus differentiates the two short integrals.
  have h_shift_cont : Continuous (fun s : ℝ ↦ orbit (s + (t : ℝ))) :=
    horbit.comp (continuous_id.add continuous_const)
  have h_deriv : HasDerivAt inc ((t : ℝ)⁻¹ • (P t f - f)) 0 := by
    simpa [inc, orbit, h_zero] using
      (HasDerivAt.fun_const_smul ((t : ℝ)⁻¹)
        ((h_shift_cont.integral_hasStrictDerivAt 0 0).hasDerivAt.fun_sub
          (horbit.integral_hasStrictDerivAt 0 0).hasDerivAt))
  have h_inc_zero : inc 0 = 0 := by simp [inc]
  exact (tendsto_right_slope h_deriv).congr (fun h ↦ by rw [h_inc_zero, sub_zero, h_inc])

/-- The averages converge in norm to the original vector as the time tends to zero. -/
theorem tendsto_average (h_zero : ∀ f, P 0 f = f)
    (h_cont : ∀ f, Continuous (fun t ↦ P t f)) (f : E) :
    Tendsto (fun t : ℝ≥0 ↦ average P t f) (𝓝[>] 0) (𝓝 f) := by
  have h_orbit : Continuous (fun s : ℝ ↦ P s.toNNReal f) :=
    (h_cont f).comp continuous_real_toNNReal
  simpa [average, h_zero] using tendsto_right_slope (h_orbit.integral_hasStrictDerivAt 0 0).hasDerivAt

omit [CompleteSpace E] in
/-- A time average of linear contractions has norm at most that of the original vector. -/
theorem norm_average_le (h_contract : ∀ t f, ‖P t f‖ ≤ ‖f‖)
    {t : ℝ≥0} (ht : 0 < t) (f : E) : ‖average P t f‖ ≤ ‖f‖ := by
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have h_integral : ‖∫ s in (0 : ℝ)..(t : ℝ), P s.toNNReal f‖ ≤ ‖f‖ * (t : ℝ) := by
    simpa only [sub_zero, abs_of_nonneg ht'.le] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := (t : ℝ)) (f := fun s ↦ P s.toNNReal f) (fun s _ ↦ h_contract s.toNNReal f))
  rw [average, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg ht'.le]
  calc
    (t : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..(t : ℝ), P s.toNNReal f‖
        ≤ (t : ℝ)⁻¹ * (‖f‖ * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left h_integral (inv_nonneg.mpr ht'.le)
    _ = ‖f‖ := by rw [mul_left_comm, inv_mul_cancel₀ ht'.ne', mul_one]

/-- A bound on the generator tested against a functional bounds its semigroup increments. -/
theorem abs_apply_sub_le
    (h_zero : ∀ f, P 0 f = f) (h_add : ∀ s t f, P (s + t) f = P s (P t f))
    (h_cont : ∀ f, Continuous (fun t ↦ P t f)) (h_contract : ∀ t f, ‖P t f‖ ≤ ‖f‖)
    (ℓ : E →L[ℝ] ℝ) {C : ℝ}
    (h_bound : ∀ f g, HasGeneratorValue P f g → |ℓ g| ≤ C * ‖f‖)
    (t : ℝ≥0) (f : E) : |ℓ (P t f - f)| ≤ C * (t : ℝ) * ‖f‖ := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
  · simp [h_zero]
  by_cases hf : f = 0
  · simp [hf]
  have hC : 0 ≤ C := by
    have h_nonneg : 0 ≤ C * ‖f‖ := by
      apply ge_of_tendsto (tendsto_const_nhds.mul (tendsto_average h_zero h_cont f).norm)
      exact Eventually.of_forall fun s ↦ (abs_nonneg _).trans
        (h_bound _ _ (average_hasGeneratorValue h_zero h_add h_cont s f))
    exact nonneg_of_mul_nonneg_left h_nonneg (norm_pos_iff.mpr hf)
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have h := (h_bound _ _ (average_hasGeneratorValue h_zero h_add h_cont t f)).trans
    (mul_le_mul_of_nonneg_left (norm_average_le h_contract ht f) hC)
  rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_nonneg ht'.le,
    ← div_eq_inv_mul, div_le_iff₀ ht'] at h
  simpa only [mul_right_comm] using h

end FellerGeneratorAverage

end

noncomputable section

open Filter Set
open scoped NNReal Topology

namespace OMA.S_mo_426390

/-- The outputs of a local generator graph are bounded by the input supremum norm. -/
def boundedGraph (graph : Set (C(E, ℝ) × ℝ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f a, (f, a) ∈ graph → |a| ≤ C * ‖f‖

/-- Boundedness of the local generator graph is equivalent to a uniform bound on
short-time increments of the semigroup at the origin. -/
theorem boundedGraph_iff_local_increment_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : FellerProcess Ω) (h_contract : ∀ t f, ‖P.T t f‖ ≤ ‖f‖) :
    boundedGraph P.localGenerator ↔
      ∃ T : ℝ≥0, ∃ C : ℝ, 0 < T ∧ 0 ≤ C ∧
        ∀ t ∈ Ioc 0 T, ∀ f : C(E, ℝ), |P.T t f origin - f origin| ≤ C * (t : ℝ) * ‖f‖ := by
  constructor
  · rintro ⟨C, hC, h_graph⟩
    refine ⟨1, C, zero_lt_one, hC, fun t _ f ↦ ?_⟩
    exact FellerGeneratorAverage.abs_apply_sub_le P.T_zero P.T_add P.strongly_continuous
      h_contract (ContinuousMap.evalCLM ℝ origin)
      (fun g v hv ↦ h_graph g (v origin) ⟨v, hv, rfl⟩) t f
  · rintro ⟨T, C, hT, hC, h_increment⟩
    refine ⟨C, hC, ?_⟩
    rintro f a ⟨g, hg, rfl⟩
    have h_eval : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * (P.T t f origin - f origin))
        (𝓝[>] 0) (𝓝 (g origin)) :=
      (ContinuousMap.evalCLM ℝ origin).continuous.continuousAt.tendsto.comp hg
    apply le_of_tendsto h_eval.abs
    have h_near : Ioc 0 T ∈ 𝓝[>] (0 : ℝ≥0) :=
      mem_of_superset (Ioo_mem_nhdsGT hT) Ioo_subset_Ioc_self
    filter_upwards [h_near] with t ht
    have ht' : 0 < (t : ℝ) := by exact_mod_cast ht.1
    rw [abs_mul, abs_inv, abs_of_pos ht', ← div_eq_inv_mul, div_le_iff₀ ht']
    simpa only [mul_right_comm] using h_increment t ht f

end OMA.S_mo_426390

end

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace OMA.S_mo_426390

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A transition operator is a contraction in the supremum norm. -/
theorem FellerProcess.norm_T_apply_le (P : FellerProcess Ω) (t : ℝ≥0) (f : C(E, ℝ)) :
    ‖P.T t f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le (P.T t f) (norm_nonneg f)).2
  intro x
  rw [P.T_apply]
  simpa only [probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := (P.law x : Measure Ω))
      (f := fun ω => f (P.X t ω)) (C := ‖f‖)
      (Eventually.of_forall fun ω => f.norm_coe_le_norm (P.X t ω)))

private theorem one_sub_diagonal_le_of_bound (P : FellerProcess Ω) (t : ℝ≥0)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ f : C(E, ℝ), |P.T t f origin - f origin| ≤ M * ‖f‖) :
    1 - ((P.law origin : Measure Ω) (P.X t ⁻¹' {origin})).toReal ≤ M := by
  let μ : Measure Ω := P.law origin
  let A : Set Ω := P.X t ⁻¹' {origin}
  have hA : MeasurableSet A := (P.measurable_X t) (measurableSet_singleton origin)
  let F (n : ℕ) : C(E, ℝ) :=
    ⟨fun x => min 1 ((n : ℝ) * dist x origin),
      continuous_const.min (continuous_const.mul (continuous_id.dist continuous_const))⟩
  have hF_origin (n : ℕ) : F n origin = 0 := by simp [F]
  have hF_bound (n : ℕ) (x : E) : ‖F n x‖ ≤ 1 := by
    change ‖min 1 ((n : ℝ) * dist x origin)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
    exact min_le_left _ _
  have hlim : Tendsto (fun n => ∫ ω, F n (P.X t ω) ∂μ) atTop (𝓝 (μ.real Aᶜ)) := by
    rw [← integral_indicator_one hA.compl]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · intro n
      exact ((F n).continuous.measurable.comp (P.measurable_X t)).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact Eventually.of_forall (fun ω => hF_bound n (P.X t ω))
    · apply Eventually.of_forall
      intro ω
      by_cases hω : P.X t ω = origin
      · have hn : ω ∉ Aᶜ := by simpa [A] using hω
        simpa only [indicator_of_notMem hn, hω, hF_origin] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      · have hm : ω ∈ Aᶜ := hω
        rw [indicator_of_mem hm, Pi.one_apply]
        apply tendsto_const_nhds.congr'
        have hd : 0 < dist (P.X t ω) origin := dist_pos.mpr hω
        obtain ⟨N, hN⟩ := exists_nat_ge (dist (P.X t ω) origin)⁻¹
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnd : (dist (P.X t ω) origin)⁻¹ ≤ (n : ℝ) :=
          hN.trans (by exact_mod_cast hn)
        change 1 = min 1 ((n : ℝ) * dist (P.X t ω) origin)
        exact (min_eq_left ((inv_le_iff_one_le_mul₀ hd).1 hnd)).symm
  have hle (n : ℕ) : (∫ ω, F n (P.X t ω) ∂μ) ≤ M := by
    change (∫ ω, F n (P.X t ω) ∂(P.law origin : Measure Ω)) ≤ M
    rw [← P.T_apply]
    calc
      P.T t (F n) origin ≤ |P.T t (F n) origin - F n origin| := by
        rw [hF_origin, sub_zero]
        exact le_abs_self _
      _ ≤ M * ‖F n‖ := h (F n)
      _ ≤ M := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left ((ContinuousMap.norm_le (F n) zero_le_one).2 (hF_bound n)) hM
  have hcomplement : μ.real Aᶜ ≤ M := le_of_tendsto' hlim hle
  rwa [probReal_compl_eq_one_sub hA] at hcomplement

private theorem abs_T_sub_le_diagonal (P : FellerProcess Ω) (t : ℝ≥0) (f : C(E, ℝ)) :
    |P.T t f origin - f origin| ≤
      (2 * ‖f‖) * (1 - ((P.law origin : Measure Ω) (P.X t ⁻¹' {origin})).toReal) := by
  let μ : Measure Ω := P.law origin
  let A : Set Ω := P.X t ⁻¹' {origin}
  have hA : MeasurableSet A := (P.measurable_X t) (measurableSet_singleton origin)
  let g (ω : Ω) : ℝ := f (P.X t ω) - f origin
  have hf : Integrable (fun ω => f (P.X t ω)) μ :=
    Integrable.of_bound (f.continuous.measurable.comp (P.measurable_X t)).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω => f.norm_coe_le_norm (P.X t ω))
  have hg : Aᶜ.indicator g = g := by
    funext ω
    by_cases hω : P.X t ω = origin
    · have hn : ω ∉ Aᶜ := by simpa [A] using hω
      rw [indicator_of_notMem hn]
      simp [g, hω]
    · exact indicator_of_mem hω _
  calc
    |P.T t f origin - f origin| = ‖∫ ω, g ω ∂μ‖ := by
      change _ = ‖∫ ω, f (P.X t ω) - f origin ∂μ‖
      rw [P.T_apply, integral_sub hf (integrable_const _)]
      simp only [μ, integral_const, probReal_univ, one_smul, Real.norm_eq_abs]
    _ = ‖∫ ω in Aᶜ, g ω ∂μ‖ := by rw [← integral_indicator hA.compl, hg]
    _ ≤ (2 * ‖f‖) * μ.real Aᶜ := by
      apply norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _)
      intro ω _
      calc
        ‖g ω‖ ≤ ‖f (P.X t ω)‖ + ‖f origin‖ := norm_sub_le _ _
        _ ≤ 2 * ‖f‖ := by
          rw [two_mul]
          exact add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
    _ = _ := by rw [probReal_compl_eq_one_sub hA]; rfl

/-- A uniform linear small-time bound on evaluation increments at `origin` is
equivalent to a linear small-time bound on the probability of being away from it. -/
theorem FellerProcess.local_increment_bound_iff_diagonal_bound (P : FellerProcess Ω) :
    (∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T, ∀ f : C(E, ℝ), |P.T t f origin - f origin| ≤ C * (t : ℝ) * ‖f‖) ↔
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T,
        1 - ((P.law origin : Measure Ω) (P.X t ⁻¹' {origin})).toReal ≤ C * (t : ℝ) := by
  constructor
  · rintro ⟨T, C, hT, hC, h⟩
    exact ⟨T, C, hT, hC, fun t ht =>
      one_sub_diagonal_le_of_bound P t (mul_nonneg hC t.coe_nonneg) (h t ht)⟩
  · rintro ⟨T, C, hT, hC, h⟩
    refine ⟨T, 2 * C, hT, by positivity, fun t ht f => ?_⟩
    refine (abs_T_sub_le_diagonal P t f).trans ?_
    calc
      (2 * ‖f‖) * (1 - ((P.law origin : Measure Ω) (P.X t ⁻¹' {origin})).toReal)
          ≤ (2 * ‖f‖) * (C * (t : ℝ)) := mul_le_mul_of_nonneg_left (h t ht) (by positivity)
      _ = 2 * C * (t : ℝ) * ‖f‖ := by ring


end OMA.S_mo_426390

end

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_426390

variable {Ω : Type*} [MeasurableSpace Ω]

private def rationalObservation (P : FellerProcess Ω) (q : ℚ) : Set Ω :=
  P.X (q : ℝ).toNNReal ⁻¹' {origin}

private def rationalHolding (P : FellerProcess Ω) (T : ℝ≥0) : Set Ω :=
  ⋂ q : {q : ℚ // (q : ℝ).toNNReal ∈ Ioo 0 T}, rationalObservation P q.val

private theorem not_instantaneous_iff_rationalHolding (P : FellerProcess Ω) :
    (¬ P.instantaneousAtZero) ↔ ∃ ε : ℚ, 0 < (ε : ℝ).toNNReal ∧
      0 < (P.law origin : Measure Ω) (rationalHolding P (ε : ℝ).toNNReal) := by
  classical
  let μ : Measure Ω := P.law origin
  have hpaths :
      (∀ᵐ ω ∂μ, ExitsImmediately (fun t => P.X t ω)) ↔
      ∀ᵐ ω ∂μ, ∀ ε : ℚ, 0 < (ε : ℝ).toNNReal →
        ∃ q : ℚ, (q : ℝ).toNNReal ∈ Ioo 0 (ε : ℝ).toNNReal ∧
          ω ∉ rationalObservation P q := by
    apply eventually_congr
    filter_upwards [P.right_continuous origin] with ω hω
    simpa [rationalObservation] using exitsImmediately_iff_rat (fun t => P.X t ω) hω
  unfold FellerProcess.instantaneousAtZero
  change (¬ ∀ᵐ ω ∂μ, ExitsImmediately (fun t => P.X t ω)) ↔ _
  rw [hpaths]
  simp only [ae_all_iff, not_forall]
  apply exists_congr
  intro ε
  by_cases hε : 0 < (ε : ℝ).toNNReal
  · simp only [hε, exists_const, true_and]
    rw [ae_iff, pos_iff_ne_zero]
    have event_eq :
        {ω : Ω | ¬ ∃ q : ℚ, (q : ℝ).toNNReal ∈ Ioo 0 (ε : ℝ).toNNReal ∧
          ω ∉ rationalObservation P q} = rationalHolding P (ε : ℝ).toNNReal := by
      ext ω
      simp [rationalHolding]
    rw [event_eq]
  · simp [hε]

private theorem rationalHolding_ae_subset_gridEvent (P : FellerProcess Ω)
    {T : ℝ≥0} {gaps : List ℝ≥0} (hT : gaps.sum < T) :
    rationalHolding P T ≤ᵐ[(P.law origin : Measure Ω)] gridEvent P gaps := by
  filter_upwards [P.right_continuous origin] with ω hω hstay
  intro t ht
  have htT : t < T := (mem_gridTimes_le_sum ht).trans_lt hT
  by_contra hne
  have hright : {s | P.X s ω ≠ origin} ∈ 𝓝[>] t :=
    (hω t).tendsto (isOpen_compl_singleton.mem_nhds hne)
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  obtain ⟨q, _, htq, hq⟩ := (NNReal.lt_iff_exists_rat_btwn t (min u T)).mp (lt_min htu htT)
  have hmiss : P.X (q : ℝ).toNNReal ω ≠ origin :=
    hu ⟨htq, hq.trans_le (min_le_left _ _)⟩
  have hqT : (q : ℝ).toNNReal ∈ Ioo 0 T :=
    ⟨(show 0 ≤ t by positivity).trans_lt htq, hq.trans_le (min_le_right _ _)⟩
  exact hmiss (mem_iInter.mp hstay ⟨q, hqT⟩)

/-- Replace a strictly increasing list of observation times by its successive gaps. -/
private theorem exists_gaps_for_sorted_times {T : ℝ≥0} (times : List ℝ≥0)
    (hsorted : times.Pairwise (· < ·)) (s : ℝ≥0) (hs : s ≤ T)
    (htimes : ∀ t ∈ times, s < t ∧ t ≤ T) :
    ∃ gaps : List ℝ≥0, (∀ h ∈ gaps, 0 < h) ∧ s + gaps.sum ≤ T ∧
      gaps.scanl (· + ·) s = s :: times := by
  induction times generalizing s with
  | nil => exact ⟨[], by simp, by simpa using hs, by simp⟩
  | cons t times ih =>
    obtain ⟨hst, htT⟩ := htimes t (by simp)
    obtain ⟨hlt, htail⟩ := List.pairwise_cons.mp hsorted
    obtain ⟨gaps, hpos, hsum, hscan⟩ :=
      ih htail t htT (fun u hu => ⟨hlt u hu, (htimes u (List.mem_cons_of_mem _ hu)).2⟩)
    have hadd : s + (t - s) = t := add_tsub_cancel_of_le hst.le
    refine ⟨(t - s) :: gaps, ?_, ?_, ?_⟩
    · intro h hh
      rcases List.mem_cons.mp hh with rfl | hh
      · exact tsub_pos_of_lt hst
      · exact hpos h hh
    · simpa only [List.sum_cons, ← add_assoc, hadd] using hsum
    · simp only [List.scanl_cons, hadd, hscan]

private theorem exists_grid_for_finset {T : ℝ≥0} (times : Finset ℝ≥0)
    (htimes : ∀ t ∈ times, t ∈ Ioc 0 T) :
    ∃ gaps : List ℝ≥0, (∀ h ∈ gaps, 0 < h) ∧ gaps.sum ≤ T ∧
      ∀ t ∈ times, t ∈ gridTimes gaps := by
  obtain ⟨gaps, hpos, hsum, hscan⟩ := exists_gaps_for_sorted_times times.sort
    times.sortedLT_sort.pairwise 0 (by positivity)
    (fun t ht => htimes t (by simpa using ht))
  refine ⟨gaps, hpos, by simpa using hsum, fun t ht => ?_⟩
  rw [gridTimes, hscan]
  exact List.mem_cons_of_mem _ (by simpa using ht)

private theorem positive_rationalHolding_iff_grid (P : FellerProcess Ω) :
    (∃ ε : ℚ, 0 < (ε : ℝ).toNNReal ∧
      0 < (P.law origin : Measure Ω) (rationalHolding P (ε : ℝ).toNNReal)) ↔
    ∃ (T : ℝ≥0) (r : ℝ), 0 < T ∧ 0 < r ∧ ∀ gaps : List ℝ≥0,
      (∀ h ∈ gaps, 0 < h) → gaps.sum ≤ T →
        r ≤ ((P.law origin : Measure Ω) (gridEvent P gaps)).toReal := by
  let μ : Measure Ω := P.law origin
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P.law origin : Measure Ω))
  constructor
  · rintro ⟨ε, hε, hmass⟩
    let T := (ε : ℝ).toNNReal / 2
    refine ⟨T, (μ (rationalHolding P (ε : ℝ).toNNReal)).toReal, by dsimp [T]; positivity,
      ENNReal.toReal_pos hmass.ne' (measure_ne_top _ _), ?_⟩
    intro gaps _ hsum
    have hT : T < (ε : ℝ).toNNReal := div_lt_self hε (by norm_num)
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono_ae (rationalHolding_ae_subset_gridEvent P (hsum.trans_lt hT)))
  · rintro ⟨T, r, hT, hr, hgrid⟩
    obtain ⟨ε, _, hε, hεT⟩ := (NNReal.lt_iff_exists_rat_btwn (0 : ℝ≥0) T).mp hT
    refine ⟨ε, hε, ?_⟩
    let Q := {q : ℚ // (q : ℝ).toNNReal ∈ Ioo 0 (ε : ℝ).toNNReal}
    let A (q : Q) := rationalObservation P q.val
    change 0 < μ (⋂ q, A q)
    refine (FellerCountableHolding.positive_all_iff_finite μ A (fun q =>
      P.measurable_X _ (measurableSet_singleton _))).mpr
      ⟨ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr, fun I => ?_⟩
    classical
    let times := I.image (fun q : Q => (q.val : ℝ).toNNReal)
    have htimes : ∀ t ∈ times, t ∈ Ioc 0 T := by
      intro t ht
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨q.property.1, (q.property.2.trans hεT).le⟩
    obtain ⟨gaps, hpos, hsum, hnodes⟩ := exists_grid_for_finset times htimes
    have hsub : gridEvent P gaps ⊆ ⋂ q ∈ I, A q := by
      intro ω hω
      simp only [mem_iInter]
      intro q hq
      exact hω _ (hnodes _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    exact ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
      (hgrid gaps hpos hsum)).trans (measure_mono hsub)

private theorem sum_map_nnreal_coe (gaps : List ℝ≥0) :
    (gaps.map (fun x : ℝ≥0 => (x : ℝ))).sum = (gaps.sum : ℝ) := by
  induction gaps with
  | nil => simp
  | cons h gaps ih => simp [ih]

private theorem positive_grid_iff_diagonal (P : FellerProcess Ω) :
    (∃ (T : ℝ≥0) (r : ℝ), 0 < T ∧ 0 < r ∧ ∀ gaps : List ℝ≥0,
      (∀ h ∈ gaps, 0 < h) → gaps.sum ≤ T →
        r ≤ ((P.law origin : Measure Ω) (gridEvent P gaps)).toReal) ↔
    ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T, 1 - returnProb P t ≤ C * (t : ℝ) := by
  let p (x : ℝ) := returnProb P x.toNNReal
  have hp : ∀ x, 0 < x → p x ∈ Icc (0 : ℝ) 1 := by
    intro x _
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (prob_le_one (μ := (P.law origin : Measure Ω)) (s := P.X x.toNNReal ⁻¹' {origin})))⟩
  have hiff := FellerHoldingGrid.positive_grid_iff_diagonal_bound hp
  constructor
  · rintro ⟨T, r, hT, hr, hgrid⟩
    have hg : ∀ g : List ℝ, (∀ x ∈ g, 0 < x) → g.sum ≤ (T : ℝ) →
        r ≤ FellerHoldingGrid.gridProduct p g := by
      intro g hpos hsum
      let gaps := g.map Real.toNNReal
      have hpos' : ∀ t ∈ gaps, 0 < t := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        exact Real.toNNReal_pos.mpr (hpos s hs)
      have hmap : gaps.map (fun x : ℝ≥0 => (x : ℝ)) = g := by
        calc
          _ = g.map id := by
            rw [List.map_map]
            exact List.map_congr_left (fun t ht => Real.coe_toNNReal t (hpos t ht).le)
          _ = g := List.map_id g
      have hsum' : gaps.sum ≤ T := by
        rw [← NNReal.coe_le_coe, ← sum_map_nnreal_coe, hmap]
        exact hsum
      simpa [gridEvent_probability, FellerHoldingGrid.gridProduct, gaps, p, List.map_map,
        Function.comp_def] using hgrid gaps hpos' hsum'
    obtain ⟨T', C, hT', hC, h⟩ := hiff.mp ⟨T, r, hT, hr, hg⟩
    refine ⟨⟨T', hT'.le⟩, C, hT', hC, fun t ht => ?_⟩
    simpa [p] using h (t : ℝ) ⟨ht.1, ht.2⟩
  · rintro ⟨T, C, hT, hC, h⟩
    have hReal : ∀ t ∈ Ioc (0 : ℝ) (T : ℝ), 1 - p t ≤ C * t := by
      intro t ht
      have hle : t.toNNReal ≤ T := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1.le]
        exact ht.2
      simpa [p, Real.coe_toNNReal _ ht.1.le] using h t.toNNReal
        ⟨Real.toNNReal_pos.mpr ht.1, hle⟩
    obtain ⟨T', r, hT', hr, hg⟩ := hiff.mpr ⟨T, C, hT, hC, hReal⟩
    refine ⟨⟨T', hT'.le⟩, r, hT', hr, fun gaps hpos hsum => ?_⟩
    let g := gaps.map (fun x : ℝ≥0 => (x : ℝ))
    have hgpos : ∀ x ∈ g, 0 < x := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact hpos t ht
    have hgsum : g.sum ≤ T' := by
      rw [sum_map_nnreal_coe]
      exact hsum
    simpa [gridEvent_probability, FellerHoldingGrid.gridProduct, g, p, List.map_map,
      Function.comp_def] using hg g hgpos hgsum

/-- Positive probability of staying at the origin for some positive interval
is equivalent to a linear small-time bound on the probability of being away. -/
theorem FellerProcess.not_instantaneousAtZero_iff_diagonal_bound (P : FellerProcess Ω) :
    (¬ P.instantaneousAtZero) ↔ ∃ (T : ℝ≥0) (C : ℝ), 0 < T ∧ 0 ≤ C ∧
      ∀ t ∈ Ioc 0 T, 1 - returnProb P t ≤ C * (t : ℝ) :=
  (not_instantaneous_iff_rationalHolding P).trans
    ((positive_rationalHolding_iff_grid P).trans (positive_grid_iff_diagonal P))

end OMA.S_mo_426390

end

open OMA.S_mo_426390 in
theorem OMA.solution : type_of% @OMA.S_mo_426390.main := by
  classical
  refine ⟨fun graph => ¬ boundedGraph graph, ?_⟩
  intro Ω _ P
  have h := (boundedGraph_iff_local_increment_bound P P.norm_T_apply_le).trans
    P.local_increment_bound_iff_diagonal_bound
  have detector := h.trans P.not_instantaneousAtZero_iff_diagonal_bound.symm
  simpa only [not_not] using not_congr detector
