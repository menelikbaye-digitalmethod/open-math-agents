import OMAStatements.S_mo_304566

/-
Crux: For every type Ω with a measurable space, every probability measure P on Ω,
every W : ℝ≥0 → Ω → ℝ with IsBrownianReal W P, and every t : ℝ≥0,
Tendsto (fun p : ℕ × ℕ ↦
  eLpNorm (fun ω ↦ signItoSum W p.1 t ω - signItoSum W p.2 t ω) 2 P) atTop (𝓝 0).

The discrete isometry is proved by computing the covariance of two weighted
increments. Its weight is the length of the overlap of their time intervals.
-/

open MeasureTheory ProbabilityTheory Filter Set
open OMA.S_mo_304566
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

noncomputable section

private theorem measurable_realSign : Measurable Real.sign := by
  unfold Real.sign
  exact measurable_const.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_const.ite (measurableSet_lt measurable_const measurable_id) measurable_const)

private theorem norm_realSign_le (x : ℝ) : ‖Real.sign x‖ ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> simp [h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

private def past (W : ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (ω : Ω) : Iic c → ℝ :=
  fun s ↦ W s ω

private def future (W : ℝ≥0 → Ω → ℝ) (c : ℝ≥0) (ω : Ω) (u : ℝ≥0) : ℝ :=
  W (c + u) ω - W c ω

private theorem integral_past_mul_future (hW : IsPreBrownianReal W P) (c : ℝ≥0)
    {f : (Iic c → ℝ) → ℝ} {g : (ℝ≥0 → ℝ) → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hfa : AEMeasurable (fun ω ↦ f (past W c ω)) P)
    (hga : AEMeasurable (fun ω ↦ g (future W c ω)) P) :
    (∫ ω, f (past W c ω) * g (future W c ω) ∂P) =
      (∫ ω, f (past W c ω) ∂P) * ∫ ω, g (future W c ω) ∂P := by
  exact ((hW.indepFun_shift c).symm.comp hf hg).integral_fun_mul_eq_mul_integral
    hfa.aestronglyMeasurable hga.aestronglyMeasurable

private theorem future_cov (hW : IsPreBrownianReal W P) (c u v : ℝ≥0) :
    (∫ ω, future W c ω u * future W c ω v ∂P) = (min u v : ℝ≥0) := by
  have hu := (hW.shift c).integral_eval u
  have hv := (hW.shift c).integral_eval v
  have h := (hW.shift c).covariance_eval u v
  change (∫ ω, (future W c ω u - P[fun ω ↦ future W c ω u]) *
    (future W c ω v - P[fun ω ↦ future W c ω v]) ∂P) = _ at h
  change P[fun ω ↦ future W c ω u] = 0 at hu
  change P[fun ω ↦ future W c ω v] = 0 at hv
  simpa only [hu, hv, sub_zero] using h

omit [MeasurableSpace Ω] in
private theorem future_sub (W : ℝ≥0 → Ω → ℝ) {c d : ℝ≥0}
    (hcd : c ≤ d) (ω : Ω) : future W c ω (d - c) = W d ω - W c ω := by
  simp [future, add_comm c, tsub_add_cancel_of_le hcd]

private theorem memLp_inc (hW : IsPreBrownianReal W P) (a b : ℝ≥0) :
    MemLp (fun ω ↦ W b ω - W a ω) 2 P :=
  (hW.hasLaw_sub b a).hasGaussianLaw.memLp_two

private theorem memLp_weightedInc (hW : IsPreBrownianReal W P)
    {f : Ω → ℝ} (hf : AEMeasurable f P) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C)
    (a b : ℝ≥0) : MemLp (fun ω ↦ f ω * (W b ω - W a ω)) 2 P := by
  exact (memLp_inc hW a b).of_le_mul (hf.mul (memLp_inc hW a b).aemeasurable).aestronglyMeasurable
    (.of_forall fun ω ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ω) (norm_nonneg _))

private theorem integral_past_weighted_inc (hW : IsPreBrownianReal W P) {c d : ℝ≥0}
    (hcd : c ≤ d) {f : (Iic c → ℝ) → ℝ} (hf : Measurable f)
    (hfa : AEMeasurable (fun ω ↦ f (past W c ω)) P) :
    (∫ ω, f (past W c ω) * (W d ω - W c ω) ∂P) = 0 := by
  simp_rw [← future_sub W hcd]
  have he := integral_past_mul_future hW c hf (measurable_pi_apply (d - c)) hfa
    ((hW.shift c).aemeasurable (d - c))
  rw [he]
  change (∫ ω, f (past W c ω) ∂P) * P[(fun u ω ↦ W (c + u) ω - W c ω) (d - c)] = 0
  rw [(hW.shift c).integral_eval, mul_zero]

private theorem weighted_inc_overlap_ordered (hW : IsPreBrownianReal W P)
    {a b c d : ℝ≥0} (hac : a ≤ c) (hcd : c ≤ d)
    {f : (Iic c → ℝ) → ℝ} (hf : Measurable f) {C : ℝ}
    (hfa : AEMeasurable (fun ω ↦ f (past W c ω)) P)
    (hC : ∀ ω, ‖f (past W c ω)‖ ≤ C) :
    (∫ ω, (f (past W c ω) * (W b ω - W a ω)) * (W d ω - W c ω) ∂P) =
      max ((min b d : ℝ≥0) - (c : ℝ)) 0 * ∫ ω, f (past W c ω) ∂P := by
  by_cases hbc : b ≤ c
  · have hg : Measurable (fun x : Iic c → ℝ ↦ f x * (x ⟨b, hbc⟩ - x ⟨a, hac⟩)) :=
      hf.mul ((measurable_pi_apply _).sub (measurable_pi_apply _))
    have he := integral_past_weighted_inc hW hcd hg
      (hfa.mul ((hW.aemeasurable b).sub (hW.aemeasurable a)))
    dsimp only [past] at he
    rw [he, max_eq_right, zero_mul]
    exact sub_nonpos.mpr (by exact_mod_cast (min_le_left b d).trans hbc)
  · have hcb : c ≤ b := le_of_not_ge hbc
    have hsplit : ∀ ω, (f (past W c ω) * (W b ω - W a ω)) * (W d ω - W c ω) =
        (f (past W c ω) * (W c ω - W a ω)) * (W d ω - W c ω) +
        (f (past W c ω) * (W b ω - W c ω)) * (W d ω - W c ω) := by
      intro ω
      ring
    have hi (s t : ℝ≥0) :
        Integrable (fun ω ↦ (f (past W c ω) * (W t ω - W s ω)) * (W d ω - W c ω)) P :=
      (memLp_weightedInc hW hfa hC s t).integrable_mul
        (memLp_inc hW c d)
    simp_rw [hsplit]
    rw [integral_add (hi a c) (hi c b)]
    have hg : Measurable (fun x : Iic c → ℝ ↦ f x * (x ⟨c, mem_Iic.2 le_rfl⟩ - x ⟨a, hac⟩)) :=
      hf.mul ((measurable_pi_apply (⟨c, mem_Iic.2 le_rfl⟩ : Iic c)).sub
        (measurable_pi_apply (⟨a, hac⟩ : Iic c)))
    have he := integral_past_weighted_inc hW hcd hg
      (hfa.mul ((hW.aemeasurable c).sub (hW.aemeasurable a)))
    dsimp only [past] at he
    rw [he, zero_add]
    simp_rw [mul_assoc, ← future_sub W hcb, ← future_sub W hcd]
    have he' := integral_past_mul_future hW c hf
      ((measurable_pi_apply (b - c)).mul (measurable_pi_apply (d - c))) hfa
      (((hW.shift c).aemeasurable (b - c)).mul ((hW.shift c).aemeasurable (d - c)))
    simp only [Pi.mul_apply] at he'
    rw [he', future_cov hW, mul_comm, max_eq_left (sub_nonneg.mpr (by
      exact_mod_cast le_min hcb hcd))]
    have hmin : min (b - c) (d - c) = min b d - c := by
      rcases le_total b d with h | h
      · rw [min_eq_left h, min_eq_left (tsub_le_tsub_right h c)]
      · rw [min_eq_right h, min_eq_right (tsub_le_tsub_right h c)]
    rw [hmin, NNReal.coe_sub (le_min hcb hcd)]

private def signInc (W : ℝ≥0 → Ω → ℝ) (a b : ℝ≥0) (ω : Ω) : ℝ :=
  Real.sign (W a ω) * (W b ω - W a ω)

private theorem memLp_signInc (hW : IsPreBrownianReal W P) (a b : ℝ≥0) :
    MemLp (signInc W a b) 2 P :=
  memLp_weightedInc hW (measurable_realSign.comp_aemeasurable (hW.aemeasurable a))
    (fun _ ↦ norm_realSign_le _) a b

private theorem signInc_overlap (hW : IsPreBrownianReal W P)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ ω, signInc W a b ω * signInc W c d ω ∂P) =
      (volume : Measure ℝ).real (Ico (a : ℝ) b ∩ Ico (c : ℝ) d) *
        ∫ ω, Real.sign (W a ω) * Real.sign (W c ω) ∂P := by
  wlog hac : a ≤ c generalizing a b c d
  · simpa only [mul_comm, inter_comm] using
      this hcd hab (le_of_not_ge hac)
  rw [Ico_inter_Ico, sup_eq_right.mpr (by exact_mod_cast hac), Real.volume_real_Ico]
  rw [show min (b : ℝ) (d : ℝ) = ((min b d : ℝ≥0) : ℝ) by
    rcases le_total b d with h | h
    · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
    · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]]
  let f : (Iic c → ℝ) → ℝ :=
    fun x ↦ Real.sign (x ⟨a, hac⟩) * Real.sign (x ⟨c, mem_Iic.2 le_rfl⟩)
  have hf : Measurable f :=
    (measurable_realSign.comp (measurable_pi_apply _)).mul
      (measurable_realSign.comp (measurable_pi_apply _))
  have hfa : AEMeasurable (fun ω ↦ f (past W c ω)) P :=
    (measurable_realSign.comp_aemeasurable (hW.aemeasurable a)).mul
      (measurable_realSign.comp_aemeasurable (hW.aemeasurable c))
  have hC (ω : Ω) : ‖f (past W c ω)‖ ≤ 1 := by
    change ‖Real.sign (W a ω) * Real.sign (W c ω)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (norm_realSign_le _) (norm_nonneg _) (norm_realSign_le _)
  have he := weighted_inc_overlap_ordered hW (b := b) hac hcd hf hfa hC
  change _ = max _ 0 * ∫ ω, Real.sign (W a ω) * Real.sign (W c ω) ∂P at he
  rw [← he]
  apply integral_congr_ae
  exact .of_forall fun ω ↦ by unfold signInc f past; ring

private theorem memLp_signItoSum (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    MemLp (signItoSum W n t) 2 P := by
  exact memLp_finsetSum (Finset.range _) fun k _ ↦
    memLp_signInc hW (gridPoint n k t) (gridPoint n (k + 1) t)

private def cell (n k : ℕ) (t : ℝ≥0) : Set ℝ :=
  Ico (gridPoint n k t : ℝ) (gridPoint n (k + 1) t : ℝ)

private theorem cell_subset (n k : ℕ) (t : ℝ≥0) : cell n k t ⊆ Ico 0 (t : ℝ) :=
  fun _ hr ↦ ⟨(gridPoint n k t).coe_nonneg.trans hr.1,
    hr.2.trans_le (by exact_mod_cast min_le_left t _)⟩

private theorem cell_measurable (n k : ℕ) (t : ℝ≥0) : MeasurableSet (cell n k t) :=
  measurableSet_Ico

private theorem cell_mono (n k : ℕ) (t : ℝ≥0) :
    gridPoint n k t ≤ gridPoint n (k + 1) t := by
  unfold gridPoint
  exact min_le_min_left _ (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity))

private theorem coe_gridPoint (n k : ℕ) (t : ℝ≥0) :
    (gridPoint n k t : ℝ) = min (t : ℝ) ((k : ℝ) / (2 : ℝ) ^ n) := by
  unfold gridPoint
  rfl

private def dyadicLeft (n : ℕ) (r : ℝ≥0) : ℝ≥0 :=
  (⌊(2 : ℝ) ^ n * (r : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n

private theorem dyadicLeft_le (n : ℕ) (r : ℝ≥0) : dyadicLeft n r ≤ r := by
  apply NNReal.coe_le_coe.mp
  change ((⌊(2 : ℝ) ^ n * (r : ℝ)⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0).val ≤ _
  exact (div_le_iff₀ (by positivity)).2 (by
    rw [mul_comm]
    exact Nat.floor_le (by positivity))

private theorem dyadicLeft_tendsto (r : ℝ≥0) :
    Tendsto (fun n ↦ dyadicLeft n r) atTop (𝓝 r) := by
  apply NNReal.tendsto_coe.mp
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun n : ℕ ↦ (r : ℝ) - (1 / 2 : ℝ) ^ n) atTop (𝓝 (r : ℝ)) := by
    simpa using tendsto_const_nhds.sub hpow (a := (r : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_
    (fun n ↦ NNReal.coe_le_coe.2 (dyadicLeft_le n r))
  intro n
  have hpow' : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h := Nat.lt_floor_add_one ((2 : ℝ) ^ n * (r : ℝ))
  unfold dyadicLeft
  push_cast
  rw [div_pow, one_pow]
  apply (le_div_iff₀ hpow').2
  rw [sub_mul, div_mul_cancel₀ _ hpow'.ne']
  linarith

private theorem mem_cell_iff (n k : ℕ) {t r : ℝ≥0} (hrt : r < t) :
    (r : ℝ) ∈ cell n k t ↔ k = ⌊(2 : ℝ) ^ n * (r : ℝ)⌋₊ := by
  have hn : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hrt' : (r : ℝ) < (t : ℝ) := by exact_mod_cast hrt
  simp only [cell, mem_Ico, coe_gridPoint, min_le_iff, lt_min_iff, hrt',
    hrt'.not_ge, false_or, true_and, div_le_iff₀ hn, lt_div_iff₀ hn,
    Nat.cast_add, Nat.cast_one, mul_comm (r : ℝ)]
  rw [eq_comm (a := k)]
  exact (Nat.floor_eq_iff (a := (2 : ℝ) ^ n * (r : ℝ)) (by positivity)).symm

private def signStep (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (r : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range ⌈(2 : ℝ≥0) ^ n * t⌉₊,
    (cell n k t).indicator (fun _ ↦ Real.sign (W (gridPoint n k t) ω)) r

omit [MeasurableSpace Ω] in
private theorem signStep_eq (W : ℝ≥0 → Ω → ℝ) (n : ℕ) {t r : ℝ≥0} (hrt : r < t) (ω : Ω) :
    signStep W n t r ω = Real.sign (W (dyadicLeft n r) ω) := by
  let k := ⌊(2 : ℝ) ^ n * (r : ℝ)⌋₊
  have hk : k ∈ Finset.range ⌈(2 : ℝ≥0) ^ n * t⌉₊ := by
    rw [Finset.mem_range, Nat.lt_ceil]
    apply NNReal.coe_lt_coe.mp
    push_cast
    exact (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ n * r)).trans_lt
      (mul_lt_mul_of_pos_left (by exact_mod_cast hrt) (by positivity))
  unfold signStep
  rw [Finset.sum_eq_single_of_mem k hk
    (fun j _ hj ↦ indicator_of_notMem (fun h ↦ hj ((mem_cell_iff n j hrt).1 h)) _)]
  rw [indicator_of_mem ((mem_cell_iff n k hrt).2 rfl)]
  change Real.sign (W (min t (dyadicLeft n r)) ω) = _
  rw [min_eq_right ((dyadicLeft_le _ _).trans hrt.le)]

omit [MeasurableSpace Ω] in
private theorem signStep_zero (W : ℝ≥0 → Ω → ℝ) (n : ℕ) {t : ℝ≥0} {r : ℝ}
    (hr : r ∉ Ico 0 (t : ℝ)) (ω : Ω) : signStep W n t r ω = 0 := by
  unfold signStep
  exact Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun h ↦ hr (cell_subset n i t h)) _

omit [MeasurableSpace Ω] in
private theorem norm_signStep_le (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (r : ℝ) (ω : Ω) :
    ‖signStep W n t r ω‖ ≤ 1 := by
  by_cases hr : r ∈ Ico 0 (t : ℝ)
  · let r' : ℝ≥0 := ⟨r, hr.1⟩
    have hrt : r' < t := hr.2
    change ‖signStep W n t r' ω‖ ≤ 1
    rw [signStep_eq W n hrt]
    exact norm_realSign_le _
  · simp [signStep_zero W n hr]

private theorem integrable_bounded [IsFiniteMeasure P] {f : Ω → ℝ}
    (hf : AEMeasurable f P) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) : Integrable f P :=
  (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall hC)

private theorem integral_sum_mul_sum {s v : Finset ℕ} {f g : ℕ → Ω → ℝ}
    (hi : ∀ i ∈ s, ∀ j ∈ v, Integrable (fun ω ↦ f i ω * g j ω) P) :
    (∫ ω, (∑ i ∈ s, f i ω) * (∑ j ∈ v, g j ω) ∂P) =
      ∑ i ∈ s, ∑ j ∈ v, ∫ ω, f i ω * g j ω ∂P := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum s (fun i hi' ↦ integrable_finsetSum v (hi i hi'))]
  exact Finset.sum_congr rfl fun i hi' ↦ integral_finsetSum v (hi i hi')

private theorem ae_sign (hW : IsPreBrownianReal W P) (a : ℝ≥0) :
    AEMeasurable (fun ω ↦ Real.sign (W a ω)) P :=
  measurable_realSign.comp_aemeasurable (hW.aemeasurable a)

private theorem integrable_sign_mul [IsFiniteMeasure P] (hW : IsPreBrownianReal W P) (a c : ℝ≥0) :
    Integrable (fun ω ↦ Real.sign (W a ω) * Real.sign (W c ω)) P := by
  apply integrable_bounded ((ae_sign hW a).mul (ae_sign hW c))
  intro ω
  change ‖Real.sign (W a ω) * Real.sign (W c ω)‖ ≤ 1
  rw [norm_mul]
  exact mul_le_one₀ (norm_realSign_le _) (norm_nonneg _) (norm_realSign_le _)

private def stepCross (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (n m : ℕ) (t : ℝ≥0) (r : ℝ) : ℝ :=
  ∫ ω, signStep W n t r ω * signStep W m t r ω ∂P

private theorem stepCross_formula [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    (n m : ℕ) (t : ℝ≥0) :
    stepCross P W n m t = fun r ↦
      ∑ i ∈ Finset.range ⌈(2 : ℝ≥0) ^ n * t⌉₊, ∑ j ∈ Finset.range ⌈(2 : ℝ≥0) ^ m * t⌉₊,
        (cell n i t ∩ cell m j t).indicator
          (fun _ ↦ ∫ ω, Real.sign (W (gridPoint n i t) ω) *
            Real.sign (W (gridPoint m j t) ω) ∂P) r := by
  classical
  funext r
  unfold stepCross signStep
  have hi (i j : ℕ) : Integrable (fun ω ↦
      (cell n i t).indicator (fun _ ↦ Real.sign (W (gridPoint n i t) ω)) r *
        (cell m j t).indicator (fun _ ↦ Real.sign (W (gridPoint m j t) ω)) r) P := by
    by_cases hn : r ∈ cell n i t <;> by_cases hm : r ∈ cell m j t
    all_goals simp only [hn, hm, indicator_of_mem, indicator_of_notMem, not_false_eq_true,
      zero_mul, mul_zero]
    · exact integrable_sign_mul hW _ _
    all_goals exact integrable_zero _ _ _
  rw [integral_sum_mul_sum (fun i _ j _ ↦ hi i j)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hn : r ∈ cell n i t <;> by_cases hm : r ∈ cell m j t <;>
    simp [hn, hm]

private theorem integrable_stepCross [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    (n m : ℕ) (t : ℝ≥0) : Integrable (stepCross P W n m t) volume := by
  rw [stepCross_formula hW]
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  refine (integrableOn_const ?_).integrable_indicator
    ((cell_measurable n i t).inter (cell_measurable m j t))
  refine ne_top_of_le_ne_top ?_ (measure_mono
    (inter_subset_left.trans (cell_subset n i t)) : volume _ ≤ volume (Ico (0 : ℝ) t))
  simp [Real.volume_Ico]

private theorem signItoSum_cross [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    (n m : ℕ) (t : ℝ≥0) :
    (∫ ω, signItoSum W n t ω * signItoSum W m t ω ∂P) =
      ∫ r, stepCross P W n m t r := by
  change (∫ ω, (∑ i ∈ Finset.range _, signInc W (gridPoint n i t) (gridPoint n (i + 1) t) ω) *
    (∑ j ∈ Finset.range _, signInc W (gridPoint m j t) (gridPoint m (j + 1) t) ω) ∂P) = _
  rw [integral_sum_mul_sum (fun i _ j _ ↦ (memLp_signInc hW _ _).integrable_mul
    (memLp_signInc hW _ _)), stepCross_formula hW]
  have hi (i j : ℕ) : Integrable ((cell n i t ∩ cell m j t).indicator
      (fun _ ↦ ∫ ω, Real.sign (W (gridPoint n i t) ω) *
        Real.sign (W (gridPoint m j t) ω) ∂P)) volume := by
    refine (integrableOn_const ?_).integrable_indicator
      ((cell_measurable n i t).inter (cell_measurable m j t))
    refine ne_top_of_le_ne_top ?_ (measure_mono
      (inter_subset_left.trans (cell_subset n i t)) : volume _ ≤ volume (Ico (0 : ℝ) t))
    simp [Real.volume_Ico]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [signInc_overlap hW (cell_mono n i t) (cell_mono m j t),
    integral_indicator_const _ ((cell_measurable n i t).inter (cell_measurable m j t))]
  rfl

private theorem integral_sub_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f g : A → ℝ} (hf : Integrable (fun x ↦ f x * f x) μ)
    (hg : Integrable (fun x ↦ g x * g x) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, (f x - g x) ^ 2 ∂μ) =
      (∫ x, f x * f x ∂μ) + (∫ x, g x * g x ∂μ) - 2 * ∫ x, f x * g x ∂μ := by
  have he (x : A) : (f x - g x) ^ 2 = (f x * f x + g x * g x) - 2 * (f x * g x) := by
    ring
  simp_rw [he]
  rw [integral_sub (by exact hf.add hg) (hfg.const_mul 2), integral_add hf hg, integral_const_mul]

private theorem ae_signStep (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) (r : ℝ) :
    AEMeasurable (signStep W n t r) P := by
  by_cases hr : r ∈ Ico 0 (t : ℝ)
  · let s : ℝ≥0 := ⟨r, hr.1⟩
    have hs : s < t := hr.2
    change AEMeasurable (signStep W n t s) P
    exact (ae_sign hW _).congr (.of_forall fun ω ↦ (signStep_eq W n hs ω).symm)
  · exact aemeasurable_const.congr (.of_forall fun ω ↦ (signStep_zero W n hr ω).symm)

private theorem integrable_signStep_mul [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    (n m : ℕ) (t : ℝ≥0) (r : ℝ) :
    Integrable (fun ω ↦ signStep W n t r ω * signStep W m t r ω) P := by
  refine integrable_bounded ((ae_signStep hW n t r).mul (ae_signStep hW m t r)) (C := 1) ?_
  intro ω
  rw [norm_mul]
  exact mul_le_one₀ (norm_signStep_le W n t r ω) (norm_nonneg _) (norm_signStep_le W m t r ω)

private def stepEnergy (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (n m : ℕ) (t : ℝ≥0) (r : ℝ) : ℝ :=
  ∫ ω, (signStep W n t r ω - signStep W m t r ω) ^ 2 ∂P

private theorem stepEnergy_eq [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    (n m : ℕ) (t : ℝ≥0) (r : ℝ) :
    stepEnergy P W n m t r = stepCross P W n n t r + stepCross P W m m t r -
      2 * stepCross P W n m t r :=
  integral_sub_sq (integrable_signStep_mul hW n n t r)
    (integrable_signStep_mul hW m m t r) (integrable_signStep_mul hW n m t r)

private theorem signItoSum_energy [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    (n m : ℕ) (t : ℝ≥0) :
    (∫ ω, (signItoSum W n t ω - signItoSum W m t ω) ^ 2 ∂P) =
      ∫ r, stepEnergy P W n m t r := by
  rw [integral_sub_sq ((memLp_signItoSum hW n t).integrable_mul (memLp_signItoSum hW n t))
    ((memLp_signItoSum hW m t).integrable_mul (memLp_signItoSum hW m t))
    ((memLp_signItoSum hW n t).integrable_mul (memLp_signItoSum hW m t))]
  simp_rw [signItoSum_cross hW, stepEnergy_eq hW]
  have hn := integrable_stepCross hW n n t
  have hm := integrable_stepCross hW m m t
  have hnm := integrable_stepCross hW n m t
  rw [integral_sub (by exact hn.add hm) (hnm.const_mul 2), integral_add hn hm, integral_const_mul]

omit [MeasurableSpace Ω] in
private theorem norm_signStep_sub_sq_le (n m : ℕ) (t : ℝ≥0) (r : ℝ) (ω : Ω) :
    ‖(signStep W n t r ω - signStep W m t r ω) ^ 2‖ ≤ 4 := by
  have h : ‖signStep W n t r ω - signStep W m t r ω‖ ≤ 2 := by
    exact (norm_sub_le _ _).trans ((add_le_add (norm_signStep_le W n t r ω)
      (norm_signStep_le W m t r ω)).trans (by norm_num))
  rw [norm_pow, show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).2 h

private theorem ae_eval_ne_zero (hW : IsPreBrownianReal W P) {s : ℝ≥0} (hs : s ≠ 0) :
    ∀ᵐ ω ∂P, W s ω ≠ 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hs
  have hm : Measurable (fun x : ℝ ↦ x ≠ 0) :=
    measurableSet_setOfPred.mp (measurableSet_singleton (0 : ℝ)).compl
  exact ((hW.hasLaw_eval s).ae_iff hm).2 ((gaussianReal 0 s).ae_ne 0)

omit [MeasurableSpace Ω] in
private theorem eventually_sign_dyadicLeft {s : ℝ≥0} {ω : Ω}
    (hc : Continuous (W · ω)) (hs : W s ω ≠ 0) :
    ∀ᶠ n in atTop, Real.sign (W (dyadicLeft n s) ω) = Real.sign (W s ω) := by
  have hh : Tendsto (fun n ↦ W (dyadicLeft n s) ω) atTop (𝓝 (W s ω)) :=
    hc.continuousAt.tendsto.comp (dyadicLeft_tendsto s)
  rcases lt_or_gt_of_ne hs with h | h
  · filter_upwards [hh.eventually (Iio_mem_nhds h)] with n hn
    change W (dyadicLeft n s) ω < 0 at hn
    rw [Real.sign_of_neg hn, Real.sign_of_neg h]
  · filter_upwards [hh.eventually (Ioi_mem_nhds h)] with n hn
    change 0 < W (dyadicLeft n s) ω at hn
    rw [Real.sign_of_pos hn, Real.sign_of_pos h]

private theorem stepEnergy_at_time [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    (t : ℝ≥0) (r : ℝ) (hr : r ≠ 0) :
    Tendsto (fun p : ℕ × ℕ ↦ stepEnergy P W p.1 p.2 t r) atTop (𝓝 0) := by
  by_cases hrt : r ∈ Ico 0 (t : ℝ)
  · let s : ℝ≥0 := ⟨r, hrt.1⟩
    have hst : s < t := hrt.2
    have hs : s ≠ 0 := fun h ↦ hr (congrArg Subtype.val h)
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := P) (l := (atTop : Filter (ℕ × ℕ))) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 4)
      (.of_forall fun p ↦ (((ae_signStep hW.toIsPreBrownianReal p.1 t r).sub
        (ae_signStep hW.toIsPreBrownianReal p.2 t r)).pow_const 2).aestronglyMeasurable)
      (.of_forall fun p ↦ .of_forall fun ω ↦ norm_signStep_sub_sq_le p.1 p.2 t r ω)
      (integrable_const 4) ?_
    · simpa only [integral_zero, stepEnergy, Pi.sub_apply] using h
    filter_upwards [hW.cont, ae_eval_ne_zero hW.toIsPreBrownianReal hs] with ω hc hn
    refine tendsto_const_nhds.congr' (eventually_atTop_prod_self.2 ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_sign_dyadicLeft hc hn)
    refine ⟨N, fun n m hn hm ↦ ?_⟩
    change 0 = (signStep W n t s ω - signStep W m t s ω) ^ 2
    rw [signStep_eq W n hst, signStep_eq W m hst, hN n hn, hN m hm, sub_self]
    norm_num
  · have he (n m : ℕ) : stepEnergy P W n m t r = 0 := by
      simp [stepEnergy, signStep_zero W _ hrt]
    simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ × ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

private theorem stepEnergy_tendsto [IsProbabilityMeasure P] (hW : IsBrownianReal W P) (t : ℝ≥0) :
    Tendsto (fun p : ℕ × ℕ ↦ ∫ r, stepEnergy P W p.1 p.2 t r) atTop (𝓝 0) := by
  let s : Set ℝ := Ico 0 (t : ℝ)
  have hi : Integrable (s.indicator (fun _ ↦ (4 : ℝ))) volume :=
    (integrableOn_const (by simp [s, Real.volume_Ico])).integrable_indicator measurableSet_Ico
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := (atTop : Filter (ℕ × ℕ)))
    (F := fun p ↦ stepEnergy P W p.1 p.2 t) (f := fun _ ↦ (0 : ℝ))
    (s.indicator fun _ ↦ 4) ?_ ?_ hi
    (((volume : Measure ℝ).ae_ne 0).mono fun r hr ↦ stepEnergy_at_time hW t r hr)
  · simpa only [integral_zero] using h
  · refine .of_forall fun p ↦ ?_
    change AEStronglyMeasurable (fun r ↦ stepEnergy P W p.1 p.2 t r) volume
    rw [show (fun r ↦ stepEnergy P W p.1 p.2 t r) =
      fun r ↦ stepCross P W p.1 p.1 t r + stepCross P W p.2 p.2 t r -
        2 * stepCross P W p.1 p.2 t r from funext (stepEnergy_eq hW.toIsPreBrownianReal _ _ _)]
    have hn := integrable_stepCross hW.toIsPreBrownianReal p.1 p.1 t
    have hm := integrable_stepCross hW.toIsPreBrownianReal p.2 p.2 t
    have hnm := integrable_stepCross hW.toIsPreBrownianReal p.1 p.2 t
    exact ((hn.add hm).sub (hnm.const_mul 2)).aestronglyMeasurable
  · refine .of_forall fun p ↦ .of_forall fun r ↦ ?_
    by_cases hr : r ∈ s
    · rw [indicator_of_mem hr]
      simpa [stepEnergy] using (norm_integral_le_of_norm_le_const (μ := P)
        (.of_forall fun ω ↦ norm_signStep_sub_sq_le (W := W) p.1 p.2 t r ω))
    · rw [indicator_of_notMem hr]
      simp [stepEnergy, signStep_zero W _ (show r ∉ Ico 0 (t : ℝ) from hr)]

private theorem eLpNorm_two_eq (f : Ω → ℝ) (hf : MemLp f 2 P) :
    eLpNorm f 2 P = ENNReal.ofReal (Real.sqrt (∫ ω, (f ω) ^ 2 ∂P)) := by
  rw [← ofReal_lpNorm hf, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp)
    hf.aestronglyMeasurable, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

private theorem signItoSum_cauchy [IsProbabilityMeasure P] (hW : IsBrownianReal W P) (t : ℝ≥0) :
    Tendsto (fun p : ℕ × ℕ ↦
      eLpNorm (fun ω ↦ signItoSum W p.1 t ω - signItoSum W p.2 t ω) 2 P) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℕ × ℕ ↦ ENNReal.ofReal (Real.sqrt
      (∫ r, stepEnergy P W p.1 p.2 t r))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (Real.continuous_sqrt.continuousAt.tendsto.comp
      (stepEnergy_tendsto hW t))
  refine h.congr (fun p ↦ ?_)
  rw [eLpNorm_two_eq (fun ω ↦ signItoSum W p.1 t ω - signItoSum W p.2 t ω)
    ((memLp_signItoSum hW.toIsPreBrownianReal p.1 t).sub
      (memLp_signItoSum hW.toIsPreBrownianReal p.2 t)),
    signItoSum_energy hW.toIsPreBrownianReal]

private theorem exists_signItoIntegral [IsProbabilityMeasure P] (hW : IsBrownianReal W P) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsSignItoIntegral P W Y ∧ ∀ t, MemLp (Y t) 2 P := by
  classical
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let h (t : ℝ≥0) (n : ℕ) := memLp_signItoSum hW.toIsPreBrownianReal n t
  let F (t : ℝ≥0) (n : ℕ) := (h t n).toLp (signItoSum W n t)
  have hc (t : ℝ≥0) : CauchySeq (F t) := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    refine (signItoSum_cauchy hW t).congr (fun p ↦ ?_)
    exact eLpNorm_congr_ae ((h t p.1).coeFn_toLp.sub (h t p.2).coeFn_toLp).symm
  choose Y hY using fun t ↦ cauchySeq_tendsto_of_complete (hc t)
  refine ⟨fun t ↦ Y t, fun t ↦ ?_, fun t ↦ Lp.memLp (Y t)⟩
  have hv := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (F t) (Y t)).1 (hY t)
  refine hv.congr (fun n ↦ ?_)
  exact eLpNorm_congr_ae ((h t n).coeFn_toLp.sub EventuallyEq.rfl)

private def unitSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

private theorem measurable_unitSign : Measurable unitSign :=
  measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const

private theorem unitSign_eq_sign {x : ℝ} (hx : x ≠ 0) : unitSign x = Real.sign x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [unitSign, h, Real.sign_of_neg h]
  · simp [unitSign, h.not_gt, Real.sign_of_pos h]

private theorem identDistrib_reflect [IsFiniteMeasure P]
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {F : Ω → A} {G : Ω → ℝ} {R : Ω → B} {reflect : B → B}
    (hF : AEMeasurable F P) (hG : AEMeasurable G P) (hR : AEMeasurable R P)
    (hr : Measurable reflect) (hs : (P.map R).map reflect = P.map R)
    (hi : IndepFun (fun ω ↦ (F ω, G ω)) R P) :
    IdentDistrib (fun ω ↦ (F ω, if G ω < 0 then reflect (R ω) else R ω))
      (fun ω ↦ (F ω, R ω)) P P := by
  let J : Ω → (A × ℝ) × B := fun ω ↦ ((F ω, G ω), R ω)
  let φ : (A × ℝ) × B → A × B := fun x ↦
    (x.1.1, if x.1.2 < 0 then reflect x.2 else x.2)
  let ψ : (A × ℝ) × B → A × B := fun x ↦ (x.1.1, x.2)
  have mJ : AEMeasurable J P := (hF.prodMk hG).prodMk hR
  have mφ : Measurable φ := measurable_fst.fst.prodMk
    ((hr.comp measurable_snd).ite (measurableSet_lt measurable_fst.snd measurable_const)
      measurable_snd)
  have mψ : Measurable ψ := measurable_fst.fst.prodMk measurable_snd
  refine ⟨mφ.comp_aemeasurable mJ, mψ.comp_aemeasurable mJ, ?_⟩
  change P.map (φ ∘ J) = P.map (ψ ∘ J)
  rw [← AEMeasurable.map_map_of_aemeasurable mφ.aemeasurable mJ,
    ← AEMeasurable.map_map_of_aemeasurable mψ.aemeasurable mJ]
  have hj : P.map J = (P.map (fun ω ↦ (F ω, G ω))).prod (P.map R) :=
    hi.map_prod_eq_prod_map_map (hF.prodMk hG) hR
  rw [hj]
  ext E hE
  rw [Measure.map_apply mφ hE, Measure.map_apply mψ hE,
    Measure.prod_apply (mφ hE), Measure.prod_apply (mψ hE)]
  refine lintegral_congr (fun x ↦ ?_)
  change P.map R {y | (x.1, if x.2 < 0 then reflect y else y) ∈ E} =
    P.map R {y | (x.1, y) ∈ E}
  by_cases hx : x.2 < 0
  · have he : MeasurableSet ((fun y : B ↦ (x.1, y)) ⁻¹' E) :=
      (measurable_const.prodMk measurable_id) hE
    have hh := congrArg (fun M : Measure B ↦ M ((fun y : B ↦ (x.1, y)) ⁻¹' E)) hs
    change (P.map R).map reflect ((fun y : B ↦ (x.1, y)) ⁻¹' E) =
      P.map R ((fun y : B ↦ (x.1, y)) ⁻¹' E) at hh
    rw [Measure.map_apply hr he] at hh
    have he' : {y | (x.1, if x.2 < 0 then reflect y else y) ∈ E} =
        reflect ⁻¹' ((fun y : B ↦ (x.1, y)) ⁻¹' E) := by
      ext y
      simp only [mem_ofPred_eq, mem_preimage, if_pos hx]
    rw [he']
    exact hh
  · simp only [if_neg hx]

private theorem preBrownian_eval_identDistrib {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    {I : Type*} [Fintype I] (τ : I → ℝ≥0) :
    IdentDistrib (fun ω i ↦ U (τ i) ω) (fun ω i ↦ V (τ i) ω) P P := by
  classical
  let s := Finset.univ.image τ
  have m : Measurable (fun x : s → ℝ ↦ fun i : I ↦ x ⟨τ i, by simp [s]⟩) :=
    measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _
  exact ((hU.hasLaw s).identDistrib (hV.hasLaw s)).comp m

private theorem identDistrib_signedTail [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    {I : Type*} [Fintype I] (c : ℝ≥0) (τ : I → ℝ≥0)
    (A : (Iic c → ℝ) → I → ℝ) (L : (Iic c → ℝ) → ℝ)
    (hA : Measurable A) (hL : Measurable L)
    (hAa : AEMeasurable (fun ω ↦ A (past W c ω)) P)
    (hLa : AEMeasurable (fun ω ↦ L (past W c ω)) P) :
    IdentDistrib
      (fun ω i ↦ A (past W c ω) i +
        unitSign (L (past W c ω)) * future W c ω (τ i))
      (fun ω i ↦ A (past W c ω) i + future W c ω (τ i)) P P := by
  let R : Ω → I → ℝ := fun ω i ↦ future W c ω (τ i)
  have hR : AEMeasurable R P :=
    aemeasurable_pi_lambda _ fun i ↦ (hW.shift c).aemeasurable (τ i)
  have hn : Measurable (fun x : I → ℝ ↦ -x) :=
    measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i).neg
  have hs := preBrownian_eval_identDistrib (hW.shift c).neg (hW.shift c) τ
  have he : (P.map R).map (fun x ↦ -x) = P.map R := by
    rw [AEMeasurable.map_map_of_aemeasurable hn.aemeasurable hR]
    exact hs.map_eq
  have hi := (hW.indepFun_shift c).symm.comp (hA.prodMk hL)
    (measurable_pi_lambda (fun x : ℝ≥0 → ℝ ↦ fun i ↦ x (τ i))
      fun _ ↦ measurable_pi_apply _)
  have hh := identDistrib_reflect hAa hLa hR hn he hi
  have hadd : Measurable (fun x : (I → ℝ) × (I → ℝ) ↦ fun i ↦ x.1 i + x.2 i) :=
    measurable_pi_lambda _ fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply i).comp measurable_snd)
  have hd := hh.comp hadd
  refine (IdentDistrib.of_ae_eq hd.aemeasurable_fst ?_).symm.trans hd
  exact .of_forall fun ω ↦ funext fun i ↦ by
    by_cases h : L (past W c ω) < 0 <;> simp [unitSign, h, R]

private def plainGrid (n k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0) ^ n

private theorem plainGrid_mono (n : ℕ) : Monotone (plainGrid n) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

private theorem gridPoint_le_plainGrid (n : ℕ) {j k : ℕ} (hj : j ≤ k) (t : ℝ≥0) :
    gridPoint n j t ≤ plainGrid n k :=
  (min_le_right t (plainGrid n j)).trans (plainGrid_mono n hj)

private def tailLabel (W : ℝ≥0 → Ω → ℝ) (n : ℕ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω => W (plainGrid n k) ω

private def unitTerm (W : ℝ≥0 → Ω → ℝ) (n j : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  unitSign (W (gridPoint n j t) ω) * (W (gridPoint n (j + 1) t) ω - W (gridPoint n j t) ω)

private def unitWalk (W : ℝ≥0 → Ω → ℝ) (n k : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range k, unitTerm W n j t ω) +
    unitSign (tailLabel W n k ω) * (W t ω - W (gridPoint n k t) ω)

omit [MeasurableSpace Ω] in
private theorem tail_eq_future (n k : ℕ) (t : ℝ≥0) (ω : Ω) :
    W t ω - W (gridPoint n k t) ω = future W (plainGrid n k) ω (t - plainGrid n k) := by
  change W t ω - W (min t (plainGrid n k)) ω = _
  rcases le_total t (plainGrid n k) with h | h
  · simp [future, min_eq_left h, tsub_eq_zero_of_le h]
  · rw [min_eq_right h, future_sub W h]

omit [MeasurableSpace Ω] in
private theorem unitWalk_succ (n k : ℕ) (t : ℝ≥0) (ω : Ω) :
    unitWalk W n (k + 1) t ω = (∑ j ∈ Finset.range k, unitTerm W n j t ω) +
      unitSign (W (plainGrid n k) ω) * (W t ω - W (gridPoint n k t) ω) := by
  unfold unitWalk
  rw [Finset.sum_range_succ]
  simp only [unitTerm, tailLabel]
  by_cases h : plainGrid n k ≤ t
  · have hk : gridPoint n k t = plainGrid n k := min_eq_right h
    rw [hk]
    ring
  · have hk : gridPoint n k t = t := min_eq_left (le_of_not_ge h)
    have hs : gridPoint n (k + 1) t = t :=
      min_eq_left ((le_of_not_ge h).trans (plainGrid_mono n (Nat.le_succ k)))
    rw [hk, hs]
    ring

private theorem identDistrib_unitWalk_step [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    {I : Type*} [Fintype I] (τ : I → ℝ≥0) (n k : ℕ) :
    IdentDistrib (fun ω i ↦ unitWalk W n (k + 1) (τ i) ω)
      (fun ω i ↦ unitWalk W n k (τ i) ω) P P := by
  let c := plainGrid n k
  let left (i : I) (j : Fin k) : Iic c :=
    ⟨gridPoint n j (τ i), gridPoint_le_plainGrid n j.isLt.le (τ i)⟩
  let right (i : I) (j : Fin k) : Iic c :=
    ⟨gridPoint n (j + 1) (τ i), gridPoint_le_plainGrid n j.isLt (τ i)⟩
  let A (x : Iic c → ℝ) (i : I) : ℝ :=
    ∑ j : Fin k, unitSign (x (left i j)) * (x (right i j) - x (left i j))
  have hA : Measurable A := measurable_pi_lambda _ fun i ↦
    Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_unitSign.comp (measurable_pi_apply (left i j))).mul
        ((measurable_pi_apply (right i j)).sub (measurable_pi_apply (left i j)))
  have hAa : AEMeasurable (fun ω ↦ A (past W c ω)) P :=
    aemeasurable_pi_lambda _ fun i ↦ Finset.aemeasurable_fun_sum _ fun j _ ↦
      (measurable_unitSign.comp_aemeasurable (hW.aemeasurable (left i j))).mul
        ((hW.aemeasurable (right i j)).sub (hW.aemeasurable (left i j)))
  let last : Iic c := ⟨plainGrid n (k - 1), plainGrid_mono n (Nat.sub_le _ _)⟩
  let L (x : Iic c → ℝ) := if k = 0 then 0 else x last
  have hL : Measurable L := by
    by_cases hk : k = 0
    · simp [L, hk]
    · simpa [L, hk] using measurable_pi_apply last
  have hLa : AEMeasurable (fun ω ↦ L (past W c ω)) P := by
    by_cases hk : k = 0
    · simp [L, hk]
    · simpa [L, hk, past] using hW.aemeasurable (last : ℝ≥0)
  let new : Iic c := ⟨c, mem_Iic.2 le_rfl⟩
  have hn := identDistrib_signedTail hW c (fun i ↦ τ i - c) A (fun x ↦ x new)
    hA (measurable_pi_apply new) hAa (hW.aemeasurable c)
  have ho := identDistrib_signedTail hW c (fun i ↦ τ i - c) A L hA hL hAa hLa
  have hprefix (ω : Ω) (i : I) : A (past W c ω) i =
      ∑ j ∈ Finset.range k, unitTerm W n j (τ i) ω := by
    exact Fin.sum_univ_eq_sum_range (fun j ↦ unitTerm W n j (τ i) ω) k
  have hlabel (ω : Ω) : L (past W c ω) = tailLabel W n k ω := by
    cases k <;> simp [L, last, past, tailLabel]
  have hs := hn.trans ho.symm
  convert hs using 1
  · funext ω i
    rw [unitWalk_succ, hprefix, tail_eq_future]
    rfl
  · funext ω i
    rw [unitWalk, hprefix, hlabel, tail_eq_future]

private theorem identDistrib_unitWalk [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    {I : Type*} [Fintype I] (τ : I → ℝ≥0) (n k : ℕ) :
    IdentDistrib (fun ω i ↦ unitWalk W n k (τ i) ω) (fun ω i ↦ W (τ i) ω) P P := by
  induction k with
  | zero =>
    refine (IdentDistrib.of_ae_eq (aemeasurable_pi_lambda _ fun i ↦ hW.aemeasurable (τ i)) ?_).symm
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    funext i
    simp [unitWalk, gridPoint, tailLabel, unitSign, hω]
  | succ k ih => exact (identDistrib_unitWalk_step hW τ n k).trans ih

private def unitSum (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range ⌈(2 : ℝ≥0) ^ n * t⌉₊, unitTerm W n j t ω

private theorem le_plainGrid_ceil (n : ℕ) (t : ℝ≥0) :
    t ≤ plainGrid n ⌈(2 : ℝ≥0) ^ n * t⌉₊ := by
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ≥0) ^ n)).2
  rw [mul_comm]
  exact Nat.le_ceil _

omit [MeasurableSpace Ω] in
private theorem unitWalk_eq_unitSum (n k : ℕ) (t : ℝ≥0)
    (hk : ⌈(2 : ℝ≥0) ^ n * t⌉₊ ≤ k) (ω : Ω) :
    unitWalk W n k t ω = unitSum W n t ω := by
  let r := ⌈(2 : ℝ≥0) ^ n * t⌉₊
  have he (j : ℕ) (hj : r ≤ j) : gridPoint n j t = t :=
    min_eq_left ((le_plainGrid_ceil n t).trans (plainGrid_mono n hj))
  unfold unitWalk unitSum
  rw [he k hk, sub_self, mul_zero, add_zero]
  exact (Finset.sum_subset (Finset.range_mono hk) fun j _ hj ↦ by
    have hrj : r ≤ j := Nat.le_of_not_gt (fun h ↦ hj (Finset.mem_range.mpr h))
    simp [unitTerm, he j hrj, he (j + 1) (hrj.trans (Nat.le_succ j))]).symm

private theorem identDistrib_unitSum [IsFiniteMeasure P] (hW : IsPreBrownianReal W P)
    {I : Type*} [Fintype I] (τ : I → ℝ≥0) (n : ℕ) :
    IdentDistrib (fun ω i ↦ unitSum W n (τ i) ω) (fun ω i ↦ W (τ i) ω) P P := by
  let k := Finset.univ.sup (fun i : I ↦ ⌈(2 : ℝ≥0) ^ n * τ i⌉₊)
  have he : (fun ω i ↦ unitWalk W n k (τ i) ω) = (fun ω i ↦ unitSum W n (τ i) ω) := by
    funext ω i
    exact unitWalk_eq_unitSum n k (τ i)
      (Finset.le_sup (f := fun j : I ↦ ⌈(2 : ℝ≥0) ^ n * τ j⌉₊) (Finset.mem_univ i)) ω
  simpa only [he] using identDistrib_unitWalk hW τ n k

private theorem preBrownian_eval_countable [IsFiniteMeasure P] {U V : ℝ≥0 → Ω → ℝ}
    (hU : IsPreBrownianReal U P) (hV : IsPreBrownianReal V P)
    {I : Type*} [Countable I] (τ : I → ℝ≥0) :
    IdentDistrib (fun ω i ↦ U (τ i) ω) (fun ω i ↦ V (τ i) ω) P P := by
  apply (identDistrib_iff_forall_finset_identDistrib
    (X := fun i ω ↦ U (τ i) ω) (Y := fun i ω ↦ V (τ i) ω)
    (aemeasurable_pi_lambda _ fun i ↦ hU.aemeasurable (τ i))
    (aemeasurable_pi_lambda _ fun i ↦ hV.aemeasurable (τ i))).2
  intro s
  exact preBrownian_eval_identDistrib hU hV (fun i : s ↦ τ i)

section ContinuousModification

local instance : MeasurableSpace C(ℝ≥0, ℝ) := borel _
local instance : BorelSpace C(ℝ≥0, ℝ) := ⟨rfl⟩

private def dyadicTime (d : ℕ × ℕ) : ℝ≥0 := plainGrid d.1 d.2

private theorem dyadicTime_dense : DenseRange dyadicTime := by
  intro t
  refine mem_closure_of_tendsto (dyadicLeft_tendsto t) (.of_forall fun n ↦ ?_)
  exact ⟨(n, ⌊(2 : ℝ) ^ n * (t : ℝ)⌋₊), rfl⟩

private def readPath (f : C(ℝ≥0, ℝ)) (d : ℕ × ℕ) : ℝ := f (dyadicTime d)

private theorem readPath_embedding : MeasurableEmbedding readPath := by
  have hc : Continuous readPath := continuous_pi (fun d ↦ continuous_eval_const (dyadicTime d))
  apply hc.measurableEmbedding
  intro f g h
  apply DFunLike.ext'
  apply f.continuous.ext_on dyadicTime_dense g.continuous
  rintro _ ⟨d, rfl⟩
  exact congrFun h d

private theorem exists_continuous_modification [IsProbabilityMeasure P]
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsPreBrownianReal Y P) (hW : IsBrownianReal W P) :
    ∃ X : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous (X · ω)) ∧ (∀ t, Y t =ᵐ[P] X t) := by
  let e := readPath_embedding
  let X (t : ℝ≥0) (ω : Ω) : ℝ := e.invFun (fun d ↦ Y (dyadicTime d) ω) t
  refine ⟨X, fun ω ↦ (e.invFun _).continuous, fun t ↦ ?_⟩
  let τ : Option (ℕ × ℕ) → ℝ≥0 := fun d ↦ d.elim t dyadicTime
  have h := preBrownian_eval_countable hW.toIsPreBrownianReal hY τ
  let s : Set (Option (ℕ × ℕ) → ℝ) := {z | z none = e.invFun (fun d ↦ z (some d)) t}
  have hs : MeasurableSet s := measurableSet_eq_fun (measurable_pi_apply none)
    ((continuous_eval_const t).measurable.comp
      (e.measurable_invFun.comp (measurable_pi_lambda _ fun d ↦ measurable_pi_apply (some d))))
  refine h.ae_mem_snd hs ?_
  filter_upwards [hW.cont] with ω hc
  let f : C(ℝ≥0, ℝ) := ⟨fun u ↦ W u ω, hc⟩
  change f t = e.invFun (readPath f) t
  rw [e.leftInverse_invFun f]

end ContinuousModification

private theorem unitSum_sub_signItoSum_ae (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    (fun ω ↦ unitSum W n t ω - signItoSum W n t ω) =ᵐ[P]
      (fun ω ↦ W (gridPoint n 1 t) ω - W 0 ω) := by
  by_cases ht : t = 0
  · subst t
    exact .of_forall fun ω ↦ by simp [unitSum, signItoSum, gridPoint]
  have ht' : 0 < t := pos_of_ne_zero ht
  have hg (j : ℕ) (hj : 0 < j) : gridPoint n j t ≠ 0 := by
    apply ne_of_gt
    exact lt_min ht' (by positivity)
  have hn : ∀ᵐ ω ∂P, ∀ j : ℕ, 0 < j → W (gridPoint n j t) ω ≠ 0 := by
    rw [ae_all_iff]
    intro j
    by_cases hj : 0 < j
    · simpa only [hj, true_implies] using ae_eval_ne_zero hW (hg j hj)
    · exact .of_forall fun _ h ↦ (hj h).elim
  filter_upwards [hn, hW.eval_zero_ae_eq_zero] with ω hw h0
  have hk : 0 ∈ Finset.range ⌈(2 : ℝ≥0) ^ n * t⌉₊ :=
    Finset.mem_range.2 (Nat.ceil_pos.2 (by positivity))
  unfold unitSum signItoSum
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem 0 hk]
  · have hgrid : gridPoint n 0 t = 0 := by simp [gridPoint]
    simp [unitTerm, hgrid, h0, unitSign, Real.sign_zero]
  · intro j _ hj
    have hσ := unitSign_eq_sign (hw j (Nat.pos_of_ne_zero hj))
    simp [unitTerm, hσ]

private theorem eLpNorm_unitSum_sub_signItoSum (hW : IsPreBrownianReal W P) (t : ℝ≥0) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ unitSum W n t ω - signItoSum W n t ω) 2 P)
      atTop (𝓝 0) := by
  have hv (n : ℕ) : (∫ ω, (W (gridPoint n 1 t) ω - W 0 ω) ^ 2 ∂P) =
      (gridPoint n 1 t : ℝ) := by
    simp_rw [← future_sub W (zero_le : 0 ≤ gridPoint n 1 t), tsub_zero, pow_two]
    rw [future_cov hW, min_self]
  have he (n : ℕ) : eLpNorm (fun ω ↦ unitSum W n t ω - signItoSum W n t ω) 2 P =
      ENNReal.ofReal (Real.sqrt (gridPoint n 1 t : ℝ)) := by
    rw [eLpNorm_congr_ae (unitSum_sub_signItoSum_ae hW n t), eLpNorm_two_eq _
      (memLp_inc hW 0 (gridPoint n 1 t)), hv]
  simp_rw [he]
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ht : Tendsto (fun n ↦ (gridPoint n 1 t : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun n ↦ (gridPoint n 1 t).coe_nonneg) (fun n ↦ ?_)
    rw [coe_gridPoint, Nat.cast_one, div_pow, one_pow]
    exact min_le_right _ _
  simpa using ENNReal.tendsto_ofReal (Real.continuous_sqrt.continuousAt.tendsto.comp ht)

private theorem ae_unitSum (hW : IsPreBrownianReal W P) (n : ℕ) (t : ℝ≥0) :
    AEMeasurable (unitSum W n t) P :=
  Finset.aemeasurable_fun_sum _ fun j _ ↦
    (measurable_unitSign.comp_aemeasurable (hW.aemeasurable (gridPoint n j t))).mul
      ((hW.aemeasurable (gridPoint n (j + 1) t)).sub (hW.aemeasurable (gridPoint n j t)))

private theorem tendstoInMeasure_unitSum (hW : IsPreBrownianReal W P)
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsSignItoIntegral P W Y) (hYm : ∀ t, MemLp (Y t) 2 P) (t : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ unitSum W n t) atTop (Y t) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (fun n ↦ (ae_unitSum hW n t).aestronglyMeasurable) (hYm t).aestronglyMeasurable
  have h := (eLpNorm_unitSum_sub_signItoSum hW t).add (hY t)
  simp only [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  have he : unitSum W n t - Y t =
      (unitSum W n t - signItoSum W n t) + (signItoSum W n t - Y t) := by abel
  rw [he]
  exact eLpNorm_add_le
    ((ae_unitSum hW n t).sub (memLp_signItoSum hW n t).aemeasurable).aestronglyMeasurable
    ((memLp_signItoSum hW n t).sub (hYm t)).aestronglyMeasurable (by norm_num)

private theorem tendstoInMeasure_pi_fintype {I : Type*} [Fintype I]
    {F : ℕ → Ω → I → ℝ} {G : Ω → I → ℝ}
    (h : ∀ i, TendstoInMeasure P (fun n ω ↦ F n ω i) atTop (fun ω ↦ G ω i)) :
    TendstoInMeasure P F atTop G := by
  classical
  simp_rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  have hs : Tendsto (fun n ↦ ∑ i : I, P {ω | ε ≤ ‖F n ω i - G ω i‖}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ h i ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ ↦ zero_le) (fun n ↦ ?_)
  calc
    P {ω | ε ≤ ‖F n ω - G ω‖} ≤ P (⋃ i, {ω | ε ≤ ‖F n ω i - G ω i‖}) := by
      apply measure_mono
      intro ω hw
      by_contra hn
      have hh (i : I) : ‖(F n ω - G ω) i‖ < ε :=
        lt_of_not_ge (fun hi ↦ hn (mem_iUnion.2 ⟨i, hi⟩))
      exact (not_lt_of_ge hw) ((pi_norm_lt_iff hε).2 hh)
    _ ≤ ∑ i : I, P {ω | ε ≤ ‖F n ω i - G ω i‖} :=
      measure_iUnion_fintype_le P _

private theorem limit_isPreBrownian [IsProbabilityMeasure P] (hW : IsBrownianReal W P)
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsSignItoIntegral P W Y) (hYm : ∀ t, MemLp (Y t) 2 P) :
    IsPreBrownianReal Y P := by
  refine ⟨fun I ↦ ?_⟩
  let F : ℕ → Ω → I → ℝ := fun n ω i ↦ unitSum W n i ω
  let G : Ω → I → ℝ := fun ω i ↦ Y i ω
  let V : Ω → I → ℝ := fun ω i ↦ W i ω
  have hid (n : ℕ) : IdentDistrib (F n) V P P :=
    identDistrib_unitSum hW.toIsPreBrownianReal (fun i : I ↦ (i : ℝ≥0)) n
  have hG : AEMeasurable G P := aemeasurable_pi_lambda _ fun i ↦ (hYm i).aemeasurable
  have hprob : TendstoInMeasure P F atTop G := tendstoInMeasure_pi_fintype fun i ↦
    tendstoInMeasure_unitSum hW.toIsPreBrownianReal hY hYm i
  have hd := hprob.tendstoInDistribution_of_aemeasurable (fun n ↦ (hid n).aemeasurable_fst) hG
  have hv : TendstoInDistribution F atTop V (fun _ ↦ P) P :=
    tendstoInDistribution_of_identDistrib 0 (fun n ↦ (hid 0).trans (hid n).symm) (hid 0)
  exact (show IdentDistrib V G P P from
    ⟨(hid 0).aemeasurable_snd, hG, tendstoInDistribution_unique F hv hd⟩).hasLaw
      (hW.toIsPreBrownianReal.hasLaw I)

theorem OMA.solution : type_of% @OMA.S_mo_304566.main := by
  intro Ω mΩ P pP W hW
  obtain ⟨Y, hY, hYm⟩ := exists_signItoIntegral hW
  have hpre := limit_isPreBrownian hW hY hYm
  obtain ⟨X, hX, hXY⟩ := exists_continuous_modification hpre hW
  refine ⟨X, fun t ↦ ?_, ⟨hpre.congr hXY, .of_forall hX⟩⟩
  refine (hY t).congr (fun n ↦ ?_)
  apply eLpNorm_congr_ae
  exact EventuallyEq.rfl.sub (hXY t)
