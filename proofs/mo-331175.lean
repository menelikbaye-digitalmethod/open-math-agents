import OMAStatements.S_mo_331175

open MeasureTheory ProbabilityTheory Set Filter
open OMA.S_mo_331175
open scoped ENNReal

namespace OMA.S_mo_331175

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {a : ℝ}

private noncomputable def expTail (a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a * x)))

private lemma expTail_add (a x y : ℝ) :
    expTail a (x + y) = expTail a x * expTail a y := by
  unfold expTail
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

private lemma exp_Iic (ha : 0 < a) (x : ℝ) :
    expMeasure a (Iic x) =
      ENNReal.ofReal (if 0 ≤ x then 1 - Real.exp (-(a * x)) else 0) := by
  let := isProbabilityMeasure_expMeasure ha
  rw [← ofReal_cdf, cdf_expMeasure_eq ha]

private lemma exp_positive (ha : 0 < a) : ∀ᵐ x ∂expMeasure a, 0 < x := by
  rw [ae_iff]
  have heq : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  rw [heq, exp_Iic ha]
  simp

private lemma exp_Ici (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    expMeasure a (Ici x) = expTail a x := by
  let := isProbabilityMeasure_expMeasure ha
  have hzero : expMeasure a {x} = 0 := by
    exact (withDensity_absolutelyContinuous _ _) Real.volume_singleton
  have heq : expMeasure a (Iio x) = expMeasure a (Iic x) := by
    rw [← Iio_union_right, measure_union (by simp) (measurableSet_singleton x), hzero, add_zero]
  rw [← compl_Iio, measure_compl measurableSet_Iio (measure_lt_top _ _).ne,
    measure_univ, heq, exp_Iic ha, if_pos hx, ENNReal.ofReal_sub _ (Real.exp_nonneg _),
    ENNReal.ofReal_one]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top
    (ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ha.le hx))))

omit [IsProbabilityMeasure μ] in
private lemma ae_positive (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hlaw : ∀ n, μ.map (X n) = expMeasure a) :
    ∀ᵐ ω ∂μ, ∀ n, 0 < X n ω := by
  rw [ae_all_iff]
  intro n
  refine (ae_map_iff (hm n).aemeasurable measurableSet_Ioi).mp ?_
  rw [hlaw n]
  exact exp_positive ha

omit [MeasurableSpace Ω] in
private lemma arrival_succ (n : ℕ) (ω : Ω) :
    arrivalTime X (n + 1) ω = arrivalTime X n ω + X n ω :=
  Finset.sum_range_succ _ _

private lemma arrival_strictMono {ω : Ω} (hω : ∀ n, 0 < X n ω) :
    StrictMono (fun n => arrivalTime X n ω) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [arrival_succ]
  exact lt_add_of_pos_right _ (hω n)

omit [MeasurableSpace Ω] in
private lemma crossing_exists
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) (s : ℝ) (ω : Ω) :
    ∃ n, s ≤ arrivalTime X (n + 1) ω := by
  obtain ⟨n, hn⟩ := hu ω (max s 0)
  cases n with
  | zero => simp [arrivalTime] at hn
  | succ n => exact ⟨n, (le_max_left s 0).trans hn.le⟩

omit [MeasurableSpace Ω] in
private lemma index_eq_find {s : ℝ} {ω : Ω}
    (h : ∃ n, s ≤ arrivalTime X (n + 1) ω) :
    arrivalIndex X s ω = Nat.find h := by
  unfold arrivalIndex
  exact dif_pos h

private lemma index_crosses {s : ℝ} {ω : Ω}
    (h : ∃ n, s ≤ arrivalTime X (n + 1) ω) :
    s ≤ arrivalTime X (arrivalIndex X s ω + 1) ω := by
  rw [index_eq_find h]
  exact Nat.find_spec h

private lemma index_le {s : ℝ} {ω : Ω} {n : ℕ}
    (hn : s ≤ arrivalTime X (n + 1) ω) :
    arrivalIndex X s ω ≤ n := by
  rw [index_eq_find ⟨n, hn⟩]
  exact Nat.find_min' _ hn

private lemma before_index {s : ℝ} {ω : Ω} {n : ℕ}
    (hn : n + 1 ≤ arrivalIndex X s ω) :
    arrivalTime X (n + 1) ω < s := by
  by_contra! hle
  have := index_le hle
  omega

private lemma arrival_measurable (hm : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (arrivalTime X n) :=
  Finset.measurable_sum _ (fun k _ => hm k)

private lemma index_measurable (hm : ∀ n, Measurable (X n)) (s : ℝ)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) :
    Measurable (arrivalIndex X s) := by
  classical
  have heq : arrivalIndex X s = fun ω => Nat.find (crossing_exists hu s ω) :=
    funext fun ω => index_eq_find (crossing_exists hu s ω)
  rw [heq]
  exact measurable_find _ fun n => measurableSet_le measurable_const (arrival_measurable hm _)

private lemma selected_arrival_measurable (hm : ∀ n, Measurable (X n)) {i : Ω → ℕ}
    (hi : Measurable i) : Measurable (fun ω => arrivalTime X (i ω) ω) := by
  have h : Measurable (fun p : ℕ × Ω => arrivalTime X p.1 p.2) :=
    measurable_from_prod_countable_right (arrival_measurable hm)
  exact h.comp (hi.prodMk measurable_id)

private lemma age_measurable (hm : ∀ n, Measurable (X n)) (s : ℝ)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) : Measurable (age X s) :=
  measurable_const.sub (selected_arrival_measurable hm (index_measurable hm s hu))

private lemma residual_measurable (hm : ∀ n, Measurable (X n)) (s : ℝ)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) :
    Measurable (residual X s) := by
  have hi : Measurable (fun ω => arrivalIndex X s ω + 1) :=
    (measurable_of_countable (fun n : ℕ => n + 1)).comp (index_measurable hm s hu)
  exact (selected_arrival_measurable hm hi).sub measurable_const

private lemma selected_arrival_le {s : ℝ} (hs : 0 ≤ s) {ω : Ω} :
    arrivalTime X (arrivalIndex X s ω) ω ≤ s := by
  cases hi : arrivalIndex X s ω with
  | zero => simpa [arrivalTime] using hs
  | succ n => exact (before_index (by rw [hi])).le

private lemma index_eq_iff {s : ℝ} {ω : Ω}
    (h : ∃ n, s ≤ arrivalTime X (n + 1) ω) (hω : ∀ n, 0 < X n ω) (n : ℕ) :
    arrivalIndex X s ω = n ↔
      (n = 0 ∨ arrivalTime X n ω < s) ∧ s ≤ arrivalTime X (n + 1) ω := by
  constructor
  · rintro rfl
    refine ⟨?_, index_crosses h⟩
    cases hi : arrivalIndex X s ω with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr (before_index (by rw [hi]))
  · rintro ⟨hbefore, hafter⟩
    apply le_antisymm (index_le hafter)
    rcases hbefore with rfl | hbefore
    · exact Nat.zero_le _
    · by_contra! hlt
      have hle := (arrival_strictMono hω).monotone (Nat.succ_le_of_lt hlt)
      exact (not_lt_of_ge ((index_crosses h).trans hle)) hbefore

private lemma exp_product_tail (ha : 0 < a) (ν : Measure ℝ) (s : ℝ) (D : Set ℝ)
    (hD : MeasurableSet D) (hle : D ⊆ Iic s) {y : ℝ} (hy : 0 ≤ y) :
    (ν.prod (expMeasure a)) {p | p.1 ∈ D ∧ s + y ≤ p.1 + p.2} =
      (ν.prod (expMeasure a)) {p | p.1 ∈ D ∧ s + 0 ≤ p.1 + p.2} * expTail a y := by
  let := isProbabilityMeasure_expMeasure ha
  have integral (z : ℝ) :
      (ν.prod (expMeasure a)) {p | p.1 ∈ D ∧ s + z ≤ p.1 + p.2} =
        ∫⁻ x in D, expMeasure a (Ici (s + z - x)) ∂ν := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ D ∧ s + z ≤ p.1 + p.2} :=
      (hD.preimage measurable_fst).inter
        (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
    rw [Measure.prod_apply hset, ← lintegral_indicator hD]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      congr 1
      ext u
      change (x ∈ D ∧ s + z ≤ x + u) ↔ s + z - x ≤ u
      rw [and_iff_right hx]
      constructor <;> intro h <;> linarith
    · rw [indicator_of_notMem hx]
      have hempty : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ D ∧ s + z ≤ p.1 + p.2} = ∅ := by
        ext u
        simp [hx]
      rw [hempty, measure_empty]
  rw [integral, integral, ← lintegral_mul_const' (expTail a y) _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := ν) hD] with x hx
  have hxs : x ≤ s := hle hx
  rw [exp_Ici ha (by linarith : 0 ≤ s + y - x),
    exp_Ici ha (by linarith : 0 ≤ s + 0 - x),
    show s + y - x = (s + 0 - x) + y by ring, expTail_add]

private lemma residual_tail (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = expMeasure a)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω)
    {s y : ℝ} (hs : 0 ≤ s) (hy : 0 ≤ y) :
    μ (residual X s ⁻¹' Ici y) = expTail a y := by
  let E (z : ℝ) (n : ℕ) := {ω | arrivalIndex X s ω = n ∧ z ≤ residual X s ω}
  have hsum (z : ℝ) : μ (residual X s ⁻¹' Ici z) = ∑' n, μ (E z n) := by
    have heq : residual X s ⁻¹' Ici z = ⋃ n, E z n := by
      ext ω
      simp [E]
    rw [heq, measure_iUnion]
    · intro i j hij
      exact Set.disjoint_left.mpr fun ω hi hj => hij (hi.1.symm.trans hj.1)
    · intro n
      exact (measurableSet_eq_fun (index_measurable hm s hu) measurable_const).inter
        (measurableSet_le measurable_const (residual_measurable hm s hu))
  have hpiece (n : ℕ) : μ (E y n) = μ (E 0 n) * expTail a y := by
    let D := if n = 0 then Iic s else Iio s
    have hD : MeasurableSet D := by
      unfold D
      split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Iio
    have hle : D ⊆ Iic s := by
      unfold D
      split_ifs
      · exact Subset.rfl
      · exact Iio_subset_Iic_self
    have hD_iff (ω : Ω) : arrivalTime X n ω ∈ D ↔ n = 0 ∨ arrivalTime X n ω < s := by
      by_cases hn : n = 0
      · simp [D, hn, arrivalTime, hs]
      · simp [D, hn]
    have hmeasure (z : ℝ) (hz : 0 ≤ z) :
        μ (E z n) = ((μ.map (arrivalTime X n)).prod (expMeasure a))
          {p | p.1 ∈ D ∧ s + z ≤ p.1 + p.2} := by
      let V : Set (ℝ × ℝ) := {p | p.1 ∈ D ∧ s + z ≤ p.1 + p.2}
      have hV : MeasurableSet V :=
        (hD.preimage measurable_fst).inter
          (measurableSet_le measurable_const (measurable_fst.add measurable_snd))
      have hpair : IndepFun (arrivalTime X n) (X n) μ := by
        have h := hind.indepFun_finsetSum_of_notMem hm (Finset.notMem_range_self (n := n))
        have heq : (∑ k ∈ Finset.range n, X k) = arrivalTime X n :=
          funext fun ω => Finset.sum_apply ω _ _
        rwa [heq] at h
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map
        (arrival_measurable hm n).aemeasurable (hm n).aemeasurable).mp hpair
      rw [hlaw n] at hprod
      change μ (E z n) = ((μ.map (arrivalTime X n)).prod (expMeasure a)) V
      rw [← hprod, Measure.map_apply ((arrival_measurable hm n).prodMk (hm n)) hV]
      apply measure_congr
      rw [eventuallyEq_set]
      filter_upwards [ae_positive ha hm hlaw] with ω hω
      change (arrivalIndex X s ω = n ∧ z ≤ residual X s ω) ↔
        (arrivalTime X n ω ∈ D ∧ s + z ≤ arrivalTime X n ω + X n ω)
      rw [hD_iff, ← arrival_succ]
      constructor
      · rintro ⟨hi, hr⟩
        refine ⟨((index_eq_iff (crossing_exists hu s ω) hω n).mp hi).1, ?_⟩
        simp only [residual, hi] at hr
        linarith
      · rintro ⟨hb, hr⟩
        have hi := (index_eq_iff (crossing_exists hu s ω) hω n).mpr
          ⟨hb, by linarith⟩
        refine ⟨hi, ?_⟩
        simp only [residual, hi]
        linarith
    rw [hmeasure y hy, hmeasure 0 le_rfl]
    exact exp_product_tail ha _ s D hD hle hy
  rw [hsum y]
  simp_rw [hpiece]
  rw [ENNReal.tsum_mul_right, ← hsum 0]
  have hnonneg : residual X s ⁻¹' Ici 0 = univ := by
    ext ω
    simpa [residual] using index_crosses (crossing_exists hu s ω)
  rw [hnonneg, measure_univ, one_mul]

private lemma residual_law (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = expMeasure a)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω)
    {s : ℝ} (hs : 0 ≤ s) : μ.map (residual X s) = expMeasure a := by
  let := isProbabilityMeasure_expMeasure ha
  apply Measure.ext_of_Ici
  intro y
  rw [Measure.map_apply (residual_measurable hm s hu) measurableSet_Ici]
  by_cases hy : 0 ≤ y
  · rw [residual_tail ha hm hind hlaw hu hs hy, exp_Ici ha hy]
  · have hleft : residual X s ⁻¹' Ici y = univ := by
      ext ω
      have h := index_crosses (crossing_exists hu s ω)
      simp only [mem_preimage, mem_Ici, mem_univ, iff_true, residual]
      linarith
    have hright : ∀ᵐ x ∂expMeasure a, x ∈ Ici y := by
      filter_upwards [exp_positive ha] with x hx
      exact (lt_of_not_ge hy).le.trans hx.le
    rw [hleft, measure_univ, (ae_mem_iff_measure_eq measurableSet_Ici.nullMeasurableSet).mp hright,
      measure_univ]


private lemma age_tail_nonpos {t x : ℝ} (ht : 0 ≤ t) (hx : x ≤ 0) :
    age X t ⁻¹' Ici x = univ := by
  ext ω
  have h := selected_arrival_le (X := X) (ω := ω) ht
  simp only [mem_preimage, mem_Ici, mem_univ, iff_true, age]
  linarith

private lemma age_tail_above (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hlaw : ∀ n, μ.map (X n) = expMeasure a) {t x : ℝ} (hx : t < x) :
    (age X t ⁻¹' Ici x) =ᵐ[μ] (∅ : Set Ω) := by
  rw [eventuallyEq_set]
  filter_upwards [ae_positive ha hm hlaw] with ω hω
  have hmono := (arrival_strictMono hω).monotone (Nat.zero_le (arrivalIndex X t ω))
  have h : 0 ≤ arrivalTime X (arrivalIndex X t ω) ω := by
    simpa [arrivalTime] using hmono
  simp only [mem_preimage, mem_Ici, notMem_empty, iff_false, age]
  linarith

private lemma residual_tail_nonpos {t y : ℝ} (hy : y ≤ 0)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω) :
    residual X t ⁻¹' Ici y = univ := by
  ext ω
  have h := index_crosses (crossing_exists hu t ω)
  simp only [mem_preimage, mem_Ici, mem_univ, iff_true, residual]
  linarith

-- On a path with no arrival at the earlier time, the two tail events
-- say that the first arrival after that time is at or after `t + y`.
private lemma joint_tail (ha : 0 < a) (hm : ∀ n, Measurable (X n))
    (hind : iIndepFun X μ) (hlaw : ∀ n, μ.map (X n) = expMeasure a)
    (hu : ∀ ω : Ω, ∀ r : ℝ, ∃ n, r < arrivalTime X n ω)
    {t x y : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t) (hy : 0 ≤ y) :
    μ (age X t ⁻¹' Ici x ∩ residual X t ⁻¹' Ici y) = expTail a (x + y) := by
  let s := t - x
  have hs : 0 ≤ s := sub_nonneg.mpr hxt
  have hpos : ∀ᵐ ω ∂μ, 0 < residual X s ω := by
    refine (ae_map_iff (residual_measurable hm s hu).aemeasurable measurableSet_Ioi).mp ?_
    rw [residual_law ha hm hind hlaw hu hs]
    exact exp_positive ha
  rw [← residual_tail ha hm hind hlaw hu hs (add_nonneg hx hy)]
  apply measure_congr
  rw [eventuallyEq_set]
  filter_upwards [ae_positive ha hm hlaw, hpos] with ω hω hres
  let i := arrivalIndex X s ω
  let j := arrivalIndex X t ω
  have hmono := (arrival_strictMono hω).monotone
  have hj : t ≤ arrivalTime X (j + 1) ω := index_crosses (crossing_exists hu t ω)
  have hij : i ≤ j := index_le ((show s ≤ t by dsimp [s]; linarith).trans hj)
  change 0 < arrivalTime X (i + 1) ω - s at hres
  change (x ≤ t - arrivalTime X j ω ∧ y ≤ arrivalTime X (j + 1) ω - t) ↔
    x + y ≤ arrivalTime X (i + 1) ω - s
  constructor
  · rintro ⟨hage, hnext⟩
    have hji : j ≤ i := by
      by_contra! hlt
      have hle := hmono (Nat.succ_le_of_lt hlt)
      dsimp [s] at hres
      linarith
    rw [le_antisymm hij hji]
    dsimp [s]
    linarith
  · intro hnext
    have hji : j ≤ i := by
      apply index_le
      dsimp [s] at hnext
      linarith
    have hsame := le_antisymm hji hij
    have hprev : arrivalTime X i ω ≤ s :=
      selected_arrival_le hs
    rw [hsame]
    dsimp [s] at hprev hnext
    exact ⟨by linarith, by linarith⟩

private lemma extend_tail_factor {f : Ω → ℝ} (hf : Measurable f) (D : Set Ω)
    (htail : ∀ x, μ (f ⁻¹' Ici x ∩ D) = μ (f ⁻¹' Ici x) * μ D)
    {S : Set ℝ} (hS : MeasurableSet S) :
    μ (f ⁻¹' S ∩ D) = μ (f ⁻¹' S) * μ D := by
  have heq : (μ.restrict D).map f = μ D • μ.map f := by
    apply Measure.ext_of_Ici
    intro x
    rw [Measure.map_apply hf measurableSet_Ici,
      Measure.restrict_apply (hf measurableSet_Ici), Measure.smul_apply,
      Measure.map_apply hf measurableSet_Ici]
    exact (htail x).trans (mul_comm _ _)
  have h := congrArg (fun ν : Measure ℝ => ν S) heq
  change (μ.restrict D).map f S = (μ D • μ.map f) S at h
  rw [Measure.map_apply hf hS, Measure.restrict_apply (hf hS), Measure.smul_apply,
    Measure.map_apply hf hS] at h
  exact h.trans (mul_comm _ _)

end OMA.S_mo_331175

theorem OMA.solution : type_of% @OMA.S_mo_331175.main := by
  intro Ω _ μ _ a X t ha ht hm hind hlaw hu
  let := isProbabilityMeasure_expMeasure ha
  have hAm := age_measurable hm t hu
  have hBm := residual_measurable hm t hu
  have hA (x : ℝ) (hx : 0 ≤ x) (hxt : x ≤ t) :
      μ (age X t ⁻¹' Ici x) = expTail a x := by
    have h := joint_tail ha hm hind hlaw hu hx hxt (y := 0) le_rfl
    rwa [residual_tail_nonpos le_rfl hu, inter_univ, add_zero] at h
  have hrect (x y : ℝ) :
      μ (age X t ⁻¹' Ici x ∩ residual X t ⁻¹' Ici y) =
        μ (age X t ⁻¹' Ici x) * μ (residual X t ⁻¹' Ici y) := by
    by_cases hy : y ≤ 0
    · rw [residual_tail_nonpos hy hu, inter_univ, measure_univ, mul_one]
    by_cases hx : x ≤ 0
    · rw [age_tail_nonpos ht hx, univ_inter, measure_univ, one_mul]
    by_cases hxt : x ≤ t
    · rw [joint_tail ha hm hind hlaw hu (le_of_not_ge hx) hxt (le_of_not_ge hy),
        hA x (le_of_not_ge hx) hxt,
        residual_tail ha hm hind hlaw hu ht (le_of_not_ge hy), expTail_add]
    · have hnull := age_tail_above ha hm hlaw (lt_of_not_ge hxt)
      rw [measure_congr hnull, measure_empty, zero_mul]
      apply measure_mono_null inter_subset_left
      rw [measure_congr hnull, measure_empty]
  refine ⟨?_, residual_law ha hm hind hlaw hu ht, ?_⟩
  · rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro S T hS hT
    have htail (y : ℝ) :=
      extend_tail_factor hAm (residual X t ⁻¹' Ici y) (fun x => hrect x y) hS
    rw [inter_comm, mul_comm]
    apply extend_tail_factor hBm _ _ hT
    intro y
    rw [inter_comm, mul_comm]
    exact htail y
  · have hmin : Measurable (fun ω => min (X 0 ω) t) := (hm 0).min measurable_const
    apply Measure.ext_of_Ici
    intro x
    rw [Measure.map_apply hAm measurableSet_Ici, Measure.map_apply hmin measurableSet_Ici]
    by_cases hxt : x ≤ t
    · have heq : (fun ω => min (X 0 ω) t) ⁻¹' Ici x = X 0 ⁻¹' Ici x := by
        ext ω
        simp [hxt]
      rw [heq, ← Measure.map_apply (hm 0) measurableSet_Ici, hlaw 0]
      by_cases hx : 0 ≤ x
      · rw [hA x hx hxt, exp_Ici ha hx]
      · have hright : ∀ᵐ z ∂expMeasure a, z ∈ Ici x := by
          filter_upwards [exp_positive ha] with z hz
          exact (lt_of_not_ge hx).le.trans hz.le
        rw [age_tail_nonpos ht (le_of_not_ge hx), measure_univ,
          (ae_mem_iff_measure_eq measurableSet_Ici.nullMeasurableSet).mp hright, measure_univ]
    · have heq : (fun ω => min (X 0 ω) t) ⁻¹' Ici x = ∅ := by
        ext ω
        simp [hxt]
      rw [heq, measure_congr (age_tail_above ha hm hlaw (lt_of_not_ge hxt))]
