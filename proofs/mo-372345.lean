import OMAStatements.S_mo_372345

open OMA.S_mo_372345 MeasureTheory Filter Topology

namespace RectifiableFubiniCounterexample

noncomputable def toBase5 (f : ℕ → Bool) : ℝ :=
  ∑' n : ℕ, (if f n then (1 : ℝ) else 0) * (1 / 5 : ℝ) ^ (n + 1)

lemma summable_pow_fifth : Summable (fun n : ℕ ↦ (1 / 5 : ℝ) ^ (n + 1)) := by
  simpa [pow_succ] using
    (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 5 : ℝ) < 1)).mul_right
      (1 / 5 : ℝ)

lemma tsum_pow_fifth : (∑' n : ℕ, (1 / 5 : ℝ) ^ (n + 1)) = 1 / 4 := by
  have h := tsum_geometric_of_lt_one (by positivity) (by norm_num : (1 / 5 : ℝ) < 1)
  calc
    (∑' n : ℕ, (1 / 5 : ℝ) ^ (n + 1)) = ∑' n : ℕ, (1 / 5 : ℝ) * (1 / 5 : ℝ) ^ n := by
      congr 1; ext n; rw [pow_succ']
    _ = (1 / 5 : ℝ) * ∑' n : ℕ, (1 / 5 : ℝ) ^ n := tsum_mul_left
    _ = (1 / 5 : ℝ) * (1 - 1 / 5)⁻¹ := by rw [h]
    _ = 1 / 4 := by norm_num

lemma summable_toBase5 (f : ℕ → Bool) :
    Summable (fun n : ℕ ↦ (if f n then (1 : ℝ) else 0) * (1 / 5 : ℝ) ^ (n + 1)) := by
  refine summable_pow_fifth.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
  · split_ifs <;> positivity
  · split_ifs
    · simp
    · simp

lemma toBase5_nonneg (f : ℕ → Bool) : 0 ≤ toBase5 f :=
  tsum_nonneg fun n ↦ by split_ifs <;> positivity

lemma toBase5_le_one (f : ℕ → Bool) : toBase5 f ≤ 1 := by
  have hle : toBase5 f ≤ ∑' n : ℕ, (1 / 5 : ℝ) ^ (n + 1) :=
    (summable_toBase5 f).tsum_le_tsum (fun n ↦ by split_ifs <;> simp) summable_pow_fifth
  linarith [tsum_pow_fifth]

lemma continuous_toBase5 : Continuous toBase5 := by
  refine continuous_tsum (fun n ↦ ?_) summable_pow_fifth (fun n f ↦ ?_)
  · exact ((continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (continuous_apply n)).mul continuous_const
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 5 : ℝ) ^ (n + 1))]
    split_ifs <;> simp

lemma toBase5_add_two_mul_inj {a b a' b' : ℕ → Bool}
    (h : toBase5 a + 2 * toBase5 b = toBase5 a' + 2 * toBase5 b') : a = a' ∧ b = b' := by
  by_contra hne
  have hex : ∃ n, a n ≠ a' n ∨ b n ≠ b' n := by
    by_contra hall
    push Not at hall
    exact hne ⟨funext fun n ↦ (hall n).1, funext fun n ↦ (hall n).2⟩
  classical
  let m : ℕ := Nat.find hex
  have hm : a m ≠ a' m ∨ b m ≠ b' m := Nat.find_spec hex
  have hlt : ∀ n < m, a n = a' n ∧ b n = b' n := fun n hn ↦ by
    have := Nat.find_min hex hn
    push Not at this
    exact this
  let d : ℕ → ℝ := fun n ↦
    ((if a n then (1 : ℝ) else 0) + 2 * (if b n then (1 : ℝ) else 0)) -
    ((if a' n then (1 : ℝ) else 0) + 2 * (if b' n then (1 : ℝ) else 0))
  have hd_sum : Summable (fun n ↦ d n * (1 / 5 : ℝ) ^ (n + 1)) := by
    have h1 := ((summable_toBase5 a).add ((summable_toBase5 b).mul_left 2)).sub
      ((summable_toBase5 a').add ((summable_toBase5 b').mul_left 2))
    refine h1.congr fun n ↦ ?_
    dsimp [d]; ring
  have hzero : (∑' n : ℕ, d n * (1 / 5 : ℝ) ^ (n + 1)) = 0 := by
    have h1 : (∑' n : ℕ, d n * (1 / 5 : ℝ) ^ (n + 1)) =
        (toBase5 a + 2 * toBase5 b) - (toBase5 a' + 2 * toBase5 b') := by
      have ha := summable_toBase5 a
      have hb := (summable_toBase5 b).mul_left 2
      have ha' := summable_toBase5 a'
      have hb' := (summable_toBase5 b').mul_left 2
      have hterm : (fun n ↦ d n * (1 / 5 : ℝ) ^ (n + 1)) = fun n ↦
          ((if a n then (1 : ℝ) else 0) * (1 / 5 : ℝ) ^ (n + 1) +
            2 * ((if b n then (1 : ℝ) else 0) * (1 / 5 : ℝ) ^ (n + 1))) -
          ((if a' n then (1 : ℝ) else 0) * (1 / 5 : ℝ) ^ (n + 1) +
            2 * ((if b' n then (1 : ℝ) else 0) * (1 / 5 : ℝ) ^ (n + 1))) := by
        ext n; dsimp [d]; ring
      rw [hterm, (ha.add hb).tsum_sub (ha'.add hb'), ha.tsum_add hb, ha'.tsum_add hb',
        tsum_mul_left, tsum_mul_left]
      rfl
    linarith
  have hsplit := hd_sum.sum_add_tsum_nat_add (m + 1)
  rw [hzero] at hsplit
  have hhead : ∑ i ∈ Finset.range (m + 1), d i * (1 / 5 : ℝ) ^ (i + 1) =
      d m * (1 / 5 : ℝ) ^ (m + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ ?_), zero_add]
    obtain ⟨ha, hb⟩ := hlt i (Finset.mem_range.mp hi)
    simp [d, ha, hb]
  rw [hhead] at hsplit
  have hdm : 1 ≤ |d m| := by
    dsimp [d]
    cases h1 : a m <;> cases h2 : b m <;> cases h3 : a' m <;> cases h4 : b' m <;>
      simp [h1, h2, h3, h4] at hm ⊢ <;> norm_num
  have htail : |∑' k : ℕ, d (k + (m + 1)) * (1 / 5 : ℝ) ^ (k + (m + 1) + 1)| ≤
      3 / 4 * (1 / 5 : ℝ) ^ (m + 1) := by
    have hts : Summable (fun k : ℕ ↦ 3 * (1 / 5 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (k + 1)) :=
      summable_pow_fifth.mul_left _
    have habs : |∑' k : ℕ, d (k + (m + 1)) * (1 / 5 : ℝ) ^ (k + (m + 1) + 1)| ≤
        ∑' k : ℕ, |d (k + (m + 1)) * (1 / 5 : ℝ) ^ (k + (m + 1) + 1)| :=
      norm_tsum_le_tsum_norm (hd_sum.comp_injective (add_left_injective (m + 1))).norm
    have hle : (∑' k : ℕ, |d (k + (m + 1)) * (1 / 5 : ℝ) ^ (k + (m + 1) + 1)|) ≤
        ∑' k : ℕ, 3 * (1 / 5 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (k + 1) := by
      refine (hd_sum.comp_injective (add_left_injective (m + 1))).norm.tsum_le_tsum (fun k ↦ ?_) hts
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 5 : ℝ) ^ (k + (m + 1) + 1))]
      have hd3 : |d (k + (m + 1))| ≤ 3 := by
        dsimp [d]
        cases a (k + (m + 1)) <;> cases b (k + (m + 1)) <;>
          cases a' (k + (m + 1)) <;> cases b' (k + (m + 1)) <;> norm_num
      have hpow : (1 / 5 : ℝ) ^ (k + (m + 1) + 1) = (1 / 5 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (k + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc]
      have h1 : |d (k + (m + 1))| * ((1 / 5 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (k + 1)) ≤
          3 * ((1 / 5 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right hd3 (by positivity)
      linarith
    have hval : (∑' k : ℕ, 3 * (1 / 5 : ℝ) ^ (m + 1) * (1 / 5 : ℝ) ^ (k + 1)) =
        3 / 4 * (1 / 5 : ℝ) ^ (m + 1) := by
      rw [tsum_mul_left, tsum_pow_fifth]; ring
    linarith
  have heq : |d m * (1 / 5 : ℝ) ^ (m + 1)| =
      |∑' k : ℕ, d (k + (m + 1)) * (1 / 5 : ℝ) ^ (k + (m + 1) + 1)| := by
    have : d m * (1 / 5 : ℝ) ^ (m + 1) =
        -(∑' k : ℕ, d (k + (m + 1)) * (1 / 5 : ℝ) ^ (k + (m + 1) + 1)) := by linarith
    rw [this, abs_neg]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 5 : ℝ) ^ (m + 1))] at heq
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 5) (m + 1)]

lemma toBase5_injective : Function.Injective toBase5 := fun a a' h ↦
  (toBase5_add_two_mul_inj (b := fun _ ↦ false) (b' := fun _ ↦ false) (by linarith)).1

def base5Cantor : Set ℝ := Set.range toBase5

lemma isCompact_base5Cantor : IsCompact base5Cantor := isCompact_range continuous_toBase5

lemma base5Cantor_subset_Icc : base5Cantor ⊆ Set.Icc 0 1 := by
  rintro _ ⟨f, rfl⟩
  exact ⟨toBase5_nonneg f, toBase5_le_one f⟩

noncomputable def boolProb : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

instance : IsProbabilityMeasure boolProb where
  measure_univ := by
    simp [boolProb, ENNReal.inv_two_add_inv_two]

noncomputable def cantorSeqMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ boolProb)

instance : IsProbabilityMeasure cantorSeqMeasure := by
  dsimp [cantorSeqMeasure]; infer_instance

noncomputable def cantorMeasure : Measure ℝ :=
  Measure.map toBase5 cantorSeqMeasure

instance : IsProbabilityMeasure cantorMeasure :=
  Measure.isProbabilityMeasure_map continuous_toBase5.measurable.aemeasurable

lemma cantorMeasure_singleton (x : ℝ) : cantorMeasure {x} = 0 := by
  rw [cantorMeasure, Measure.map_apply continuous_toBase5.measurable (measurableSet_singleton x)]
  by_cases hx : ∃ f, toBase5 f = x
  · rcases hx with ⟨f, rfl⟩
    have hpre : toBase5 ⁻¹' {toBase5 f} = {f} := by
      ext g; simp [toBase5_injective.eq_iff]
    rw [hpre]
    refine le_antisymm ?_ zero_le
    have hle : ∀ n : ℕ, cantorSeqMeasure {f} ≤ (1 / 2 : ENNReal) ^ n := fun n ↦ by
      have hsub : ({f} : Set (ℕ → Bool)) ⊆ (Finset.range n : Set ℕ).pi (fun i ↦ {f i}) := by
        intro g hg i _; simp [Set.mem_singleton_iff.mp hg]
      calc
        cantorSeqMeasure {f} ≤ cantorSeqMeasure ((Finset.range n : Set ℕ).pi (fun i ↦ {f i})) :=
          measure_mono hsub
        _ = ∏ i ∈ Finset.range n, boolProb {f i} :=
          Measure.infinitePi_pi _ (fun i _ ↦ measurableSet_singleton _)
        _ = ∏ _i ∈ Finset.range n, (1 / 2 : ENNReal) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          cases f i <;> simp [boolProb]
        _ = (1 / 2 : ENNReal) ^ n := by simp
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ENNReal) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact ge_of_tendsto' htend hle
  · have hpre : toBase5 ⁻¹' {x} = ∅ := by
      ext g; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hx ⟨g, h⟩
    rw [hpre, measure_empty]

lemma cantorMeasure_base5Cantor : cantorMeasure base5Cantor = 1 := by
  rw [cantorMeasure, Measure.map_apply continuous_toBase5.measurable isCompact_base5Cantor.measurableSet]
  have : toBase5 ⁻¹' base5Cantor = Set.univ := by ext f; simp [base5Cantor]
  rw [this, measure_univ]

lemma cantorMeasure_Iic_zero : cantorMeasure (Set.Iic 0) = 0 := by
  refine le_antisymm ?_ zero_le
  have hsub : Set.Iic (0 : ℝ) ∩ base5Cantor ⊆ {0} := by
    rintro x ⟨hx, f, rfl⟩
    exact le_antisymm hx (toBase5_nonneg f)
  calc
    cantorMeasure (Set.Iic 0) = cantorMeasure (Set.Iic 0 ∩ base5Cantor) := by
      have hcompl : cantorMeasure base5Cantorᶜ = 0 := by
        rw [measure_compl isCompact_base5Cantor.measurableSet (measure_ne_top _ _),
          cantorMeasure_base5Cantor, measure_univ, tsub_self]
      have hsplit := measure_inter_add_sdiff (Set.Iic (0 : ℝ))
        isCompact_base5Cantor.measurableSet (μ := cantorMeasure)
      have hdiff : cantorMeasure (Set.Iic 0 \ base5Cantor) = 0 :=
        measure_mono_null (Set.sdiff_subset_compl _ _) hcompl
      rw [hdiff, add_zero] at hsplit
      exact hsplit.symm
    _ ≤ cantorMeasure {0} := measure_mono hsub
    _ = 0 := cantorMeasure_singleton 0

lemma cantorMeasure_Iic_one : cantorMeasure (Set.Iic 1) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa [measure_univ] using measure_mono (μ := cantorMeasure) (Set.subset_univ (Set.Iic (1 : ℝ)))
  · calc
      (1 : ENNReal) = cantorMeasure base5Cantor := cantorMeasure_base5Cantor.symm
      _ ≤ cantorMeasure (Set.Iic 1) := measure_mono fun x hx ↦ (base5Cantor_subset_Icc hx).2

noncomputable def cantorCDF (u : ℝ) : ℝ := (cantorMeasure (Set.Iic u)).toReal

lemma monotone_cantorCDF : Monotone cantorCDF := fun _ _ hab ↦
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iic_subset_Iic.mpr hab))

lemma continuous_cantorCDF : Continuous cantorCDF := by
  rw [continuous_iff_continuousAt]
  intro u
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have hlim : Tendsto (fun n : ℕ ↦ cantorMeasure (Set.Iic (u - 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (cantorMeasure (Set.Iio u))) := by
      have hunion : (⋃ n : ℕ, Set.Iic (u - 1 / ((n : ℝ) + 1))) = Set.Iio u := by
        ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
        constructor
        · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        · intro hx
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
          exact ⟨n, by linarith⟩
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun a b hab ↦ Set.Iic_subset_Iic.mpr (by gcongr)
    have hio : cantorMeasure (Set.Iio u) = cantorMeasure (Set.Iic u) := by
      have hdisj : Disjoint (Set.Iio u) {u} :=
        Set.disjoint_singleton_right.mpr (show u ∉ Set.Iio u from lt_irrefl u)
      rw [← Set.Iio_union_right, measure_union hdisj (measurableSet_singleton u),
        cantorMeasure_singleton, add_zero]
    rw [hio] at hlim
    have hreal : Tendsto (fun n : ℕ ↦ cantorCDF (u - 1 / ((n : ℝ) + 1))) atTop (𝓝 (cantorCDF u)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hreal) ε hε
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx hdist ↦ ?_⟩
    have hle : u - 1 / ((N : ℝ) + 1) ≤ x := by
      rw [Real.dist_eq, abs_lt] at hdist; linarith
    have h1 : cantorCDF (u - 1 / ((N : ℝ) + 1)) ≤ cantorCDF x := monotone_cantorCDF hle
    have h2 : cantorCDF x ≤ cantorCDF u := monotone_cantorCDF (le_of_lt hx)
    have h3 : |cantorCDF (u - 1 / ((N : ℝ) + 1)) - cantorCDF u| < ε := by
      simpa [Real.dist_eq] using hN N le_rfl
    rw [abs_lt] at h3
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · have hlim : Tendsto (fun n : ℕ ↦ cantorMeasure (Set.Iic (u + 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (cantorMeasure (Set.Iic u))) := by
      have hinter : (⋂ n : ℕ, Set.Iic (u + 1 / ((n : ℝ) + 1))) = Set.Iic u := by
        ext x; simp only [Set.mem_iInter, Set.mem_Iic]
        constructor
        · intro h
          by_contra hgt
          push Not at hgt
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
          linarith [h n]
        · intro hx n; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [← hinter]
      exact tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iic.nullMeasurableSet)
        (fun a b hab ↦ Set.Iic_subset_Iic.mpr (by gcongr)) ⟨0, measure_ne_top _ _⟩
    have hreal : Tendsto (fun n : ℕ ↦ cantorCDF (u + 1 / ((n : ℝ) + 1))) atTop (𝓝 (cantorCDF u)) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hreal) ε hε
    refine ⟨1 / ((N : ℝ) + 1), by positivity, fun x hx hdist ↦ ?_⟩
    have hle : x ≤ u + 1 / ((N : ℝ) + 1) := by
      rw [Real.dist_eq, abs_lt] at hdist; linarith
    have h1 : cantorCDF u ≤ cantorCDF x := monotone_cantorCDF (le_of_lt hx)
    have h2 : cantorCDF x ≤ cantorCDF (u + 1 / ((N : ℝ) + 1)) := monotone_cantorCDF hle
    have h3 : |cantorCDF (u + 1 / ((N : ℝ) + 1)) - cantorCDF u| < ε := by
      simpa [Real.dist_eq] using hN N le_rfl
    rw [abs_lt] at h3
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

noncomputable def psiFun (u : ℝ) : ℝ :=
  u / 2 + (cantorCDF u + min u 0 + max (u - 1) 0) / 2

lemma continuous_psiFun : Continuous psiFun := by
  unfold psiFun
  exact (continuous_id.div_const 2).add
    (((continuous_cantorCDF.add (continuous_id.min continuous_const)).add
      ((continuous_id.sub continuous_const).max continuous_const)).div_const 2)

lemma strictMono_psiFun : StrictMono psiFun := fun a b hab ↦ by
  unfold psiFun
  have h1 : cantorCDF a ≤ cantorCDF b := monotone_cantorCDF hab.le
  have h2 : min a 0 ≤ min b 0 := min_le_min hab.le le_rfl
  have h3 : max (a - 1) 0 ≤ max (b - 1) 0 := max_le_max (by linarith) le_rfl
  linarith

lemma psiFun_of_le_zero {u : ℝ} (hu : u ≤ 0) : psiFun u = u := by
  have hcdf : cantorCDF u = 0 := by
    unfold cantorCDF
    have : cantorMeasure (Set.Iic u) = 0 :=
      measure_mono_null (Set.Iic_subset_Iic.mpr hu) cantorMeasure_Iic_zero
    simp [this]
  unfold psiFun
  rw [hcdf, min_eq_left hu, max_eq_right (by linarith)]
  ring

lemma psiFun_of_ge_one {u : ℝ} (hu : 1 ≤ u) : psiFun u = u := by
  have hcdf : cantorCDF u = 1 := by
    unfold cantorCDF
    have h1 : cantorMeasure (Set.Iic u) = 1 := le_antisymm
      (by simpa [measure_univ] using measure_mono (μ := cantorMeasure) (Set.subset_univ (Set.Iic u)))
      (cantorMeasure_Iic_one ▸ measure_mono (Set.Iic_subset_Iic.mpr hu))
    simp [h1]
  unfold psiFun
  rw [hcdf, min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

lemma psiFun_of_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    psiFun u = (u + cantorCDF u) / 2 := by
  unfold psiFun
  rw [min_eq_right hu0, max_eq_right (by linarith)]
  ring

lemma surjective_psiFun : Function.Surjective psiFun := fun y ↦ by
  let a := min y 0
  let b := max y 1
  have hab : a ≤ b := le_trans (min_le_right _ _) (le_trans (by norm_num) (le_max_right _ _))
  have ha : psiFun a = a := psiFun_of_le_zero (min_le_right _ _)
  have hb : psiFun b = b := psiFun_of_ge_one (le_max_right _ _)
  have hy : y ∈ Set.Icc (psiFun a) (psiFun b) := by
    rw [ha, hb]; exact ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc hab continuous_psiFun.continuousOn hy
  exact ⟨u, hu⟩

noncomputable def psiHomeo : ℝ ≃ₜ ℝ :=
  (strictMono_psiFun.orderIsoOfSurjective psiFun surjective_psiFun).toHomeomorph

noncomputable def phiHomeo : ℝ ≃ₜ ℝ := psiHomeo.symm

lemma psiHomeo_apply (u : ℝ) : psiHomeo u = psiFun u := rfl

lemma psiHomeo_strictMono : StrictMono psiHomeo := strictMono_psiFun

lemma phiHomeo_strictMono : StrictMono phiHomeo :=
  (strictMono_psiFun.orderIsoOfSurjective psiFun surjective_psiFun).symm.strictMono

lemma psiHomeo_zero : psiHomeo 0 = 0 := psiFun_of_le_zero le_rfl

lemma phiHomeo_zero : phiHomeo 0 = 0 := by
  apply psiHomeo.injective; simp [phiHomeo, psiHomeo_zero]

lemma abs_psiFun_le (u : ℝ) : |psiFun u| ≤ |u| + 1 := by
  by_cases h0 : u ≤ 0
  · rw [psiFun_of_le_zero h0]; linarith
  · by_cases h1 : 1 ≤ u
    · rw [psiFun_of_ge_one h1]; linarith
    · push Not at h0 h1
      rw [psiFun_of_Icc h0.le h1.le]
      have hc0 : 0 ≤ cantorCDF u := ENNReal.toReal_nonneg
      have hc1 : cantorCDF u ≤ 1 := by
        have := monotone_cantorCDF h1.le
        have hce : cantorCDF 1 = 1 := by simp [cantorCDF, cantorMeasure_Iic_one]
        linarith
      rw [abs_of_nonneg (by linarith), abs_of_pos h0]
      linarith

lemma volume_fatCantor_pos : 0 < volume (psiHomeo '' base5Cantor) := by
  let μ₀ : Measure ℝ := (1 / 2 : ENNReal) • volume.restrict (Set.Icc (0 : ℝ) 1) +
    (1 / 2 : ENNReal) • cantorMeasure
  have hfin : IsFiniteMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, measure_univ]
    exact ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩
  have hmap : Measure.map psiHomeo μ₀ = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    have : IsFiniteMeasure (Measure.map psiHomeo μ₀) := Measure.isFiniteMeasure_map μ₀ psiHomeo
    refine Measure.ext_of_Iic _ _ fun t ↦ ?_
    rw [Measure.map_apply psiHomeo.continuous.measurable measurableSet_Iic]
    have hpre : psiHomeo ⁻¹' Set.Iic t = Set.Iic (phiHomeo t) := by
      ext u; simp only [Set.mem_preimage, Set.mem_Iic]
      exact ⟨fun h ↦ by simpa [phiHomeo] using phiHomeo_strictMono.monotone h,
        fun h ↦ by simpa [phiHomeo] using psiHomeo_strictMono.monotone h⟩
    rw [hpre]
    by_cases ht0 : t ≤ 0
    · have hpt : phiHomeo t = t := by
        apply psiHomeo.injective; simp [phiHomeo, psiHomeo_apply, psiFun_of_le_zero ht0]
      rw [hpt]
      have hvol : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iic t) = 0 := by
        rw [Measure.restrict_apply measurableSet_Iic]
        have hsub : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 ⊆ {0} := fun x ⟨hx1, hx2, _⟩ ↦
          le_antisymm (le_trans hx1 ht0) hx2
        exact measure_mono_null hsub Real.volume_singleton
      have hcan : cantorMeasure (Set.Iic t) = 0 :=
        measure_mono_null (Set.Iic_subset_Iic.mpr ht0) cantorMeasure_Iic_zero
      simp [μ₀, hvol, hcan]
    · by_cases ht1 : 1 ≤ t
      · have hpt : phiHomeo t = t := by
          apply psiHomeo.injective; simp [phiHomeo, psiHomeo_apply, psiFun_of_ge_one ht1]
        rw [hpt]
        have hvol : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iic t) = 1 := by
          rw [Measure.restrict_apply measurableSet_Iic]
          have hinter : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 :=
            Set.inter_eq_right.mpr fun x (hx : x ∈ Set.Icc (0 : ℝ) 1) ↦ le_trans hx.2 ht1
          rw [hinter, Real.volume_Icc]; simp
        have hcan : cantorMeasure (Set.Iic t) = 1 := le_antisymm
          (by simpa [measure_univ] using measure_mono (μ := cantorMeasure) (Set.subset_univ (Set.Iic t)))
          (cantorMeasure_Iic_one ▸ measure_mono (Set.Iic_subset_Iic.mpr ht1))
        simp only [μ₀, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hvol, hcan, mul_one, one_div]
        exact ENNReal.inv_two_add_inv_two
      · push Not at ht0 ht1
        set u := phiHomeo t
        have hu0 : 0 ≤ u := by
          rw [← phiHomeo_zero]; exact phiHomeo_strictMono.monotone ht0.le
        have hu1 : u ≤ 1 := by
          have hp1 : phiHomeo 1 = 1 := by
            apply psiHomeo.injective; simp [phiHomeo, psiHomeo_apply, psiFun_of_ge_one le_rfl]
          rw [← hp1]; exact phiHomeo_strictMono.monotone ht1.le
        have hvol_u : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iic u) = ENNReal.ofReal u := by
          rw [Measure.restrict_apply measurableSet_Iic]
          have : Set.Iic u ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 u := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hu1⟩⟩
          rw [this, Real.volume_Icc, sub_zero]
        have hvol_t : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iic t) = ENNReal.ofReal t := by
          rw [Measure.restrict_apply measurableSet_Iic]
          have : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 t := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
            exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht1.le⟩⟩
          rw [this, Real.volume_Icc, sub_zero]
        have hpsi_u : (u + cantorCDF u) / 2 = t := by
          rw [← psiFun_of_Icc hu0 hu1, ← psiHomeo_apply]; exact psiHomeo.apply_symm_apply t
        have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
        simp only [μ₀, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          hvol_u, hvol_t]
        rw [← ENNReal.ofReal_toReal (measure_ne_top cantorMeasure (Set.Iic u))]
        change (1 / 2 : ENNReal) * ENNReal.ofReal u +
          (1 / 2 : ENNReal) * ENNReal.ofReal (cantorCDF u) = ENNReal.ofReal t
        have hcdf_nonneg : 0 ≤ cantorCDF u := ENNReal.toReal_nonneg
        rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hu0) (mul_nonneg (by norm_num) hcdf_nonneg)]
        congr 1; linarith
  have hKsub : psiHomeo '' base5Cantor ⊆ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨u, hu, rfl⟩
    have ⟨h0, h1⟩ := base5Cantor_subset_Icc hu
    exact ⟨psiHomeo_zero ▸ psiHomeo_strictMono.monotone h0,
      (psiFun_of_ge_one le_rfl) ▸ psiHomeo_strictMono.monotone h1⟩
  have hKmeas : MeasurableSet (psiHomeo '' base5Cantor) :=
    (isCompact_base5Cantor.image psiHomeo.continuous).measurableSet
  have hge : (1 / 2 : ENNReal) ≤ volume (psiHomeo '' base5Cantor) := by
    calc
      (1 / 2 : ENNReal) = (1 / 2 : ENNReal) * cantorMeasure base5Cantor := by
        rw [cantorMeasure_base5Cantor, mul_one]
      _ ≤ μ₀ base5Cantor := by simp [μ₀]
      _ = μ₀ (psiHomeo ⁻¹' (psiHomeo '' base5Cantor)) := by
        rw [Set.preimage_image_eq _ psiHomeo.injective]
      _ = (Measure.map psiHomeo μ₀) (psiHomeo '' base5Cantor) :=
        (Measure.map_apply psiHomeo.continuous.measurable hKmeas).symm
      _ = volume.restrict (Set.Icc (0 : ℝ) 1) (psiHomeo '' base5Cantor) := by rw [hmap]
      _ = volume (psiHomeo '' base5Cantor) := by
        rw [Measure.restrict_apply hKmeas, Set.inter_eq_left.mpr hKsub]
  exact lt_of_lt_of_le (by norm_num) hge

noncomputable def planeHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![phiHomeo (p 0), 2 * phiHomeo (p 1)]
  invFun q := WithLp.toLp 2 ![psiHomeo (q 0), psiHomeo (q 1 / 2)]
  left_inv p := by
    ext i; fin_cases i <;> simp [phiHomeo, mul_div_cancel_left₀]
  right_inv q := by
    ext i; fin_cases i
    · change phiHomeo (psiHomeo (q 0)) = q 0; exact psiHomeo.symm_apply_apply _
    · change 2 * phiHomeo (psiHomeo (q 1 / 2)) = q 1
      rw [show phiHomeo (psiHomeo (q 1 / 2)) = q 1 / 2 from psiHomeo.symm_apply_apply _]; ring
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact phiHomeo.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    · exact continuous_const.mul
        (phiHomeo.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact psiHomeo.continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    · exact psiHomeo.continuous.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).div_const 2)

@[simp] lemma planeHomeo_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    planeHomeo p 0 = phiHomeo (p 0) := rfl

@[simp] lemma planeHomeo_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planeHomeo p 1 = 2 * phiHomeo (p 1) := rfl

@[simp] lemma planeHomeo_symm_apply_zero (q : EuclideanSpace ℝ (Fin 2)) :
    planeHomeo.symm q 0 = psiHomeo (q 0) := rfl

@[simp] lemma planeHomeo_symm_apply_one (q : EuclideanSpace ℝ (Fin 2)) :
    planeHomeo.symm q 1 = psiHomeo (q 1 / 2) := rfl

noncomputable def diamondCoordX (r s : ℝ) : ℝ :=
  if s ≤ 1 / 4 then r * (1 - 4 * s)
  else if s ≤ 1 / 2 then -r * (4 * s - 1)
  else if s ≤ 3 / 4 then -r * (3 - 4 * s)
  else r * (4 * s - 3)

noncomputable def diamondCoordY (r s : ℝ) : ℝ :=
  if s ≤ 1 / 4 then r * (4 * s)
  else if s ≤ 1 / 2 then r * (2 - 4 * s)
  else if s ≤ 3 / 4 then -r * (4 * s - 2)
  else -r * (4 - 4 * s)

noncomputable def diamond (r s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![diamondCoordX r s, diamondCoordY r s]

@[simp] lemma diamond_apply_zero (r s : ℝ) : diamond r s 0 = diamondCoordX r s := rfl
@[simp] lemma diamond_apply_one (r s : ℝ) : diamond r s 1 = diamondCoordY r s := rfl

noncomputable def curve (t s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planeHomeo.symm (diamond (Real.exp t) s)

lemma diamondCoordX_q1 (r : ℝ) {s : ℝ} (hs : s ≤ 1 / 4) :
    diamondCoordX r s = r * (1 - 4 * s) := if_pos hs

lemma diamondCoordY_q1 (r : ℝ) {s : ℝ} (hs : s ≤ 1 / 4) :
    diamondCoordY r s = r * (4 * s) := if_pos hs

lemma diamondCoordX_q2 (r : ℝ) {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 1 / 2) :
    diamondCoordX r s = -r * (4 * s - 1) := by
  unfold diamondCoordX
  by_cases hs : s ≤ 1 / 4
  · have : s = 1 / 4 := le_antisymm hs h1
    subst this; rw [if_pos le_rfl]; ring
  · rw [if_neg hs, if_pos h2]

lemma diamondCoordY_q2 (r : ℝ) {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 1 / 2) :
    diamondCoordY r s = r * (2 - 4 * s) := by
  unfold diamondCoordY
  by_cases hs : s ≤ 1 / 4
  · have : s = 1 / 4 := le_antisymm hs h1
    subst this; rw [if_pos le_rfl]; ring
  · rw [if_neg hs, if_pos h2]

lemma diamondCoordX_q3 (r : ℝ) {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 3 / 4) :
    diamondCoordX r s = -r * (3 - 4 * s) := by
  unfold diamondCoordX
  have h14 : ¬ s ≤ 1 / 4 := by linarith
  by_cases hs : s ≤ 1 / 2
  · have : s = 1 / 2 := le_antisymm hs h1
    subst this; rw [if_neg h14, if_pos le_rfl]; ring
  · rw [if_neg h14, if_neg hs, if_pos h2]

lemma diamondCoordY_q3 (r : ℝ) {s : ℝ} (h1 : 1 / 2 ≤ s) (h2 : s ≤ 3 / 4) :
    diamondCoordY r s = -r * (4 * s - 2) := by
  unfold diamondCoordY
  have h14 : ¬ s ≤ 1 / 4 := by linarith
  by_cases hs : s ≤ 1 / 2
  · have : s = 1 / 2 := le_antisymm hs h1
    subst this; rw [if_neg h14, if_pos le_rfl]; ring
  · rw [if_neg h14, if_neg hs, if_pos h2]

lemma diamondCoordX_q4 (r : ℝ) {s : ℝ} (h1 : 3 / 4 ≤ s) :
    diamondCoordX r s = r * (4 * s - 3) := by
  unfold diamondCoordX
  have h14 : ¬ s ≤ 1 / 4 := by linarith
  have h12 : ¬ s ≤ 1 / 2 := by linarith
  by_cases hs : s ≤ 3 / 4
  · have : s = 3 / 4 := le_antisymm hs h1
    subst this; rw [if_neg h14, if_neg h12, if_pos le_rfl]; ring
  · rw [if_neg h14, if_neg h12, if_neg hs]

lemma diamondCoordY_q4 (r : ℝ) {s : ℝ} (h1 : 3 / 4 ≤ s) :
    diamondCoordY r s = -r * (4 - 4 * s) := by
  unfold diamondCoordY
  have h14 : ¬ s ≤ 1 / 4 := by linarith
  have h12 : ¬ s ≤ 1 / 2 := by linarith
  by_cases hs : s ≤ 3 / 4
  · have : s = 3 / 4 := le_antisymm hs h1
    subst this; rw [if_neg h14, if_neg h12, if_pos le_rfl]; ring
  · rw [if_neg h14, if_neg h12, if_neg hs]

lemma diamond_l1 (r : ℝ) (hr : 0 < r) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |diamond r s 0| + |diamond r s 1| = r := by
  simp only [diamond_apply_zero, diamond_apply_one, diamondCoordX, diamondCoordY]
  rcases hs with ⟨hs0, hs1⟩
  split_ifs with h1 h2 h3
  · rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by nlinarith)]; ring
  · push Not at h1
    rw [abs_of_nonpos (by nlinarith), abs_of_nonneg (by nlinarith)]; ring
  · push Not at h1 h2
    rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by nlinarith)]; ring
  · push Not at h1 h2 h3
    rw [abs_of_nonneg (by nlinarith), abs_of_nonpos (by nlinarith)]; ring

lemma diamond_range (r : ℝ) (hr : 0 < r) :
    diamond r '' Set.Icc 0 1 = {q : EuclideanSpace ℝ (Fin 2) | |q 0| + |q 1| = r} := by
  ext q
  constructor
  · rintro ⟨s, hs, rfl⟩; exact diamond_l1 r hr hs
  · intro hq
    change |q 0| + |q 1| = r at hq
    by_cases hx : 0 ≤ q 0
    · by_cases hy : 0 ≤ q 1
      · rw [abs_of_nonneg hx, abs_of_nonneg hy] at hq
        have hs14 : q 1 / (4 * r) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        refine ⟨q 1 / (4 * r), ⟨by positivity, by linarith⟩, ?_⟩
        ext i; fin_cases i
        · change diamondCoordX r (q 1 / (4 * r)) = q 0
          rw [diamondCoordX_q1 r hs14]; field_simp [hr.ne']; linarith
        · change diamondCoordY r (q 1 / (4 * r)) = q 1
          rw [diamondCoordY_q1 r hs14]; field_simp [hr.ne']
      · push Not at hy
        rw [abs_of_nonneg hx, abs_of_neg hy] at hq
        have hs34 : 3 / 4 ≤ 1 + q 1 / (4 * r) := by
          have : -(1 / 4 : ℝ) ≤ q 1 / (4 * r) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        have hs1 : 1 + q 1 / (4 * r) ≤ 1 := by
          have : q 1 / (4 * r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy.le (by positivity)
          linarith
        refine ⟨1 + q 1 / (4 * r), ⟨by linarith, hs1⟩, ?_⟩
        ext i; fin_cases i
        · change diamondCoordX r (1 + q 1 / (4 * r)) = q 0
          rw [diamondCoordX_q4 r hs34]; field_simp [hr.ne']; linarith
        · change diamondCoordY r (1 + q 1 / (4 * r)) = q 1
          rw [diamondCoordY_q4 r hs34]; field_simp [hr.ne']; ring
    · push Not at hx
      by_cases hy : 0 ≤ q 1
      · rw [abs_of_neg hx, abs_of_nonneg hy] at hq
        have h1 : 1 / 4 ≤ 1 / 4 - q 0 / (4 * r) := by
          have : q 0 / (4 * r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.le (by positivity)
          linarith
        have h2 : 1 / 4 - q 0 / (4 * r) ≤ 1 / 2 := by
          have : -(1 / 4 : ℝ) ≤ q 0 / (4 * r) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        refine ⟨1 / 4 - q 0 / (4 * r), ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i
        · change diamondCoordX r (1 / 4 - q 0 / (4 * r)) = q 0
          rw [diamondCoordX_q2 r h1 h2]; field_simp [hr.ne']; ring
        · change diamondCoordY r (1 / 4 - q 0 / (4 * r)) = q 1
          rw [diamondCoordY_q2 r h1 h2]; field_simp [hr.ne']; linarith
      · push Not at hy
        rw [abs_of_neg hx, abs_of_neg hy] at hq
        have h1 : 1 / 2 ≤ 1 / 2 - q 1 / (4 * r) := by
          have : q 1 / (4 * r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hy.le (by positivity)
          linarith
        have h2 : 1 / 2 - q 1 / (4 * r) ≤ 3 / 4 := by
          have : -(1 / 4 : ℝ) ≤ q 1 / (4 * r) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        refine ⟨1 / 2 - q 1 / (4 * r), ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i
        · change diamondCoordX r (1 / 2 - q 1 / (4 * r)) = q 0
          rw [diamondCoordX_q3 r h1 h2]; field_simp [hr.ne']; linarith
        · change diamondCoordY r (1 / 2 - q 1 / (4 * r)) = q 1
          rw [diamondCoordY_q3 r h1 h2]; field_simp [hr.ne']; ring

lemma continuous_diamond (r : ℝ) : Continuous (diamond r) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · unfold diamondCoordX
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun s hs ↦ ?_)
    · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun s hs ↦ ?_)
      · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
          (fun s hs ↦ by subst hs; ring)
      · subst hs; simp only [show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, ↓reduceIte]; ring
    · subst hs; simp only [show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]; ring
  · unfold diamondCoordY
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun s hs ↦ ?_)
    · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun s hs ↦ ?_)
      · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
          (fun s hs ↦ by subst hs; ring)
      · subst hs; simp only [show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num, ↓reduceIte]; ring
    · subst hs; simp only [show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte]; ring

lemma injOn_diamond (r : ℝ) (hr : 0 < r) : Set.InjOn (diamond r) (Set.Ico 0 1) := by
  intro s₁ hs₁ s₂ hs₂ heq
  have hx := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  have hy := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
  simp only [diamond_apply_zero, diamond_apply_one, diamondCoordX, diamondCoordY] at hx hy
  rcases hs₁ with ⟨h10, h11⟩; rcases hs₂ with ⟨h20, h21⟩
  split_ifs at hx hy <;> nlinarith

lemma boundedVariationOn_euclidean_of_coords {f : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    (h0 : BoundedVariationOn (fun x ↦ f x 0) s) (h1 : BoundedVariationOn (fun x ↦ f x 1) s) :
    BoundedVariationOn f s := by
  rw [BoundedVariationOn, ← lt_top_iff_ne_top] at h0 h1 ⊢
  have hle : eVariationOn f s ≤ eVariationOn (fun x ↦ f x 0) s + eVariationOn (fun x ↦ f x 1) s := by
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    calc
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ≤
          ∑ i ∈ Finset.range n, (edist (f (u (i + 1)) 0) (f (u i) 0) +
            edist (f (u (i + 1)) 1) (f (u i) 1)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        have ha : 0 ≤ dist (f (u (i + 1)) 0) (f (u i) 0) := dist_nonneg
        have hb : 0 ≤ dist (f (u (i + 1)) 1) (f (u i) 1) := dist_nonneg
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      _ = (∑ i ∈ Finset.range n, edist (f (u (i + 1)) 0) (f (u i) 0)) +
          (∑ i ∈ Finset.range n, edist (f (u (i + 1)) 1) (f (u i) 1)) := Finset.sum_add_distrib
      _ ≤ eVariationOn (fun x ↦ f x 0) s + eVariationOn (fun x ↦ f x 1) s :=
        add_le_add (eVariationOn.sum_le hu_mono hu_mem) (eVariationOn.sum_le hu_mono hu_mem)
  exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨h0, h1⟩)

lemma boundedVariationOn_of_antitoneOn {f : ℝ → ℝ} {s : Set ℝ} {C : ℝ}
    (hf : AntitoneOn f s) (hb : ∀ x ∈ s, |f x| ≤ C) : BoundedVariationOn f s := by
  have hmono : MonotoneOn (fun x ↦ -f x) s := fun a ha b hb hab ↦ neg_le_neg (hf ha hb hab)
  have hbv : BoundedVariationOn (fun x ↦ -f x) s :=
    hmono.boundedVariationOn (C := C) fun x hx ↦ by simpa using hb x hx
  have heq : eVariationOn f s = eVariationOn (fun x ↦ -f x) s := by
    unfold eVariationOn
    congr 1; ext ⟨n, u, hu_mono, hu_mem⟩
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [edist_neg_neg]
  simpa [BoundedVariationOn, heq] using hbv

lemma boundedVariationOn_quarter (t : ℝ) {a b : ℝ}
    (hx : MonotoneOn (fun s ↦ diamondCoordX (Real.exp t) s) (Set.Icc a b) ∨
          AntitoneOn (fun s ↦ diamondCoordX (Real.exp t) s) (Set.Icc a b))
    (hy : MonotoneOn (fun s ↦ diamondCoordY (Real.exp t) s) (Set.Icc a b) ∨
          AntitoneOn (fun s ↦ diamondCoordY (Real.exp t) s) (Set.Icc a b)) :
    BoundedVariationOn (curve t) (Set.Icc a b) := by
  have hcont : Continuous (curve t) := planeHomeo.symm.continuous.comp (continuous_diamond (Real.exp t))
  have hc0 : Continuous (fun s ↦ |curve t s 0|) :=
    continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hcont)
  have hc1 : Continuous (fun s ↦ |curve t s 1|) :=
    continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hcont)
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hc0).bddAbove
  obtain ⟨D, hD⟩ := (isCompact_Icc.image hc1).bddAbove
  refine boundedVariationOn_euclidean_of_coords ?_ ?_
  · rcases hx with hxm | hxa
    · refine MonotoneOn.boundedVariationOn (C := C)
        (fun s₁ hs₁ s₂ hs₂ h ↦ psiHomeo_strictMono.monotone (hxm hs₁ hs₂ h))
        (fun s hs ↦ hC ⟨s, hs, rfl⟩)
    · refine boundedVariationOn_of_antitoneOn (C := C)
        (fun s₁ hs₁ s₂ hs₂ h ↦ psiHomeo_strictMono.monotone (hxa hs₁ hs₂ h))
        (fun s hs ↦ hC ⟨s, hs, rfl⟩)
  · rcases hy with hym | hya
    · refine MonotoneOn.boundedVariationOn (C := D)
        (fun s₁ hs₁ s₂ hs₂ h ↦ psiHomeo_strictMono.monotone
          (div_le_div_of_nonneg_right (hym hs₁ hs₂ h) (by norm_num)))
        (fun s hs ↦ hD ⟨s, hs, rfl⟩)
    · refine boundedVariationOn_of_antitoneOn (C := D)
        (fun s₁ hs₁ s₂ hs₂ h ↦ psiHomeo_strictMono.monotone
          (div_le_div_of_nonneg_right (hya hs₁ hs₂ h) (by norm_num)))
        (fun s hs ↦ hD ⟨s, hs, rfl⟩)

lemma isRectifiableJordanCurve_curve (t : ℝ) : IsRectifiableJordanCurve (curve t) := by
  have hr : 0 < Real.exp t := Real.exp_pos t
  refine ⟨(planeHomeo.symm.continuous.comp (continuous_diamond _)).continuousOn, ?_, ?_, ?_⟩
  · unfold curve; congr 1; ext i; fin_cases i
    · change diamondCoordX (Real.exp t) 0 = diamondCoordX (Real.exp t) 1
      rw [diamondCoordX_q1 _ (by norm_num), diamondCoordX_q4 _ (by norm_num)]; ring
    · change diamondCoordY (Real.exp t) 0 = diamondCoordY (Real.exp t) 1
      rw [diamondCoordY_q1 _ (by norm_num), diamondCoordY_q4 _ (by norm_num)]; ring
  · exact planeHomeo.symm.injective.comp_injOn (injOn_diamond _ hr)
  · have hq1 : BoundedVariationOn (curve t) (Set.Icc 0 (1 / 4)) := by
      refine boundedVariationOn_quarter t (Or.inr fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
        (Or.inl fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      · dsimp only; rw [diamondCoordX_q1 _ hs₁.2, diamondCoordX_q1 _ hs₂.2]; nlinarith
      · dsimp only; rw [diamondCoordY_q1 _ hs₁.2, diamondCoordY_q1 _ hs₂.2]; nlinarith
    have hq2 : BoundedVariationOn (curve t) (Set.Icc (1 / 4) (1 / 2)) := by
      refine boundedVariationOn_quarter t (Or.inr fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
        (Or.inr fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      · dsimp only; rw [diamondCoordX_q2 _ hs₁.1 hs₁.2, diamondCoordX_q2 _ hs₂.1 hs₂.2]; nlinarith
      · dsimp only; rw [diamondCoordY_q2 _ hs₁.1 hs₁.2, diamondCoordY_q2 _ hs₂.1 hs₂.2]; nlinarith
    have hq3 : BoundedVariationOn (curve t) (Set.Icc (1 / 2) (3 / 4)) := by
      refine boundedVariationOn_quarter t (Or.inl fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
        (Or.inr fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      · dsimp only; rw [diamondCoordX_q3 _ hs₁.1 hs₁.2, diamondCoordX_q3 _ hs₂.1 hs₂.2]; nlinarith
      · dsimp only; rw [diamondCoordY_q3 _ hs₁.1 hs₁.2, diamondCoordY_q3 _ hs₂.1 hs₂.2]; nlinarith
    have hq4 : BoundedVariationOn (curve t) (Set.Icc (3 / 4) 1) := by
      refine boundedVariationOn_quarter t (Or.inl fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
        (Or.inl fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
      · dsimp only; rw [diamondCoordX_q4 _ hs₁.1, diamondCoordX_q4 _ hs₂.1]; nlinarith
      · dsimp only; rw [diamondCoordY_q4 _ hs₁.1, diamondCoordY_q4 _ hs₂.1]; nlinarith
    have hjoin : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
        BoundedVariationOn (curve t) (Set.Icc a b) →
        BoundedVariationOn (curve t) (Set.Icc b c) →
        BoundedVariationOn (curve t) (Set.Icc a c) := fun hab hbc h1 h2 ↦ by
      rw [BoundedVariationOn, ← lt_top_iff_ne_top] at h1 h2 ⊢
      have hadd := eVariationOn.Icc_add_Icc (curve t) (s := Set.univ) hab hbc (Set.mem_univ _)
      simp only [Set.univ_inter] at hadd
      rw [← hadd]; exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
    exact hjoin (by norm_num) (by norm_num)
      (hjoin (by norm_num) (by norm_num)
        (hjoin (by norm_num) (by norm_num) hq1 hq2) hq3) hq4

lemma curve_image (t : ℝ) :
    curve t '' Set.Icc 0 1 =
      {p : EuclideanSpace ℝ (Fin 2) | |phiHomeo (p 0)| + |2 * phiHomeo (p 1)| = Real.exp t} := by
  have h1 : curve t '' Set.Icc 0 1 = planeHomeo.symm '' (diamond (Real.exp t) '' Set.Icc 0 1) := by
    rw [Set.image_image]; rfl
  rw [h1, diamond_range _ (Real.exp_pos t)]
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h0 : phiHomeo (planeHomeo.symm q 0) = q 0 := by simp [phiHomeo]
    have h1' : 2 * phiHomeo (planeHomeo.symm q 1) = q 1 := by simp [phiHomeo]; ring
    rw [h0, h1']; exact hq
  · intro hp
    exact ⟨planeHomeo p, by simpa using hp, planeHomeo.symm_apply_apply p⟩

lemma continuous_l1 : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0| + |v 1|) :=
  (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).add
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

lemma isConnected_l1_lt (r : ℝ) (hr : 0 < r) :
    IsConnected {q : EuclideanSpace ℝ (Fin 2) | |q 0| + |q 1| < r} := by
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | |q 0| + |q 1| < r} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc
      |a * x 0 + b * y 0| + |a * x 1 + b * y 1| ≤
          (|a * x 0| + |b * y 0|) + (|a * x 1| + |b * y 1|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = a * (|x 0| + |x 1|) + b * (|y 0| + |y 1|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring
      _ < a * r + b * r := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · nlinarith
      _ = r := by rw [← add_mul, hab, one_mul]
  exact hconv.isConnected ⟨0, by simp [hr]⟩

lemma isConnected_l1_gt (r : ℝ) (hr : 0 < r) :
    IsConnected {q : EuclideanSpace ℝ (Fin 2) | r < |q 0| + |q 1|} := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ ((r + (|u 0| + |u 1|)) / (|u 0| + |u 1|)) • u
  have hne0 : ∀ u : EuclideanSpace ℝ (Fin 2), u ∈ ({0} : Set _)ᶜ → 0 < |u 0| + |u 1| := fun u hu ↦ by
    by_contra hle
    push Not at hle
    have h0 : |u 0| = 0 := by linarith [abs_nonneg (u 0), abs_nonneg (u 1)]
    have h1 : |u 1| = 0 := by linarith [abs_nonneg (u 0), abs_nonneg (u 1)]
    exact hu (by ext i; fin_cases i <;> simp [abs_eq_zero.mp h0, abs_eq_zero.mp h1])
  have hcont : ContinuousOn f ({0} : Set _)ᶜ := fun u hu ↦
    (((continuous_const.add continuous_l1).continuousAt.div continuous_l1.continuousAt
      (hne0 u hu).ne').smul continuous_id.continuousAt).continuousWithinAt
  have himg : f '' ({0} : Set _)ᶜ = {q : EuclideanSpace ℝ (Fin 2) | r < |q 0| + |q 1|} := by
    ext q; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hpos := hne0 u hu
      have hfac : 0 < (r + (|u 0| + |u 1|)) / (|u 0| + |u 1|) := by positivity
      simp only [f, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hfac]
      rw [← mul_add, div_mul_cancel₀ _ hpos.ne']; linarith
    · intro hq
      have hqpos : 0 < |q 0| + |q 1| := lt_trans hr hq
      let c : ℝ := (|q 0| + |q 1| - r) / (|q 0| + |q 1|)
      have hc : 0 < c := by positivity
      refine ⟨c • q, ?_, ?_⟩
      · intro h0
        have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ |v 0| + |v 1|) h0
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, PiLp.zero_apply,
          abs_zero, add_zero] at this
        rw [← mul_add] at this
        nlinarith
      · have hnorm : |(c • q) 0| + |(c • q) 1| = |q 0| + |q 1| - r := by
          simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, ← mul_add]
          dsimp [c]; field_simp [hqpos.ne']
        simp only [f, hnorm, smul_smul]
        have : (r + (|q 0| + |q 1| - r)) / (|q 0| + |q 1| - r) * c = 1 := by
          dsimp [c]; field_simp [hqpos.ne', (sub_pos.mpr hq).ne']; ring
        rw [this, one_smul]
  rw [← himg]
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  exact (isConnected_compl_singleton_of_one_lt_rank hrank 0).image _ hcont

lemma bounded_interior (T : ℝ) :
    Bornology.IsBounded
      (planeHomeo.symm '' {q : EuclideanSpace ℝ (Fin 2) | |q 0| + |q 1| < Real.exp T}) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨2 * (Real.exp T + 1), ?_⟩
  rintro p ⟨q, hq, rfl⟩
  simp only [Set.mem_ofPred_eq] at hq
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h0 : |planeHomeo.symm q 0| ≤ Real.exp T + 1 := by
    simpa [psiHomeo_apply] using (abs_psiFun_le (q 0)).trans (by linarith [abs_nonneg (q 1)])
  have h1 : |planeHomeo.symm q 1| ≤ Real.exp T + 1 := by
    simpa [psiHomeo_apply] using (abs_psiFun_le (q 1 / 2)).trans
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg (q 0), abs_nonneg (q 1)])
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (planeHomeo.symm q 0), abs_nonneg (planeHomeo.symm q 1), Real.exp_pos T]

lemma not_bounded_exterior (T : ℝ) :
    ¬ Bornology.IsBounded
      (planeHomeo.symm '' {q : EuclideanSpace ℝ (Fin 2) | Real.exp T < |q 0| + |q 1|}) := by
  intro hb
  rw [Metric.isBounded_iff_subset_closedBall 0] at hb
  rcases hb with ⟨R, hR⟩
  let M : ℝ := max (max R (Real.exp T)) 1 + 1
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![M, 0]
  have hq : Real.exp T < |q 0| + |q 1| := by
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero,
      add_zero, abs_of_pos (show 0 < M by positivity)]
    linarith [le_max_right R (Real.exp T), le_max_left (max R (Real.exp T)) 1]
  have hmem := hR ⟨q, hq, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hM1 : 1 ≤ M := by linarith [le_max_right (max R (Real.exp T)) 1]
  have h0 : planeHomeo.symm q 0 = M := by
    simp [q, psiHomeo_apply, psiFun_of_ge_one hM1]
  have hnorm : M ≤ ‖planeHomeo.symm q‖ := by
    have := PiLp.norm_apply_le (planeHomeo.symm q) 0
    rw [h0, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    exact this
  linarith [le_max_left R (Real.exp T), le_max_left (max R (Real.exp T)) 1]

lemma phi_sum_symm (q : EuclideanSpace ℝ (Fin 2)) :
    |phiHomeo (planeHomeo.symm q 0)| + |2 * phiHomeo (planeHomeo.symm q 1)| = |q 0| + |q 1| := by
  have h0 : phiHomeo (planeHomeo.symm q 0) = q 0 := by simp [phiHomeo]
  have h1 : 2 * phiHomeo (planeHomeo.symm q 1) = q 1 := by simp [phiHomeo]; ring
  rw [h0, h1]

lemma connectedComponentIn_of_interior (T : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hlt : |phiHomeo (x 0)| + |2 * phiHomeo (x 1)| < Real.exp T) :
    connectedComponentIn (curve T '' Set.Icc 0 1)ᶜ x =
      planeHomeo.symm '' {q : EuclideanSpace ℝ (Fin 2) | |q 0| + |q 1| < Real.exp T} := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    planeHomeo.symm '' {q : EuclideanSpace ℝ (Fin 2) | |q 0| + |q 1| < Real.exp T}
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    planeHomeo.symm '' {q : EuclideanSpace ℝ (Fin 2) | Real.exp T < |q 0| + |q 1|}
  have hUconn : IsConnected U :=
    (isConnected_l1_lt _ (Real.exp_pos T)).image _ planeHomeo.symm.continuous.continuousOn
  have hUsub : U ⊆ (curve T '' Set.Icc 0 1)ᶜ := by
    rintro p ⟨q, hq, rfl⟩ hp
    rw [curve_image] at hp
    change |phiHomeo (planeHomeo.symm q 0)| + |2 * phiHomeo (planeHomeo.symm q 1)| = Real.exp T at hp
    rw [phi_sum_symm] at hp
    change |q 0| + |q 1| < Real.exp T at hq
    linarith
  have hUopen : IsOpen U := planeHomeo.symm.isOpenMap _ (isOpen_lt continuous_l1 continuous_const)
  have hVopen : IsOpen V := planeHomeo.symm.isOpenMap _ (isOpen_lt continuous_const continuous_l1)
  have hxU : x ∈ U := ⟨planeHomeo x, by simpa using hlt, planeHomeo.symm_apply_apply x⟩
  have hx : x ∈ (curve T '' Set.Icc 0 1)ᶜ := hUsub hxU
  refine Set.Subset.antisymm ?_ (hUconn.isPreconnected.subset_connectedComponentIn hxU hUsub)
  have hcomp_conn := isPreconnected_connectedComponentIn (F := (curve T '' Set.Icc 0 1)ᶜ) (x := x)
  intro y hy
  by_contra hyU
  have hyV : y ∈ V := by
    have hyc : y ∈ (curve T '' Set.Icc 0 1)ᶜ := connectedComponentIn_subset _ _ hy
    have hyne : |phiHomeo (y 0)| + |2 * phiHomeo (y 1)| ≠ Real.exp T := fun heq ↦
      hyc (by rw [curve_image]; exact heq)
    rcases lt_or_gt_of_ne hyne with hylt | hygt
    · exfalso; exact hyU ⟨planeHomeo y, by simpa using hylt, planeHomeo.symm_apply_apply y⟩
    · exact ⟨planeHomeo y, by simpa using hygt, planeHomeo.symm_apply_apply y⟩
  have hcov : connectedComponentIn (curve T '' Set.Icc 0 1)ᶜ x ⊆ U ∪ V := by
    intro z hz
    have hzc : z ∈ (curve T '' Set.Icc 0 1)ᶜ := connectedComponentIn_subset _ _ hz
    have hzne : |phiHomeo (z 0)| + |2 * phiHomeo (z 1)| ≠ Real.exp T := fun heq ↦
      hzc (by rw [curve_image]; exact heq)
    rcases lt_or_gt_of_ne hzne with hzlt | hzgt
    · exact Or.inl ⟨planeHomeo z, by simpa using hzlt, planeHomeo.symm_apply_apply z⟩
    · exact Or.inr ⟨planeHomeo z, by simpa using hzgt, planeHomeo.symm_apply_apply z⟩
  have hdisj := hcomp_conn U V hUopen hVopen hcov ⟨x, mem_connectedComponentIn hx, hxU⟩ ⟨y, hy, hyV⟩
  rcases hdisj with ⟨z, _, ⟨q₁, hq₁, rfl⟩, ⟨q₂, hq₂, hqeq⟩⟩
  have := planeHomeo.symm.injective hqeq; subst this
  simp only [Set.mem_ofPred_eq] at hq₁ hq₂; linarith

lemma connectedComponentIn_eq_interior (T : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (curve T '' Set.Icc 0 1)ᶜ)
    (hbd : Bornology.IsBounded (connectedComponentIn (curve T '' Set.Icc 0 1)ᶜ x)) :
    connectedComponentIn (curve T '' Set.Icc 0 1)ᶜ x =
      planeHomeo.symm '' {q : EuclideanSpace ℝ (Fin 2) | |q 0| + |q 1| < Real.exp T} := by
  have hxne : |phiHomeo (x 0)| + |2 * phiHomeo (x 1)| ≠ Real.exp T := fun heq ↦
    hx (by rw [curve_image]; exact heq)
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · exact connectedComponentIn_of_interior T hlt
  · exfalso
    let V : Set (EuclideanSpace ℝ (Fin 2)) :=
      planeHomeo.symm '' {q : EuclideanSpace ℝ (Fin 2) | Real.exp T < |q 0| + |q 1|}
    have hVconn : IsConnected V :=
      (isConnected_l1_gt _ (Real.exp_pos T)).image _ planeHomeo.symm.continuous.continuousOn
    have hVsub : V ⊆ (curve T '' Set.Icc 0 1)ᶜ := by
      rintro p ⟨q, hq, rfl⟩ hp
      rw [curve_image] at hp
      change |phiHomeo (planeHomeo.symm q 0)| + |2 * phiHomeo (planeHomeo.symm q 1)| = Real.exp T at hp
      rw [phi_sum_symm] at hp
      change Real.exp T < |q 0| + |q 1| at hq
      linarith
    have hxV : x ∈ V := ⟨planeHomeo x, by simpa using hgt, planeHomeo.symm_apply_apply x⟩
    exact not_bounded_exterior T (hbd.subset (hVconn.isPreconnected.subset_connectedComponentIn hxV hVsub))

end RectifiableFubiniCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372345.main) := by
  open RectifiableFubiniCounterexample in
  intro hmain
  let K : Set ℝ := psiHomeo '' base5Cantor
  let Q : Set (EuclideanSpace ℝ (Fin 2)) := WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ K)
  let E_all : Set (EuclideanSpace ℝ (Fin 2)) := Q \ {0}
  let E : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t ↦ E_all ∩ (curve t '' Set.Icc 0 1)
  have hcover : (⋃ t : ℝ, curve t '' Set.Icc 0 1) = ({0} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := by
    ext p
    simp only [Set.mem_iUnion, curve_image, Set.mem_ofPred_eq, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ht⟩ rfl
      simp [phiHomeo_zero] at ht
      linarith [Real.exp_pos t]
    · intro hp
      have hpos : 0 < |phiHomeo (p 0)| + |2 * phiHomeo (p 1)| := by
        by_contra hle; push Not at hle
        have h0 : phiHomeo (p 0) = 0 := abs_eq_zero.mp
          (by linarith [abs_nonneg (phiHomeo (p 0)), abs_nonneg (2 * phiHomeo (p 1))])
        have h1 : phiHomeo (p 1) = 0 := by
          have h2 : |2 * phiHomeo (p 1)| = 0 :=
            by linarith [abs_nonneg (phiHomeo (p 0)), abs_nonneg (2 * phiHomeo (p 1))]
          have h3 : 2 * phiHomeo (p 1) = 0 := abs_eq_zero.mp h2
          linarith
        exact hp (by ext i; fin_cases i <;>
          [exact phiHomeo.injective (h0.trans phiHomeo_zero.symm);
           exact phiHomeo.injective (h1.trans phiHomeo_zero.symm)])
      exact ⟨Real.log (|phiHomeo (p 0)| + |2 * phiHomeo (p 1)|), (Real.exp_log hpos).symm⟩
  have hunion : (⋃ t : ℝ, E t) = E_all := by
    rw [← Set.inter_iUnion, hcover]
    exact Set.inter_eq_left.mpr fun p hp ↦ hp.2
  have hKmeas : MeasurableSet K := (isCompact_base5Cantor.image psiHomeo.continuous).measurableSet
  have hQmeas : MeasurableSet Q :=
    (MeasurableSet.univ_pi fun _ ↦ hKmeas).preimage
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hEmeas : MeasurableSet (⋃ t : ℝ, E t) := by
    rw [hunion]; exact hQmeas.diff (measurableSet_singleton 0)
  have hbd_ex : ∀ T, ∃ x ∈ (curve T '' Set.Icc 0 1)ᶜ,
      Bornology.IsBounded (connectedComponentIn (curve T '' Set.Icc 0 1)ᶜ x) := fun T ↦ by
    have h0lt : |phiHomeo ((0 : EuclideanSpace ℝ (Fin 2)) 0)| +
        |2 * phiHomeo ((0 : EuclideanSpace ℝ (Fin 2)) 1)| < Real.exp T := by
      simpa [phiHomeo_zero] using Real.exp_pos T
    refine ⟨0, ?_, ?_⟩
    · intro h0
      rw [curve_image] at h0
      change |phiHomeo ((0 : EuclideanSpace ℝ (Fin 2)) 0)| +
        |2 * phiHomeo ((0 : EuclideanSpace ℝ (Fin 2)) 1)| = Real.exp T at h0
      linarith
    · rw [connectedComponentIn_of_interior T h0lt]; exact bounded_interior T
  have hmono : ∀ t T, t < T → ∀ x ∈ (curve T '' Set.Icc 0 1)ᶜ,
      Bornology.IsBounded (connectedComponentIn (curve T '' Set.Icc 0 1)ᶜ x) →
      curve t '' Set.Icc 0 1 ⊆ closure (connectedComponentIn (curve T '' Set.Icc 0 1)ᶜ x) := by
    intro t T htT x hx hbd
    rw [connectedComponentIn_eq_interior T hx hbd]
    refine Set.Subset.trans ?_ subset_closure
    intro p hp
    rw [curve_image] at hp
    change |phiHomeo (p 0)| + |2 * phiHomeo (p 1)| = Real.exp t at hp
    refine ⟨planeHomeo p, ?_, planeHomeo.symm_apply_apply p⟩
    change |phiHomeo (p 0)| + |2 * phiHomeo (p 1)| < Real.exp T
    linarith [Real.exp_lt_exp.mpr htT]
  have hH1 : ∀ t, Measure.hausdorffMeasure 1 (E t) = 0 := fun t ↦ by
    have hsub : (E t).Subsingleton := by
      intro p hp q hq
      have hpQ : p 0 ∈ K ∧ p 1 ∈ K := ⟨hp.1.1 0 (Set.mem_univ _), hp.1.1 1 (Set.mem_univ _)⟩
      have hqQ : q 0 ∈ K ∧ q 1 ∈ K := ⟨hq.1.1 0 (Set.mem_univ _), hq.1.1 1 (Set.mem_univ _)⟩
      rcases hpQ.1 with ⟨u₀, ⟨a, rfl⟩, ha⟩
      rcases hpQ.2 with ⟨u₁, ⟨b, rfl⟩, hb⟩
      rcases hqQ.1 with ⟨v₀, ⟨a', rfl⟩, ha'⟩
      rcases hqQ.2 with ⟨v₁, ⟨b', rfl⟩, hb'⟩
      have hpc : |phiHomeo (p 0)| + |2 * phiHomeo (p 1)| = Real.exp t := by
        simpa [curve_image] using hp.2
      have hqc : |phiHomeo (q 0)| + |2 * phiHomeo (q 1)| = Real.exp t := by
        simpa [curve_image] using hq.2
      have hpa : phiHomeo (p 0) = toBase5 a := by rw [← ha]; exact psiHomeo.symm_apply_apply _
      have hpb : phiHomeo (p 1) = toBase5 b := by rw [← hb]; exact psiHomeo.symm_apply_apply _
      have hqa : phiHomeo (q 0) = toBase5 a' := by rw [← ha']; exact psiHomeo.symm_apply_apply _
      have hqb : phiHomeo (q 1) = toBase5 b' := by rw [← hb']; exact psiHomeo.symm_apply_apply _
      rw [hpa, hpb, abs_of_nonneg (toBase5_nonneg a), abs_of_nonneg (by linarith [toBase5_nonneg b])] at hpc
      rw [hqa, hqb, abs_of_nonneg (toBase5_nonneg a'), abs_of_nonneg (by linarith [toBase5_nonneg b'])] at hqc
      obtain ⟨rfl, rfl⟩ := toBase5_add_two_mul_inj (hpc.trans hqc.symm)
      ext i; fin_cases i
      · exact ha.symm.trans ha'
      · exact hb.symm.trans hb'
    rcases hsub.eq_empty_or_singleton with hempty | ⟨p, hp⟩
    · rw [hempty, measure_empty]
    · rw [hp]
      exact (Measure.hausdorffMeasure_zero_or_top (by norm_num : (0 : ℝ) < 1) {p}).resolve_right
        (by rw [Measure.hausdorffMeasure_zero_singleton]; simp)
  have hzero := hmain curve E isRectifiableJordanCurve_curve hcover hbd_ex hmono
    (fun _ ↦ Set.inter_subset_right) hH1 hEmeas
  rw [hunion] at hzero
  have hvol0 : volume ({0} : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    have hpre : ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ ({0} : Set ℝ)) := by
      ext p
      constructor
      · rintro rfl i _; rfl
      · intro hp; ext i; exact hp i (Set.mem_univ i)
    rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0).nullMeasurableSet,
      volume_pi, Measure.pi_pi]
    simp
  have hvolQ : volume Q = volume K * volume K := by
    rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ hKmeas).nullMeasurableSet,
      volume_pi, Measure.pi_pi, Fin.prod_univ_two]
  have hpos : 0 < volume E_all := by
    rw [show E_all = Q \ {0} from rfl, measure_sdiff_null hvol0, hvolQ]
    exact ENNReal.mul_pos volume_fatCantor_pos.ne' volume_fatCantor_pos.ne'
  exact hpos.ne' hzero
