import OMAStatements.S_mo_281624
import Mathlib

/-!
# First-return probabilities need not be eventually nonincreasing

The increments are independent and identically distributed on the integers. They
have mean zero, and a positive probability of being zero gives period one.
Positive jumps come from a geometric mixture with very rapidly growing sizes.
The walk truncated below each jump size has strictly negative drift. Its
probability of a return at that size is exponentially small, while a walk
starting with the large jump has appreciable probability of a later first return.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace OMA.P_mo_281624

private def pathSum (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, w i

private def noReturn (w : ℕ → ℤ) : Prop :=
  ∀ j : ℕ, 0 < j → pathSum w j ≠ 0

private def pathShift {A : Type*} (n : ℕ) (w : ℕ → A) (i : ℕ) := w (n + i)

private lemma pathSum_shift (w : ℕ → ℤ) (n j : ℕ) :
    pathSum w (n + j) = pathSum w n + pathSum (pathShift n w) j := by
  simp [pathSum, pathShift, Finset.sum_range_add]

private lemma measurable_pathSum {A : Type*} [MeasurableSpace A]
    {f : A → ℤ} (hf : Measurable f) (n : ℕ) :
    Measurable (fun w : ℕ → A ↦ pathSum (fun i ↦ f (w i)) n) := by
  unfold pathSum
  fun_prop

private lemma measurable_noReturn {A : Type*} [MeasurableSpace A]
    {f : A → ℤ} (hf : Measurable f) (n : ℕ) :
    MeasurableSet {w : ℕ → A | noReturn (fun i ↦ f (w (n + i)))} := by
  have hsum (j : ℕ) : Measurable
      (fun w : ℕ → A ↦ pathSum (fun i ↦ f (w (n + i))) j) := by
    unfold pathSum
    fun_prop
  simp only [noReturn, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact (measurableSet_eq_fun (hsum j) measurable_const).compl

private noncomputable def lastCount (w : ℕ → ℤ) (n : ℕ) : ℝ := by
  classical
  exact ∑ i ∈ Finset.range n, if noReturn (pathShift i w) then 1 else 0

private lemma lastCount_bounds (w : ℕ → ℤ) (n : ℕ) :
    0 ≤ lastCount w n ∧ lastCount w n ≤ n := by
  classical
  unfold lastCount
  constructor
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
  · calc
      _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> norm_num
      _ = n := by simp

private lemma lastCount_le_interval (w : ℕ → ℤ) (n B : ℕ)
    (hB : ∀ i < n, |pathSum w i| ≤ (B : ℤ)) :
    lastCount w n ≤ 2 * (B : ℝ) + 1 := by
  classical
  let s := (Finset.range n).filter fun i ↦ noReturn (pathShift i w)
  have hs : lastCount w n = (s.card : ℝ) := by
    simp [lastCount, s]
  have hinj : Set.InjOn (pathSum w) (s : Set ℕ) := by
    intro i hi j hj h
    have hlt (a b : ℕ) (ha : a ∈ s) (hab : a < b)
        (heq : pathSum w a = pathSum w b) : False := by
      have hn := (Finset.mem_filter.mp ha).2 (b - a) (by omega)
      have hsum := pathSum_shift w a (b - a)
      rw [Nat.add_sub_of_le hab.le, ← heq] at hsum
      exact hn (by omega)
    rcases lt_trichotomy i j with hlt' | heq | hgt
    · exact (hlt i j hi hlt' h).elim
    · exact heq
    · exact (hlt j i hj hgt h.symm).elim
  have hcard := Finset.card_le_card_of_injOn (pathSum w)
    (s := s) (t := Finset.Icc (-(B : ℤ)) B)
    (fun i hi ↦ Finset.mem_Icc.mpr <| abs_le.mp <| hB i
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) hinj
  rw [Int.card_Icc] at hcard
  have hsize : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [hsize] at hcard
  rw [hs]
  exact_mod_cast hcard

private lemma lastCount_div_tendsto (w : ℕ → ℤ)
    (hw : Tendsto (fun n : ℕ ↦ (pathSum w n : ℝ) / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ lastCount w n / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hw ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hw (ε / 4) (by positivity)
  let B₀ := (Finset.range N).sup fun i ↦ (pathSum w i).natAbs
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 * (B₀ : ℝ) + 12) / ε)
  refine ⟨max (K + 1) (N + 1), fun n hn ↦ ?_⟩
  have hnK : K < n := by omega
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlarge : 4 * (B₀ : ℝ) + 12 < ε * (n : ℝ) := by
    have : (K : ℝ) < (n : ℝ) := by exact_mod_cast hnK
    have h := (div_lt_iff₀ hε).mp (hK.trans this)
    linarith
  let B := ⌈ε / 4 * (n : ℝ)⌉₊
  have hB (i : ℕ) (hi : i < n) : |pathSum w i| ≤ (B : ℤ) := by
    have hceil := Nat.le_ceil (ε / 4 * (n : ℝ))
    have hi' : |(pathSum w i : ℝ)| ≤ ε / 4 * (n : ℝ) := by
      by_cases hin : i < N
      · have hb : (pathSum w i).natAbs ≤ B₀ :=
          Finset.le_sup (f := fun j ↦ (pathSum w j).natAbs) (Finset.mem_range.mpr hin)
        have hr : |(pathSum w i : ℝ)| ≤ (B₀ : ℝ) := by
          exact_mod_cast (show |pathSum w i| ≤ (B₀ : ℤ) by simpa [Int.natCast_natAbs] using (Int.ofNat_le.mpr hb))
        linarith
      · by_cases hi0 : i = 0
        · simp [hi0, pathSum]
          positivity
        · have hipos : 0 < (i : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hi0)
          have hr := hN i (by omega)
          rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hipos, div_lt_iff₀ hipos] at hr
          have hiR : (i : ℝ) ≤ n := by exact_mod_cast hi.le
          exact hr.le.trans (mul_le_mul_of_nonneg_left hiR (by positivity))
    exact_mod_cast (hi'.trans hceil)
  have hcount := lastCount_le_interval w n B hB
  have hceil : (B : ℝ) < ε / 4 * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (lastCount_bounds w n).1 hnpos.le),
    div_lt_iff₀ hnpos]
  have hB₀ : (0 : ℝ) ≤ B₀ := by positivity
  linarith

private noncomputable def iid {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] : Measure (ℕ → A) :=
  Measure.infinitePi (fun _ : ℕ ↦ ν)

private lemma iid_shift {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] (n : ℕ) : MeasurePreserving (pathShift n) (iid ν) (iid ν) := by
  refine ⟨by unfold pathShift; fun_prop, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ ↦ ν) (f := fun i : ℕ ↦ n + i) (fun _ _ h ↦ Nat.add_left_cancel h)

private lemma iid_eval_map {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) [IsProbabilityMeasure ν] {f : A → B} (hf : Measurable f) (i : ℕ) :
    (iid ν).map (fun w ↦ f (w i)) = ν.map f := by
  calc
    _ = ((iid ν).map (fun w ↦ w i)).map f :=
      (Measure.map_map hf (measurable_pi_apply i)).symm
    _ = _ := by rw [iid, Measure.infinitePi_map_eval]

private lemma iid_eval_integral {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] {f : A → ℝ} (hf : Measurable f) (i : ℕ) :
    ∫ w, f (w i) ∂iid ν = ∫ x, f x ∂ν := by
  have hv := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  rw [iid, ← integral_map hv.measurable.aemeasurable hf.aestronglyMeasurable, hv.map_eq]

-- The proportion of times that are the last visit to their site tends to zero
-- by the strong law. Each time has the same probability of being a last visit.
private lemma iid_recurrent {A : Type*} [MeasurableSpace A] (ν : Measure A)
    [IsProbabilityMeasure ν] {f : A → ℤ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ (f x : ℝ)) ν) (hmean : ∫ x, (f x : ℝ) ∂ν = 0) :
    ∀ᵐ w ∂iid ν, ∃ᶠ n in atTop, pathSum (fun i ↦ f (w i)) n = 0 := by
  classical
  let μ := iid ν
  have : IsProbabilityMeasure μ := by unfold μ iid; infer_instance
  let X (i : ℕ) (w : ℕ → A) : ℝ := f (w i)
  have hcast : Measurable (fun x : ℤ ↦ (x : ℝ)) := Measurable.of_discrete
  have hr : Measurable (fun x ↦ (f x : ℝ)) := hcast.comp hf
  have hX : ∀ i, Measurable (X i) := fun i ↦ hr.comp (measurable_pi_apply i)
  have hind : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (fun _ ↦ hr)
  have hmap (i : ℕ) : μ.map (X i) = ν.map (fun x ↦ (f x : ℝ)) :=
    iid_eval_map ν hr i
  have hi₀ : Integrable (X 0) μ := by
    have hv := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0)
    exact hv.integrable_comp_of_integrable hi
  have hmean₀ : ∫ w, X 0 w ∂μ = 0 := (iid_eval_integral ν hr 0).trans hmean
  have hLLN := strong_law_ae X hi₀ (fun _ _ hij ↦ hind.indepFun hij)
    (fun i ↦ ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩)
  have hconv : ∀ᵐ w ∂μ, Tendsto
      (fun n : ℕ ↦ lastCount (fun i ↦ f (w i)) n / n) atTop (𝓝 0) := by
    filter_upwards [hLLN] with w hw
    apply lastCount_div_tendsto
    simpa [X, pathSum, div_eq_inv_mul, smul_eq_mul, Int.cast_sum, hmean₀] using hw
  let s (i : ℕ) := {w : ℕ → A | noReturn (fun j ↦ f (w (i + j)))}
  have hs (i : ℕ) : MeasurableSet (s i) := measurable_noReturn hf i
  have hstat (i : ℕ) : μ.real (s i) = μ.real (s 0) := by
    have hh : s i = pathShift i ⁻¹' s 0 := by ext w; simp [s, pathShift]
    rw [hh, measureReal_def, measureReal_def, (iid_shift ν i).measure_preimage (hs 0).nullMeasurableSet]
  let J (i : ℕ) := (s i).indicator (fun _ ↦ (1 : ℝ))
  have hJ (i : ℕ) : Measurable (J i) := measurable_const.indicator (hs i)
  have hJI (i : ℕ) : Integrable (J i) μ := (integrable_const _).indicator (hs i)
  have hJ_eq (i : ℕ) : ∫ w, J i w ∂μ = μ.real (s 0) := by
    rw [← hstat i]
    simp [J, integral_indicator (hs i), integral_const]
  have hF (n : ℕ) (w : ℕ → A) :
      lastCount (fun i ↦ f (w i)) n / n = (∑ i ∈ Finset.range n, J i w) / n := by
    rfl
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n w ↦ lastCount (fun i ↦ f (w i)) n / n) (f := fun _ ↦ 0)
    (fun _ ↦ 1)
    (fun n ↦ by
      simp only [hF]
      exact ((Finset.measurable_sum _ fun i _ ↦ hJ i).div_const _).aestronglyMeasurable)
    (integrable_const _)
    (fun n ↦ ae_of_all _ fun w ↦ by
      obtain ⟨ha, hb⟩ := lastCount_bounds (fun i ↦ f (w i)) n
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg ha (Nat.cast_nonneg n))]
      by_cases hn : n = 0
      · simp [hn]
      · exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr (by simpa using hb))
    hconv
  have heq : (fun n : ℕ ↦ ∫ w, lastCount (fun i ↦ f (w i)) n / n ∂μ)
      =ᶠ[atTop] fun _ ↦ μ.real (s 0) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [hF, integral_div, integral_finsetSum _ (fun i _ ↦ hJI i), hJ_eq,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hn']
  have hz : μ.real (s 0) = 0 := by simpa using hlim.congr' heq
  have hnull (i : ℕ) : μ (s i) = 0 :=
    (measureReal_eq_zero_iff (by finiteness)).mp ((hstat i).trans hz)
  have hall : ∀ᵐ w ∂μ, ∀ i, w ∉ s i := ae_all_iff.mpr fun i ↦ by
    rw [ae_iff]; simpa using hnull i
  filter_upwards [hall] with w hw
  rw [frequently_atTop]
  intro N
  by_contra! hn
  let u := fun i ↦ f (w i)
  let t := (Finset.range N).filter fun i ↦ pathSum u i = 0
  have hN : 0 < N := by
    by_contra! h; exact hn 0 (by omega) (by simp [pathSum])
  have ht : t.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, by simp [pathSum]⟩⟩
  let i := t.max' ht
  have hi₀ := (Finset.mem_filter.mp (t.max'_mem ht)).2
  apply hw i
  change noReturn (pathShift i u)
  intro j hj h
  have hij : pathSum u (i + j) = 0 := by rw [pathSum_shift, hi₀, h, add_zero]
  have hlt : i + j < N := by by_contra! h; exact hn _ h hij
  have hmem : i + j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hij⟩
  have := t.le_max' _ hmem
  omega


open Set

private noncomputable def selector : unitInterval := ⟨1 / 32, by norm_num⟩

private noncomputable def coin : Measure ℝ := volume.restrict (Ico 0 1)

private instance : IsProbabilityMeasure coin := by
  constructor
  simp [coin, Real.volume_Ico]

private noncomputable def sourceLaw : Measure (ℕ × ℝ) :=
  (geometricMeasure selector).prod coin

private instance : IsProbabilityMeasure sourceLaw := by
  unfold sourceLaw
  infer_instance

private lemma coin_band {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    coin.real (Ico a b) = b - a := by
  have hs : Ico a b ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦ ⟨ha.trans hx.1, hx.2.trans_le hb⟩
  rw [measureReal_def, coin, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.mpr hs, ← measureReal_def, Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr hab)]

private def negBand : Set ℝ := Ico 0 (1 / 4)
private def zeroBand : Set ℝ := Ico (1 / 4) (1 / 2)
private noncomputable def posBand (m : ℕ) : Set ℝ :=
  Ico (1 / 2) (1 / 2 + 1 / (4 * (m : ℝ)))

private lemma posBand_inside (m : ℕ) : 1 / 2 + 1 / (4 * (m : ℝ)) ≤ 1 := by
  by_cases h : m = 0
  · norm_num [h]
  · have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hp : 0 < 4 * (m : ℝ) := by positivity
    have hh : (1 : ℝ) / (4 * m) ≤ 1 / 4 := (div_le_div_iff₀ hp (by norm_num)).mpr (by linarith)
    linarith

private lemma coin_posBand (m : ℕ) : coin.real (posBand m) = 1 / (4 * (m : ℝ)) := by
  unfold posBand
  rw [coin_band (by norm_num) (le_add_of_nonneg_right (by positivity)) (posBand_inside m)]
  ring

-- The negative band contributes mean -1/4. In each component of the
-- geometric mixture, a positive jump of size m contributes mean 1/4.
private noncomputable def step (M : ℕ → ℕ) (x : ℕ × ℝ) : ℤ := by
  classical
  exact (if x.2 ∈ posBand (M x.1) then (M x.1 : ℤ) else 0) -
    (if x.2 ∈ negBand then 1 else 0)

private lemma measurable_step (M : ℕ → ℕ) : Measurable (step M) := by
  unfold step
  have hM : Measurable (fun j : ℕ ↦ (M j : ℤ)) := Measurable.of_discrete
  have hbound : Measurable (fun x : ℕ × ℝ ↦ (1 / 2 + 1 / (4 * (M x.1 : ℝ)) : ℝ)) :=
    (Measurable.of_discrete (f := fun j : ℕ ↦ (1 / 2 + 1 / (4 * (M j : ℝ)) : ℝ))).comp measurable_fst
  apply Measurable.sub
  · refine (hM.comp measurable_fst).ite ?_ measurable_const
    have hs1 : MeasurableSet {x : ℕ × ℝ | (1 / 2 : ℝ) ≤ x.2} :=
      measurableSet_le measurable_const measurable_snd
    have hs2 := measurableSet_lt measurable_snd hbound
    exact hs1.inter hs2
  · exact measurable_const.ite (measurable_snd measurableSet_Ico) measurable_const

private lemma step_bounds (M : ℕ → ℕ) (x : ℕ × ℝ) :
    -1 ≤ step M x ∧ step M x ≤ M x.1 := by
  classical
  unfold step
  split_ifs <;> omega

private lemma step_on_pos (M : ℕ → ℕ) (x : ℕ × ℝ) (hx : x.2 ∈ posBand (M x.1)) :
    step M x = M x.1 := by
  classical
  have hno : x.2 ∉ negBand := fun h ↦ by
    have := hx.1
    have := h.2
    norm_num at *
    linarith
  simp [step, hx, hno]

private lemma step_on_zero (M : ℕ → ℕ) (x : ℕ × ℝ) (hx : x.2 ∈ zeroBand) :
    step M x = 0 := by
  have hneg : x.2 ∉ negBand := fun h ↦ (not_lt_of_ge hx.1) h.2
  have hpos : x.2 ∉ posBand (M x.1) := fun h ↦ (not_lt_of_ge h.1) hx.2
  simp [step, hpos, hneg]

private noncomputable def positivePart (m : ℕ) : ℝ → ℝ :=
  (posBand m).indicator (fun _ ↦ (m : ℝ))

private noncomputable def negativePart : ℝ → ℝ := negBand.indicator (fun _ ↦ 1)

private lemma positivePart_integrable (m : ℕ) : Integrable (positivePart m) coin :=
  (integrable_const _).indicator measurableSet_Ico

private lemma negativePart_integrable : Integrable negativePart coin :=
  (integrable_const _).indicator measurableSet_Ico

private lemma positivePart_integral (m : ℕ) :
    ∫ u, positivePart m u ∂coin = if m = 0 then 0 else 1 / 4 := by
  unfold positivePart
  rw [integral_indicator_const _ (show MeasurableSet (posBand m) from measurableSet_Ico),
    coin_posBand, smul_eq_mul]
  by_cases hm : m = 0
  · simp [hm]
  · rw [if_neg hm]
    have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    field_simp

private lemma negativePart_integral : ∫ u, negativePart u ∂coin = 1 / 4 := by
  unfold negativePart
  rw [integral_indicator_const _ (show MeasurableSet negBand from measurableSet_Ico),
    smul_eq_mul, mul_one]
  unfold negBand
  rw [coin_band (by norm_num) (by norm_num) (by norm_num)]
  ring

private lemma step_real (M : ℕ → ℕ) (j : ℕ) (u : ℝ) :
    (step M (j, u) : ℝ) = positivePart (M j) u - negativePart u := by
  classical
  by_cases hp : u ∈ posBand (M j) <;> by_cases hn : u ∈ negBand <;>
    simp [step, positivePart, negativePart, hp, hn, Int.cast_sub]

private lemma step_integrable (M : ℕ → ℕ) :
    Integrable (fun x ↦ (step M x : ℝ)) sourceLaw := by
  have hcast : Measurable (fun x : ℤ ↦ (x : ℝ)) := Measurable.of_discrete
  have hm : AEStronglyMeasurable (fun x ↦ (step M x : ℝ)) sourceLaw :=
    (hcast.comp (measurable_step M)).aestronglyMeasurable
  unfold sourceLaw at hm ⊢
  refine (integrable_prod_iff hm).2 ⟨ae_of_all _ fun j ↦ ?_, ?_⟩
  · simp_rw [step_real]
    exact (positivePart_integrable _).sub negativePart_integrable
  · apply (integrable_const (1 / 2 : ℝ)).mono' hm.norm.integral_prod_right'
    refine ae_of_all _ fun j ↦ ?_
    have hi := (positivePart_integrable (M j)).add negativePart_integrable
    have hle (u : ℝ) : ‖(step M (j, u) : ℝ)‖ ≤ positivePart (M j) u + negativePart u := by
      rw [step_real]
      have hp : 0 ≤ positivePart (M j) u := by
        classical
        unfold positivePart
        simp only [Set.indicator]
        split_ifs <;> positivity
      have hn : 0 ≤ negativePart u := by
        classical
        unfold negativePart
        simp only [Set.indicator]
        split_ifs <;> positivity
      exact (norm_sub_le _ _).trans_eq (by rw [Real.norm_eq_abs, abs_of_nonneg hp,
        Real.norm_eq_abs, abs_of_nonneg hn])
    have hn : 0 ≤ ∫ u, ‖(step M (j, u) : ℝ)‖ ∂coin := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    calc
      _ ≤ ∫ u, positivePart (M j) u + negativePart u ∂coin :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hi (ae_of_all _ hle)
      _ ≤ 1 / 2 := by
        rw [integral_add (positivePart_integrable _) negativePart_integrable,
          positivePart_integral, negativePart_integral]
        split_ifs <;> norm_num

private lemma step_integral (M : ℕ → ℕ) :
    ∫ x, (step M x : ℝ) ∂sourceLaw =
      ∫ j, (if M j = 0 then -(1 / 4 : ℝ) else 0) ∂geometricMeasure selector := by
  rw [sourceLaw, integral_prod _ (step_integrable M)]
  apply integral_congr_ae
  refine ae_of_all _ fun j ↦ ?_
  simp_rw [step_real]
  rw [integral_sub (positivePart_integrable _) negativePart_integrable,
    positivePart_integral, negativePart_integral]
  split_ifs <;> ring

private lemma step_mean_zero (M : ℕ → ℕ) (hM : ∀ i, 0 < M i) :
    ∫ x, (step M x : ℝ) ∂sourceLaw = 0 := by
  simp [step_integral, fun i ↦ Nat.ne_of_gt (hM i)]

private def truncate (M : ℕ → ℕ) (j : ℕ) (i : ℕ) : ℕ :=
  if i < j then M i else 0

private noncomputable def drift (j : ℕ) : ℝ := (1 / 4) * (31 / 32 : ℝ) ^ j

private lemma drift_pos (j : ℕ) : 0 < drift j := by unfold drift; positivity

private lemma drift_le (j : ℕ) : drift j ≤ 1 / 4 := by
  unfold drift
  have h : (31 / 32 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma step_mean_truncate (M : ℕ → ℕ) (j : ℕ) (hM : ∀ i < j, 0 < M i) :
    ∫ x, (step (truncate M j) x : ℝ) ∂sourceLaw = -drift j := by
  have hs : selector ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [selector] at this
  rw [step_integral, integral_geometricMeasure hs]
  have heq (i : ℕ) :
      ((1 - (selector : ℝ)) ^ i * (selector : ℝ)) •
        (if truncate M j i = 0 then -(1 / 4 : ℝ) else 0) =
      if i < j then 0 else ((31 / 32 : ℝ) ^ i * (1 / 32)) * (-(1 / 4)) := by
    have hsel : 1 - (selector : ℝ) = 31 / 32 := by norm_num [selector]
    rw [hsel]
    by_cases hi : i < j
    · simp [truncate, hi, (hM i hi).ne']
    · simp [truncate, hi, selector, smul_eq_mul]
  simp_rw [heq]
  let f (i : ℕ) : ℝ := if i < j then 0 else ((31 / 32 : ℝ) ^ i * (1 / 32)) * (-(1 / 4))
  have hf : Summable f := by
    apply Summable.of_norm_bounded (g := fun i ↦ (31 / 32 : ℝ) ^ i)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    intro i
    classical
    have h : 0 ≤ (31 / 32 : ℝ) ^ i := by positivity
    by_cases hi : i < j
    · simpa [f, hi] using h
    · simp [f, hi]
      linarith
  change ∑' i, f i = _
  rw [← hf.sum_add_tsum_nat_add j]
  have hsum : ∑ i ∈ Finset.range j, f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ if_pos (Finset.mem_range.mp hi)
  rw [hsum, zero_add]
  simp only [f, Nat.not_lt.mpr (Nat.le_add_left _ _), if_false, pow_add, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  unfold drift
  ring


private noncomputable def walkLaw : Measure (ℕ → ℕ × ℝ) := iid sourceLaw

private instance : IsProbabilityMeasure walkLaw := by
  unfold walkLaw iid
  infer_instance

private noncomputable def rate (j B : ℕ) : ℝ := drift j ^ 2 / (2 * ((B : ℝ) + 1) ^ 2)

private lemma rate_pos (j B : ℕ) : 0 < rate j B := by
  unfold rate
  have := drift_pos j
  positivity

private def priorBound (M : ℕ → ℕ) (j : ℕ) : ℕ := (Finset.range j).sup M

private lemma truncate_le_bound (M : ℕ → ℕ) (j i : ℕ) :
    truncate M j i ≤ priorBound M j := by
  unfold truncate
  split_ifs with hi
  · exact Finset.le_sup (f := M) (Finset.mem_range.mpr hi)
  · exact Nat.zero_le _

private lemma bounded_walk_tail (M : ℕ → ℕ) (j start n : ℕ)
    (hM : ∀ i < j, 0 < M i) (hn : 0 < n) :
    walkLaw.real {w | -(drift j * (n : ℝ) / 2) ≤
      (pathSum (fun i ↦ step (truncate M j) (w (start + i))) n : ℝ)} ≤
      Real.exp (-rate j (priorBound M j) * n) := by
  let B := priorBound M j
  let f (x : ℕ × ℝ) : ℝ := step (truncate M j) x
  let Y (i : ℕ) (w : ℕ → ℕ × ℝ) : ℝ := f (w (start + i))
  let Z (i : ℕ) (w : ℕ → ℕ × ℝ) : ℝ := Y i w + drift j
  let c : ℝ≥0 := (‖(B : ℝ) - (-1)‖₊ / 2) ^ 2
  have hf : Measurable f := (Measurable.of_discrete (f := fun z : ℤ ↦ (z : ℝ))).comp
    (measurable_step _)
  have hy (i : ℕ) : Measurable (Y i) := hf.comp (measurable_pi_apply _)
  have hz : iIndepFun Z walkLaw := by
    have h : iIndepFun (fun (i : ℕ) w ↦ f (w i) + drift j) walkLaw :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ sourceLaw) (fun _ ↦ hf.add_const _)
    exact h.precomp (g := fun i : ℕ ↦ start + i) fun _ _ h ↦ Nat.add_left_cancel h
  have hsub (i : ℕ) : HasSubgaussianMGF (Z i) c walkLaw := by
    have hmean : ∫ w, Y i w ∂walkLaw = -drift j :=
      (iid_eval_integral sourceLaw hf (start + i)).trans (step_mean_truncate M j hM)
    have hb : ∀ᵐ w ∂walkLaw, Y i w ∈ Icc (-1) (B : ℝ) := ae_of_all _ fun w ↦ by
      obtain ⟨ha, hb⟩ := step_bounds (truncate M j) (w (start + i))
      have h := truncate_le_bound M j (w (start + i)).1
      refine ⟨?_, ?_⟩
      · change (-1 : ℝ) ≤ (step (truncate M j) (w (start + i)) : ℝ)
        exact_mod_cast ha
      · change (step (truncate M j) (w (start + i)) : ℝ) ≤ (priorBound M j : ℝ)
        exact_mod_cast (hb.trans (Int.ofNat_le.mpr h))
    simpa only [hmean, sub_neg_eq_add, Z, c] using hasSubgaussianMGF_of_mem_Icc (hy i).aemeasurable hb
  have he := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hz
    (fun i (_ : i < n) ↦ hsub i) (ε := drift j * (n : ℝ) / 2)
    (by have := drift_pos j; positivity)
  have hset : {w | -(drift j * (n : ℝ) / 2) ≤
      (pathSum (fun i ↦ step (truncate M j) (w (start + i))) n : ℝ)} =
      {w | drift j * (n : ℝ) / 2 ≤ ∑ i ∈ Finset.range n, Z i w} := by
    ext w
    simp only [Set.mem_ofPred_eq, Z, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, pathSum, Int.cast_sum, Y, f]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine he.trans_eq ?_
  congr 1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hB : 0 < (B : ℝ) + 1 := by positivity
  have hc : (c : ℝ) = (((B : ℝ) + 1) / 2) ^ 2 := by
    simp [c, NNReal.coe_div, Real.norm_eq_abs, sub_neg_eq_add, abs_of_pos hB]
  rw [hc]
  change -(drift j * (n : ℝ) / 2) ^ 2 / (2 * n * (((B : ℝ) + 1) / 2) ^ 2) =
    -(drift j ^ 2 / (2 * ((B : ℝ) + 1) ^ 2)) * n
  field_simp

private noncomputable def scale (j : ℕ) : ℕ := ⌈2 / drift j⌉₊

private lemma scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  exact Nat.ceil_pos.mpr (div_pos (by norm_num) (drift_pos j))

private lemma scale_lower (j : ℕ) : 2 ≤ (scale j : ℝ) * drift j :=
  (div_le_iff₀ (drift_pos j)).mp (Nat.le_ceil _)

private lemma scale_upper (j : ℕ) : (scale j : ℝ) * drift j ≤ 3 := by
  have hd := drift_pos j
  have h := Nat.ceil_lt_add_one (show 0 ≤ 2 / drift j by positivity)
  change (scale j : ℝ) < 2 / drift j + 1 at h
  have h' := (mul_lt_mul_of_pos_right h hd)
  have he : (2 / drift j + 1) * drift j = 2 + drift j := by field_simp
  rw [he] at h'
  linarith [drift_le j]

private lemma scale_mono : Monotone scale := by
  intro i j hij
  apply Nat.ceil_mono
  have hd : drift j ≤ drift i := by
    unfold drift
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [show j = i + (j - i) by omega, pow_add]
    have h : (31 / 32 : ℝ) ^ (j - i) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa using mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 31 / 32) i)
  exact div_le_div_of_nonneg_left (by norm_num) (drift_pos j) hd

private lemma exists_jump (j B : ℕ) : ∃ m : ℕ,
    32 * scale j * (B + 1) ≤ m ∧
      Real.exp (-rate j B * m) * (m : ℝ) ^ 2 < drift j ^ 2 / 512 := by
  let r := rate j B
  have hr : 0 < r := rate_pos j B
  have hat : Tendsto (fun m : ℕ ↦ r * (m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hr
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hat).div_const (r ^ 2)
  have heq (m : ℕ) :
      (r * (m : ℝ)) ^ 2 * Real.exp (-(r * m)) / r ^ 2 =
        Real.exp (-r * m) * (m : ℝ) ^ 2 := by
    rw [← neg_mul]
    field_simp
  have hlim : Tendsto
      (fun m : ℕ ↦ Real.exp (-r * m) * (m : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div, heq] using ht
  have hsmall : ∀ᶠ m : ℕ in atTop, Real.exp (-r * m) * (m : ℝ) ^ 2 < drift j ^ 2 / 512 :=
    hlim.eventually (gt_mem_nhds (by have := drift_pos j; positivity))
  exact ((eventually_ge_atTop (32 * scale j * (B + 1))).and hsmall).exists

-- Choose each new jump large enough for concentration of the previous
-- components and small enough probability of interference in earlier windows.
private noncomputable def jump (j : ℕ) : ℕ :=
  let B := (Finset.range j).sup (fun i ↦ if _h : i < j then jump i else 0)
  (exists_jump j B).choose
termination_by j

private lemma jump_spec (j : ℕ) :
    32 * scale j * (priorBound jump j + 1) ≤ jump j ∧
      Real.exp (-rate j (priorBound jump j) * jump j) * (jump j : ℝ) ^ 2 < drift j ^ 2 / 512 := by
  let B := (Finset.range j).sup (fun i ↦ if _h : i < j then jump i else 0)
  have heq : B = priorBound jump j := by
    unfold B priorBound
    apply Finset.sup_congr rfl
    intro i hi
    exact dif_pos (Finset.mem_range.mp hi)
  rw [jump]
  change 32 * scale j * (priorBound jump j + 1) ≤ (exists_jump j B).choose ∧
      Real.exp (-rate j (priorBound jump j) * (exists_jump j B).choose) *
        ((exists_jump j B).choose : ℝ) ^ 2 < drift j ^ 2 / 512
  simpa only [heq] using (exists_jump j B).choose_spec

private lemma jump_pos (j : ℕ) : 0 < jump j :=
  (by have := scale_pos j; positivity : 0 < 32 * scale j * (priorBound jump j + 1)).trans_le
    (jump_spec j).1

private lemma jump_large {j k : ℕ} (hjk : j < k) :
    32 * (scale j * jump j) ≤ jump k := by
  have hb : jump j ≤ priorBound jump k := Finset.le_sup (f := jump) (Finset.mem_range.mpr hjk)
  calc
    _ = 32 * scale j * jump j := by ring
    _ ≤ 32 * scale k * (priorBound jump k + 1) := by
      gcongr
      · exact scale_mono hjk.le
      · exact hb.trans (Nat.le_succ _)
    _ ≤ _ := (jump_spec k).1

private lemma jump_strict : StrictMono jump := by
  intro j k hjk
  have hs : 1 ≤ scale j := scale_pos j
  have h : jump j ≤ scale j * jump j := by
    simpa using Nat.mul_le_mul_right (jump j) hs
  calc
    jump j < 32 * jump j := by have := jump_pos j; omega
    _ ≤ 32 * (scale j * jump j) := Nat.mul_le_mul_left 32 h
    _ ≤ jump k := jump_large hjk


private noncomputable def increments (w : ℕ → ℕ × ℝ) (i : ℕ) : ℤ := step jump (w i)

private def firstReturn (n : ℕ) : Set (ℕ → ℕ × ℝ) :=
  {w | pathSum (increments w) n = 0 ∧
    ∀ i, 1 ≤ i → i < n → pathSum (increments w) i ≠ 0}

private noncomputable def firstJump (j : ℕ) : Set (ℕ × ℝ) := {j} ×ˢ posBand (jump j)

private lemma measurable_firstJump (j : ℕ) : MeasurableSet (firstJump j) :=
  (measurableSet_singleton j).prod measurableSet_Ico

private lemma measure_firstJump (j : ℕ) :
    sourceLaw.real (firstJump j) = drift j / (32 * (jump j : ℝ)) := by
  have hs : selector ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    norm_num [selector] at this
  rw [firstJump, sourceLaw, measureReal_prod_prod, geometricMeasure_real_singleton hs,
    coin_posBand, drift]
  have hsel : (1 - (selector : ℝ)) = 31 / 32 := by norm_num [selector]
  rw [hsel]
  change (31 / 32 : ℝ) ^ j * (1 / 32) * (1 / (4 * (jump j : ℝ))) =
    1 / 4 * (31 / 32 : ℝ) ^ j / (32 * (jump j : ℝ))
  field_simp

private def changed (j : ℕ) : Set (ℕ × ℝ) :=
  {x | step jump x ≠ step (truncate jump j) x}

private lemma measurable_changed (j : ℕ) : MeasurableSet (changed j) :=
  (measurableSet_eq_fun (measurable_step _) (measurable_step _)).compl

private lemma changed_spec {j : ℕ} {x : ℕ × ℝ} (hx : x ∈ changed j) :
    j ≤ x.1 ∧ x.2 ∈ posBand (jump x.1) := by
  classical
  change step jump x ≠ step (truncate jump j) x at hx
  by_contra! h
  by_cases hlt : x.1 < j
  · exact hx (by simp [step, truncate, hlt])
  · have hp := h (by omega)
    apply hx
    have hempty : posBand 0 = ∅ := by
      simp [posBand, Set.Ico_eq_empty]
    simp [step, truncate, hlt, hp, hempty]

private lemma measure_changed (j : ℕ) :
    sourceLaw.real (changed j) ≤ drift j / (32 * (jump j : ℝ)) + 1 / (4 * (jump (j + 1) : ℝ)) := by
  let t : Set (ℕ × ℝ) := univ ×ˢ posBand (jump (j + 1))
  have hsub : changed j ⊆ firstJump j ∪ t := by
    intro x hx
    obtain ⟨hidx, hpos⟩ := changed_spec hx
    by_cases h : x.1 = j
    · exact Or.inl ⟨h, by simpa only [h] using hpos⟩
    · right
      refine ⟨Set.mem_univ _, hpos.1, hpos.2.trans_le ?_⟩
      have hmono : jump (j + 1) ≤ jump x.1 := jump_strict.monotone (by omega)
      have hc : (jump (j + 1) : ℝ) ≤ jump x.1 := by exact_mod_cast hmono
      unfold posBand at hpos
      apply add_le_add_right
      exact div_le_div_of_nonneg_left (by norm_num)
        (by have := jump_pos (j + 1); positivity) (by gcongr)
  calc
    _ ≤ sourceLaw.real (firstJump j ∪ t) := measureReal_mono hsub
    _ ≤ sourceLaw.real (firstJump j) + sourceLaw.real t := measureReal_union_le _ _
    _ = _ := by
      change sourceLaw.real (firstJump j) + sourceLaw.real (univ ×ˢ posBand (jump (j + 1))) = _
      rw [measure_firstJump, sourceLaw, measureReal_prod_prod, probReal_univ, one_mul, coin_posBand]

private lemma walk_coord_measure (s : Set (ℕ × ℝ)) (hs : MeasurableSet s) (i : ℕ) :
    walkLaw.real {w | w i ∈ s} = sourceLaw.real s := by
  have hev := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ sourceLaw) i
  change (walkLaw (Function.eval i ⁻¹' s)).toReal = (sourceLaw s).toReal
  exact congrArg ENNReal.toReal (hev.measure_preimage hs.nullMeasurableSet)

private lemma step_le_length_of_return (u : ℕ → ℤ) (n i : ℕ) (hi : i < n)
    (hmin : ∀ k, -1 ≤ u k) (hret : pathSum u n = 0) : u i + 1 ≤ (n : ℤ) := by
  have h := Finset.single_le_sum
    (f := fun k ↦ u k + 1) (fun k _ ↦ by linarith [hmin k])
    (Finset.mem_range.mpr hi)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← pathSum, hret, zero_add] at h
  exact h

-- A jump of size at least m cannot be canceled in m steps because all
-- negative steps are at least -1.
private lemma firstReturn_small (j : ℕ) :
    walkLaw.real (firstReturn (jump j)) ≤ Real.exp (-rate j (priorBound jump j) * jump j) := by
  refine (measureReal_mono ?_).trans (bounded_walk_tail jump j 0 (jump j)
    (fun i _ ↦ jump_pos i) (jump_pos j))
  intro w hw
  have hret : pathSum (increments w) (jump j) = 0 := hw.1
  have hagree (i : ℕ) (hi : i ∈ Finset.range (jump j)) :
      step (truncate jump j) (w (0 + i)) = increments w i := by
    rw [Nat.zero_add]
    by_contra h
    obtain ⟨hidx, hpos⟩ := changed_spec (x := w i) (j := j) (fun hh ↦ h hh.symm)
    have hwstep : increments w i = jump (w i).1 := step_on_pos jump (w i) hpos
    have hl := step_le_length_of_return (increments w) (jump j) i (Finset.mem_range.mp hi)
      (fun k ↦ (step_bounds jump (w k)).1) hret
    have hjle := jump_strict.monotone hidx
    rw [hwstep] at hl
    omega
  have hsum : pathSum (fun i ↦ step (truncate jump j) (w (0 + i))) (jump j) = 0 := by
    unfold pathSum at hret ⊢
    rwa [Finset.sum_congr rfl hagree]
  change -(drift j * (jump j : ℝ) / 2) ≤ _
  rw [hsum, Int.cast_zero, neg_nonpos]
  have := drift_pos j
  positivity

private def goodTail (j n : ℕ) : Set (ℕ → ℕ × ℝ) :=
  {w | (∀ i < n, w i ∉ changed j) ∧
    pathSum (fun i ↦ step (truncate jump j) (w i)) n ≤ -(jump j : ℤ)}

private lemma measurable_goodTail (j n : ℕ) : MeasurableSet (goodTail j n) := by
  change MeasurableSet ({w : ℕ → ℕ × ℝ | ∀ i < n, w i ∉ changed j} ∩
    {w | pathSum (fun i ↦ step (truncate jump j) (w i)) n ≤ -(jump j : ℤ)})
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun (_ : i < n) ↦ ?_
    change MeasurableSet ((fun w : ℕ → ℕ × ℝ ↦ w i) ⁻¹' (changed j)ᶜ)
    exact (measurable_pi_apply i) (measurable_changed j).compl
  · exact measurableSet_le (measurable_pathSum (measurable_step _) n) measurable_const

private lemma measurable_coordinate (i : ℕ) :
    Measurable (fun w : ℕ → ℕ × ℝ ↦ w i) := measurable_pi_apply i

private lemma iid_head_tail_event (a : Set (ℕ × ℝ)) (ha : MeasurableSet a) (j n : ℕ) :
    walkLaw.real {w | w 0 ∈ a ∧ pathShift 1 w ∈ goodTail j n} =
      sourceLaw.real a * walkLaw.real (goodTail j n) := by
  classical
  let s : Finset ℕ := {0}
  let t : Finset ℕ := Finset.Icc 1 n
  let f (u : s → ℕ × ℝ) := u ⟨0, by simp [s]⟩
  let g (u : t → ℕ × ℝ) : ℕ → ℕ × ℝ :=
    fun i ↦ if h : i < n then u ⟨1 + i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ else (0, 0)
  have hst : Disjoint s t := by simp [s, t]
  have hi : iIndepFun (fun i (w : ℕ → ℕ × ℝ) ↦ w i) walkLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ sourceLaw) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hh₀ := hi.indepFun_finset s t hst measurable_coordinate
  have hf : Measurable f := measurable_pi_apply _
  have hg : Measurable g := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    unfold g
    split_ifs
    · exact measurable_pi_apply _
    · exact measurable_const
  have hh := hh₀.comp hf hg
  let G (w : ℕ → ℕ × ℝ) := g (fun i ↦ w i.1)
  have hGG (w : ℕ → ℕ × ℝ) :
      G w ∈ goodTail j n ↔ pathShift 1 w ∈ goodTail j n := by
    have hpoint (i : ℕ) (hi : i < n) : G w i = pathShift 1 w i := by simp [G, g, hi, pathShift]
    have hsum : pathSum (fun i ↦ step (truncate jump j) (G w i)) n =
        pathSum (fun i ↦ step (truncate jump j) (pathShift 1 w i)) n := by
      unfold pathSum
      exact Finset.sum_congr rfl fun i hi ↦ congrArg (step _) (hpoint i (Finset.mem_range.mp hi))
    change ((∀ i < n, G w i ∉ changed j) ∧ _) ↔
      ((∀ i < n, pathShift 1 w i ∉ changed j) ∧ _)
    rw [hsum]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h i hi
      simpa only [hpoint i hi] using h i hi
    · intro h i hi
      rw [hpoint i hi]
      exact h i hi
  have hh' : IndepFun (fun w : ℕ → ℕ × ℝ ↦ w 0) G walkLaw := hh
  let b := goodTail j n
  have hb : MeasurableSet b := measurable_goodTail j n
  have he := hh'.measure_inter_preimage_eq_mul a b ha hb
  have heq : G ⁻¹' b = pathShift 1 ⁻¹' b := Set.ext hGG
  have htail : walkLaw (pathShift 1 ⁻¹' b) = walkLaw b :=
    (iid_shift sourceLaw 1).measure_preimage hb.nullMeasurableSet
  have hhead : walkLaw ((fun w ↦ w 0) ⁻¹' a) = sourceLaw a :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ sourceLaw) 0).measure_preimage
      ha.nullMeasurableSet
  rw [heq, htail, hhead] at he
  change walkLaw.real (((fun w : ℕ → ℕ × ℝ ↦ w 0) ⁻¹' a) ∩ pathShift 1 ⁻¹' b) =
    sourceLaw.real a * walkLaw.real b
  simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal he


private noncomputable def horizon (j : ℕ) := scale j * jump j

private lemma horizon_ge (j : ℕ) : jump j ≤ horizon j := by
  unfold horizon
  simpa using Nat.mul_le_mul_right (jump j) (scale_pos j)

private lemma horizon_pos (j : ℕ) : 0 < horizon j := (jump_pos j).trans_le (horizon_ge j)

private lemma horizon_mul_bounds (j : ℕ) :
    2 * (jump j : ℝ) ≤ (horizon j : ℝ) * drift j ∧
      (horizon j : ℝ) * drift j ≤ 3 * (jump j : ℝ) := by
  have hm : 0 ≤ (jump j : ℝ) := by positivity
  unfold horizon
  rw [Nat.cast_mul, mul_right_comm]
  exact ⟨mul_le_mul_of_nonneg_right (scale_lower j) hm,
    mul_le_mul_of_nonneg_right (scale_upper j) hm⟩

-- After the initial jump there is substantial probability that no new large
-- jump occurs before the truncated running sum has descended far enough.
private lemma goodTail_prob (j : ℕ) : 1 / 2 ≤ walkLaw.real (goodTail j (horizon j)) := by
  let m := jump j
  let n := horizon j
  let d := drift j
  have hm : 0 < (m : ℝ) := by exact_mod_cast jump_pos j
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast jump_pos j
  have hn : 0 < (n : ℝ) := by exact_mod_cast horizon_pos j
  have hd : 0 < d := drift_pos j
  have hd1 : d ≤ 1 := (drift_le j).trans (by norm_num)
  let big := ⋃ i ∈ Finset.range n, {w : ℕ → ℕ × ℝ | w i ∈ changed j}
  let high := {w : ℕ → ℕ × ℝ | -(d * (n : ℝ) / 2) ≤
    (pathSum (fun i ↦ step (truncate jump j) (w (0 + i))) n : ℝ)}
  have hbad : (goodTail j n)ᶜ ⊆ big ∪ high := by
    intro w hw
    by_cases hs : ∃ i < n, w i ∈ changed j
    · obtain ⟨i, hi, hwi⟩ := hs
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hi, hwi⟩⟩)
    · right
      have hnormal : ∀ i < n, w i ∉ changed j := by push Not at hs; exact hs
      have hlt : -(m : ℤ) < pathSum (fun i ↦ step (truncate jump j) (w i)) n := by
        by_contra! h
        exact hw ⟨hnormal, h⟩
      have hlt' : -(m : ℝ) < (pathSum (fun i ↦ step (truncate jump j) (w i)) n : ℝ) := by
        exact_mod_cast hlt
      have hscale := (horizon_mul_bounds j).1
      change -(d * (n : ℝ) / 2) ≤ _
      simp only [Nat.zero_add]
      exact le_trans (by change 2 * (m : ℝ) ≤ (n : ℝ) * d at hscale; nlinarith)
        hlt'.le
  have hbig : walkLaw.real big ≤ 1 / 4 := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, walkLaw.real {w : ℕ → ℕ × ℝ | w i ∈ changed j} :=
        measureReal_biUnion_finset_le _ _
      _ = (n : ℝ) * sourceLaw.real (changed j) := by
        simp only [walk_coord_measure _ (measurable_changed j), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
      _ ≤ (n : ℝ) * (d / (32 * (m : ℝ)) + 1 / (4 * (jump (j + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_left (measure_changed j) hn.le
      _ ≤ 1 / 4 := by
        have hscale : (n : ℝ) * d ≤ 3 * (m : ℝ) := (horizon_mul_bounds j).2
        have hnext : 32 * (n : ℝ) ≤ (jump (j + 1) : ℝ) := by
          exact_mod_cast (jump_large (Nat.lt_succ_self j))
        have h₁ : (n : ℝ) * (d / (32 * (m : ℝ))) ≤ 3 / 32 := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          ring_nf at hscale ⊢
          exact hscale
        have h₂ : (n : ℝ) * (1 / (4 * (jump (j + 1) : ℝ))) ≤ 1 / 128 := by
          rw [← mul_div_assoc, div_le_iff₀ (by have := jump_pos (j + 1); positivity)]
          linarith
        rw [mul_add]
        linarith
  have hhigh : walkLaw.real high ≤ 1 / 4 := by
    refine (bounded_walk_tail jump j 0 n (fun i _ ↦ jump_pos i) (horizon_pos j)).trans ?_
    have hr := rate_pos j (priorBound jump j)
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast horizon_ge j
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmn (neg_nonpos.mpr hr.le))).trans ?_
    have hg : Real.exp (-rate j (priorBound jump j) * m) * (m : ℝ) ^ 2 < d ^ 2 / 512 :=
      (jump_spec j).2
    have hm2 : 1 ≤ (m : ℝ) ^ 2 := by nlinarith
    have hd2 : d ^ 2 ≤ 1 := by nlinarith
    have hl := mul_le_mul_of_nonneg_left hm2
      (Real.exp_pos (-rate j (priorBound jump j) * m)).le
    nlinarith
  have he := (measureReal_mono hbad (measure_ne_top walkLaw _)).trans (measureReal_union_le big high)
  rw [measureReal_compl (measurable_goodTail j n), probReal_univ] at he
  linarith

private lemma firstReturn_in_window (j : ℕ) (w : ℕ → ℕ × ℝ)
    (hhead : w 0 ∈ firstJump j) (htail : pathShift 1 w ∈ goodTail j (horizon j)) :
    ∃ t ∈ Finset.range (horizon j + 2), jump j ≤ t ∧ w ∈ firstReturn t := by
  let n := horizon j
  let m := jump j
  let u := increments w
  have hmin (i : ℕ) : -1 ≤ u i := (step_bounds jump (w i)).1
  have hhead' : u 0 = (m : ℤ) := by
    have hidx : (w 0).1 = j := hhead.1
    have hpos : (w 0).2 ∈ posBand (jump (w 0).1) := by rw [hidx]; exact hhead.2
    exact (step_on_pos jump (w 0) hpos).trans (by rw [hidx])
  have hlast : pathSum u (n + 1) ≤ 0 := by
    have hh : pathSum (pathShift 1 u) n =
        pathSum (fun i ↦ step (truncate jump j) (pathShift 1 w i)) n := by
      unfold pathSum
      apply Finset.sum_congr rfl
      intro i hi
      exact not_ne_iff.mp (htail.1 i (Finset.mem_range.mp hi))
    rw [Nat.add_comm n 1, pathSum_shift, hh]
    have hs : pathSum u 1 = (m : ℤ) := by simpa [pathSum] using hhead'
    rw [hs]
    linarith [htail.2]
  have hex : ∃ t : ℕ, 0 < t ∧ pathSum u t ≤ 0 := ⟨n + 1, by omega, hlast⟩
  let t := Nat.find hex
  have hspec : 0 < t ∧ pathSum u t ≤ 0 := Nat.find_spec hex
  have htlt : t ≤ n + 1 := Nat.find_min' hex ⟨by omega, hlast⟩
  have hprev (i : ℕ) (hi : 0 < i) (hlt : i < t) : 0 < pathSum u i := by
    by_contra! h
    exact Nat.find_min hex hlt ⟨hi, h⟩
  have ht1 : 1 < t := by
    have hp : 0 < pathSum u 1 := by
      simpa [pathSum, hhead'] using (show (0 : ℤ) < (m : ℤ) by exact_mod_cast jump_pos j)
    by_contra! h
    have he : t = 1 := by omega
    have hh := hspec.2
    rw [he] at hh
    exact hp.not_ge hh
  have hzero : pathSum u t = 0 := by
    have hpt := hprev (t - 1) (by omega) (by omega)
    have hnt := hmin (t - 1)
    have he : pathSum u t = pathSum u (t - 1) + u (t - 1) := by
      have ht' : t - 1 + 1 = t := by omega
      calc
        pathSum u t = pathSum u (t - 1 + 1) := congrArg (pathSum u) ht'.symm
        _ = _ := by simp [pathSum, Finset.sum_range_succ]
    omega
  have hlen := step_le_length_of_return u t 0 hspec.1 hmin hzero
  rw [hhead'] at hlen
  refine ⟨t, Finset.mem_range.mpr (by omega), by omega, hzero, ?_⟩
  exact fun i hi hit ↦ (hprev i hi hit).ne'

private lemma window_bound (j : ℕ) :
    ((horizon j : ℝ) + 2) * Real.exp (-rate j (priorBound jump j) * jump j) <
      (drift j / (32 * (jump j : ℝ))) / 2 := by
  let m : ℝ := jump j
  let n : ℝ := horizon j
  let d := drift j
  let e := Real.exp (-rate j (priorBound jump j) * jump j)
  have hm : 0 < m := by
    change 0 < (jump j : ℝ)
    exact_mod_cast jump_pos j
  have hm1 : 1 ≤ m := by
    change 1 ≤ (jump j : ℝ)
    exact_mod_cast jump_pos j
  have hd : 0 < d := drift_pos j
  have hd1 : d ≤ 1 := (drift_le j).trans (by norm_num)
  have he : 0 < e := Real.exp_pos _
  have hscale : n * d ≤ 3 * m := (horizon_mul_bounds j).2
  have hnd : n + 2 ≤ 5 * m / d := (le_div_iff₀ hd).mpr (by nlinarith)
  have hgap : e * m ^ 2 < d ^ 2 / 512 := (jump_spec j).2
  change (n + 2) * e < (d / (32 * m)) / 2
  calc
    _ ≤ (5 * m / d) * e := mul_le_mul_of_nonneg_right hnd he.le
    _ = (5 / (d * m)) * (e * m ^ 2) := by field_simp
    _ < (5 / (d * m)) * (d ^ 2 / 512) := mul_lt_mul_of_pos_left hgap (by positivity)
    _ ≤ (d / (32 * m)) / 2 := by
      field_simp
      linarith

private lemma not_eventually_monotone :
    ¬ ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n → ∀ a : ℕ,
      walkLaw.real (firstReturn (n + a)) ≤ walkLaw.real (firstReturn n) := by
  rintro ⟨N, hN⟩
  have hex : ∃ j, N ≤ jump j := ⟨N, jump_strict.id_le N⟩
  obtain ⟨j, hj⟩ := hex
  let m := jump j
  let n := horizon j
  let E := {w : ℕ → ℕ × ℝ | w 0 ∈ firstJump j ∧ pathShift 1 w ∈ goodTail j n}
  have hlow : (drift j / (32 * (m : ℝ))) / 2 ≤ walkLaw.real E := by
    change (drift j / (32 * (m : ℝ))) / 2 ≤
      walkLaw.real {w | w 0 ∈ firstJump j ∧ pathShift 1 w ∈ goodTail j n}
    rw [iid_head_tail_event _ (measurable_firstJump j), measure_firstJump]
    calc
      _ = (drift j / (32 * (m : ℝ))) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (goodTail_prob j) (by have := drift_pos j; positivity)
  let s := (Finset.range (n + 2)).filter fun i ↦ m ≤ i
  have hsub : E ⊆ ⋃ i ∈ s, firstReturn i := by
    intro w hw
    obtain ⟨t, ht, hmt, hret⟩ := firstReturn_in_window j w hw.1 hw.2
    exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨ht, hmt⟩, hret⟩⟩
  have hmon (i : ℕ) (hi : i ∈ s) : walkLaw.real (firstReturn i) ≤ walkLaw.real (firstReturn m) := by
    have hmi := (Finset.mem_filter.mp hi).2
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hmi
    exact hN m hj (jump_pos j) a
  have hcard : s.card ≤ n + 2 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  have hu : walkLaw.real E ≤ ((n : ℝ) + 2) * Real.exp (-rate j (priorBound jump j) * m) := calc
    _ ≤ walkLaw.real (⋃ i ∈ s, firstReturn i) := measureReal_mono hsub (measure_ne_top walkLaw _)
    _ ≤ ∑ i ∈ s, walkLaw.real (firstReturn i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ s, walkLaw.real (firstReturn m) := Finset.sum_le_sum hmon
    _ = (s.card : ℝ) * walkLaw.real (firstReturn m) := by simp
    _ ≤ ((n : ℝ) + 2) * Real.exp (-rate j (priorBound jump j) * m) := by
      gcongr
      · exact_mod_cast hcard
      · exact firstReturn_small j
  exact ((hlow.trans hu).not_gt (window_bound j))


private lemma positive_return (n : ℕ) : 0 < walkLaw {w | pathSum (increments w) n = 0} := by
  let b : Set (ℕ × ℝ) := univ ×ˢ zeroBand
  let c := (Finset.range n : Set ℕ).pi (fun _ ↦ b)
  have hb : MeasurableSet b := MeasurableSet.univ.prod measurableSet_Ico
  have hreal : sourceLaw.real b = 1 / 4 := by
    change sourceLaw.real (univ ×ˢ zeroBand) = _
    rw [sourceLaw, measureReal_prod_prod, probReal_univ, one_mul, zeroBand,
      coin_band (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hpos : 0 < sourceLaw b := by
    by_contra! h
    rw [measureReal_def, le_antisymm h bot_le, ENNReal.toReal_zero] at hreal
    norm_num at hreal
  have hc : 0 < walkLaw c := by
    change 0 < walkLaw ((Finset.range n : Set ℕ).pi (fun _ ↦ b))
    rw [walkLaw, iid, Measure.infinitePi_pi (fun _ : ℕ ↦ sourceLaw) (fun _ _ ↦ hb)]
    rw [Finset.prod_const, Finset.card_range]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ hpos.ne')
  apply hc.trans_le (measure_mono ?_)
  intro w hw
  unfold pathSum
  apply Finset.sum_eq_zero
  intro i hi
  have hwi : w i ∈ b := hw i hi
  exact step_on_zero jump (w i) hwi.2

end OMA.P_mo_281624

open OMA.P_mo_281624 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281624.main) := by
  intro h
  let X (i : ℕ) (w : ℕ → ℕ × ℝ) : ℤ := increments w i
  have hX (i : ℕ) : Measurable (X i) :=
    (measurable_step jump).comp (measurable_coordinate i)
  have hind : iIndepFun X walkLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ sourceLaw) (X := fun _ ↦ step jump)
      (fun _ ↦ measurable_step jump)
  have hmap (i : ℕ) : walkLaw.map (X i) = walkLaw.map (X 0) :=
    (iid_eval_map sourceLaw (measurable_step jump) i).trans
      (iid_eval_map sourceLaw (measurable_step jump) 0).symm
  have hrecur := iid_recurrent sourceLaw (measurable_step jump) (step_integrable jump)
    (step_mean_zero jump jump_pos)
  have hperiod (n : ℕ) : 0 < walkLaw {w | pathSum (increments w) n = 0} ↔ 1 ∣ n :=
    iff_of_true (positive_return n) (one_dvd n)
  have hmono := h (ℕ → ℕ × ℝ) walkLaw X 1 hX hind hmap (by norm_num) hrecur hperiod
  apply not_eventually_monotone
  simpa only [one_mul, firstReturn, pathSum, X] using hmono
