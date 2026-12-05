import OMAStatements.S_mo_439940
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace OMA.S_mo_439940

private noncomputable def weight (x : ℝ) : ℝ := Real.exp (-(1 / 2 : ℝ) * x ^ 2)

private theorem weight_pos (x : ℝ) : 0 < weight x := Real.exp_pos _

private theorem weight_integrable : Integrable weight :=
  integrable_exp_neg_mul_sq (by norm_num)

private theorem weight_deriv (x : ℝ) : HasDerivAt weight (-x * weight x) x := by
  have h := (((hasDerivAt_id' x).pow 2).const_mul (-(1 / 2 : ℝ))).exp
  change HasDerivAt weight (Real.exp (-(1 / 2 : ℝ) * x ^ 2) *
    (-(1 / 2 : ℝ) * (2 * x ^ (2 - 1) * 1))) x at h
  convert h using 1
  dsimp [weight]
  ring

private theorem weight_tendsto : Tendsto weight atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  apply tendsto_atBot.2
  intro b
  filter_upwards [eventually_ge_atTop (max 1 (2 * |b|))] with x hx
  have h₁ : 1 ≤ x := (le_max_left _ _).trans hx
  have h₂ : 2 * |b| ≤ x := (le_max_right _ _).trans hx
  have h₃ : x ≤ x ^ 2 := by nlinarith
  have h₄ : -b ≤ |b| := neg_le_abs b
  change -(1 / 2 : ℝ) * x ^ 2 ≤ b
  linarith

private theorem firstTailMoment (a : ℝ) : (∫ t in Ioi a, t * weight t) = weight a := by
  have hi : Integrable (fun t ↦ t * weight t) :=
    integrable_mul_exp_neg_mul_sq (by norm_num)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t ↦ -weight t) (f' := fun t ↦ t * weight t)
    (a := a) (m := 0)
    (fun x _ ↦ by
      change HasDerivAt (-weight) (x * weight x) x
      simpa only [neg_mul, neg_neg] using (weight_deriv x).neg) hi.integrableOn
    (by simpa using weight_tendsto.neg)
  simpa using h

private theorem abs_mul_tail_le (a : ℝ) :
    a * (∫ t in Ioi a, weight t) ≤ weight a := by
  rw [← integral_const_mul, ← firstTailMoment a]
  refine setIntegral_mono_on (weight_integrable.const_mul a).integrableOn
    (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).integrableOn
    measurableSet_Ioi ?_
  intro t ht
  exact mul_le_mul_of_nonneg_right (le_of_lt ht) (weight_pos t).le

private theorem tail_le (a : ℝ) (ha : 0 ≤ a) :
    (∫ t in Ioi a, weight t) ≤ weight a * Real.sqrt (Real.pi / 2) := by
  have he : MeasurableEmbedding (fun t : ℝ ↦ t + a) :=
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  have hmap : (volume : Measure ℝ).map (fun t ↦ t + a) = volume :=
    (measurePreserving_add_right volume a).map_eq
  have hpre : (fun t : ℝ ↦ t + a) ⁻¹' Ioi a = Ioi 0 := by
    ext t
    simp
  have hchange := he.setIntegral_map (μ := volume) weight (Ioi a)
  rw [hmap, hpre] at hchange
  rw [hchange]
  have hi : Integrable (fun t : ℝ ↦ weight (t + a)) :=
    (measurePreserving_add_right volume a).integrable_comp_of_integrable weight_integrable
  have hzero : (∫ t in Ioi (0 : ℝ), weight t) = Real.sqrt (Real.pi / 2) := by
    change (∫ t in Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * t ^ 2)) = _
    rw [integral_gaussian_Ioi]
    rw [show Real.pi / (1 / 2 : ℝ) = Real.pi * 2 by ring,
      div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)]
    calc
      √(Real.pi * 2) = √((Real.pi / 2) * (2 : ℝ) ^ 2) := by ring_nf
      _ = √(Real.pi / 2) * 2 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← hzero, ← integral_const_mul]
  refine setIntegral_mono_on hi.integrableOn
    (weight_integrable.const_mul (weight a)).integrableOn measurableSet_Ioi ?_
  intro t ht
  simp only [weight, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht' : 0 ≤ t := (show 0 < t from ht).le
  nlinarith [mul_nonneg ha ht']

private theorem weight_measurable : Measurable weight := by
  unfold weight
  fun_prop

private theorem normalDensity_nonneg (x : ℝ) :
    0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * weight x :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (weight_pos x).le

private instance : IsProbabilityMeasure normal1 where
  measure_univ := by
    have hnorm : (∫ t, weight t) = Real.sqrt (2 * Real.pi) := by
      unfold weight
      rw [integral_gaussian]
      congr 1
      ring
    unfold normal1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ t, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * weight t)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal
      (weight_integrable.const_mul _) (ae_of_all _ normalDensity_nonneg),
      integral_const_mul, hnorm, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

private noncomputable def normalMean (g : ℝ → ℝ) : ℝ :=
  ∫ t, g t ∂normal1

private theorem integrable_of_unitBound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {g : X → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc 0 1) : Integrable g μ := by
  refine (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ ?_)
  exact fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2

private theorem integral_unitBound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc 0 1) : (∫ x, g x ∂μ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun x ↦ (hb x).1), ?_⟩
  simpa using integral_mono (integrable_of_unitBound (μ := μ) hg hb) (integrable_const (1 : ℝ))
    (fun x ↦ (hb x).2)

private noncomputable def centered (g : ℝ → ℝ) (t : ℝ) : ℝ := g t - normalMean g

private theorem centered_bound {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc 0 1) (t : ℝ) : |centered g t| ≤ 1 := by
  have hm := integral_unitBound (μ := normal1) hg hb
  apply abs_le.mpr
  constructor <;> unfold centered normalMean <;>
    linarith [(hb t).1, (hb t).2, hm.1, hm.2]

private theorem centered_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc 0 1) : Integrable (fun t ↦ centered g t * weight t) := by
  refine weight_integrable.mono' (by unfold centered weight; fun_prop) (ae_of_all _ ?_)
  intro t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos t)]
  exact mul_le_of_le_one_left (weight_pos t).le (centered_bound hg hb t)

private theorem centered_zero {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, g x ∈ Icc 0 1) : (∫ t, centered g t * weight t) = 0 := by
  have h : (∫ t, centered g t ∂normal1) = 0 := by
    unfold centered normalMean
    rw [integral_sub (integrable_of_unitBound (μ := normal1) hg hb) (integrable_const _)]
    simp
  have hm : Measurable (fun t ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * weight t)) :=
    (measurable_const.mul weight_measurable).ennreal_ofReal
  change (∫ t, centered g t ∂volume.withDensity
    (fun u ↦ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * weight u))) = 0 at h
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (centered g)] at h
  simp_rw [ENNReal.toReal_ofReal (normalDensity_nonneg _), smul_eq_mul, mul_assoc,
    mul_comm (weight _), integral_const_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by positivity))

private noncomputable def primitive (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Iic x, centered g t * weight t

private theorem primitive_bound {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ t, g t ∈ Icc 0 1) (x : ℝ) :
    |primitive g x| ≤ ∫ t in Ioi |x|, weight t := by
  have hdom (s : Set ℝ) (hs : MeasurableSet s) :
      |∫ t in s, centered g t * weight t| ≤ ∫ t in s, weight t := by
    have hn := norm_integral_le_integral_norm (μ := volume.restrict s)
      (fun t ↦ centered g t * weight t)
    refine hn.trans ?_
    refine setIntegral_mono_on (centered_integrable hg hb).norm.integrableOn
      weight_integrable.integrableOn hs ?_
    intro t _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos t)]
    exact mul_le_of_le_one_left (weight_pos t).le (centered_bound hg hb t)
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hsplit := integral_add_compl (s := Iic x) measurableSet_Iic (centered_integrable hg hb)
    rw [compl_Iic, centered_zero hg hb] at hsplit
    have he : primitive g x = -(∫ t in Ioi x, centered g t * weight t) := by
      unfold primitive
      linarith
    rw [he, abs_neg]
    exact hdom _ measurableSet_Ioi
  · rw [abs_of_nonpos hx]
    have he : (∫ t in Iic x, weight t) = ∫ t in Ioi (-x), weight t := by
      simpa [weight] using integral_comp_neg_Iic x weight
    rw [← he]
    exact hdom _ measurableSet_Iic

private noncomputable def scalarSolution (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  primitive g x / weight x

private theorem scalarSolution_bound {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ t, g t ∈ Icc 0 1) (x : ℝ) :
    |scalarSolution g x| ≤ Real.sqrt (Real.pi / 2) := by
  have hw : weight |x| = weight x := by simp [weight, sq_abs]
  rw [scalarSolution, abs_div, abs_of_pos (weight_pos x), div_le_iff₀ (weight_pos x), mul_comm]
  exact (primitive_bound hg hb x).trans (by simpa only [hw] using tail_le |x| (abs_nonneg x))

private theorem scalarSolution_mul_bound {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ t, g t ∈ Icc 0 1) (x : ℝ) : |x * scalarSolution g x| ≤ 1 := by
  have hw : weight |x| = weight x := by simp [weight, sq_abs]
  rw [scalarSolution, ← mul_div_assoc, abs_div, abs_of_pos (weight_pos x),
    div_le_iff₀ (weight_pos x), one_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left (primitive_bound hg hb x) (abs_nonneg x)).trans
    (by simpa only [hw] using abs_mul_tail_le |x|)

private theorem scalarSolution_deriv {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ t, g t ∈ Icc 0 1) (x : ℝ) :
    HasDerivAt (scalarSolution g) (centered g x + x * scalarSolution g x) x := by
  let k : ℝ → ℝ := fun t ↦ centered g t * weight t
  have hi : Integrable k := centered_integrable hg.measurable hb
  have hk : Continuous k := by
    unfold k centered weight
    exact (hg.sub continuous_const).mul (by fun_prop)
  have he (z : ℝ) : primitive g z = (∫ t in 0..z, k t) + primitive g 0 := by
    have h := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := z)
      hi.integrableOn hi.integrableOn
    apply eq_add_of_sub_eq
    exact h
  have hp : HasDerivAt (primitive g) (k x) x := by
    rw [show primitive g = _ from funext he]
    exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
      hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt).add_const _
  have hd := hp.div (weight_deriv x) (weight_pos x).ne'
  have hvalue : (k x * weight x - primitive g x * (-x * weight x)) / weight x ^ 2 =
      centered g x + x * scalarSolution g x := by
    unfold k scalarSolution
    field_simp [(weight_pos x).ne']
    ring
  exact hvalue ▸ hd

private instance (d : ℕ) : IsProbabilityMeasure (standardNormal d) := by
  unfold standardNormal
  infer_instance

private noncomputable def hybrid {d : ℕ} (k : ℕ) (x z : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ if i.val < k then x i else z i

private noncomputable def average {d : ℕ} (h : (Fin d → ℝ) → ℝ) (k : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∫ z, h (hybrid k x z) ∂standardNormal d

private theorem average_continuous {d : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hb : ∀ x, h x ∈ Icc 0 1) (k : ℕ) : Continuous (average h k) := by
  apply continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
  · intro x
    exact (hh.comp (continuous_pi fun i ↦ by
      by_cases hi : i.val < k
      · simpa [hybrid, hi] using (continuous_const : Continuous fun _ : Fin d → ℝ ↦ x i)
      · simpa [hybrid, hi] using (continuous_apply i))).aestronglyMeasurable
  · exact fun x ↦ ae_of_all _ (fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb (hybrid k x z)).1]; exact (hb _).2)
  · exact integrable_const _
  · refine ae_of_all _ (fun z ↦ hh.comp (continuous_pi (fun i ↦ ?_)))
    by_cases hi : i.val < k
    · simpa [hybrid, hi] using (continuous_apply i)
    · simpa [hybrid, hi] using (continuous_const : Continuous fun _ : Fin d → ℝ ↦ z i)

private theorem average_bound {d : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hb : ∀ x, h x ∈ Icc 0 1) (k : ℕ) (x : Fin d → ℝ) : average h k x ∈ Icc 0 1 := by
  apply integral_unitBound _ (fun z ↦ hb (hybrid k x z))
  exact hh.measurable.comp <| measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i.val < k
    · simp [hybrid, hi]
    · simpa only [hybrid, if_neg hi] using measurable_pi_apply i

private theorem measurable_updatePair {d : ℕ} (i : Fin d) :
    Measurable (fun p : ℝ × (Fin d → ℝ) ↦ Function.update p.2 i p.1) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j = i
  · subst j
    simpa using (measurable_fst : Measurable (Prod.fst : ℝ × (Fin d → ℝ) → ℝ))
  · simpa only [Function.update_of_ne hj, Function.comp_def] using
      (measurable_pi_apply j).comp measurable_snd

private theorem update_preserves {d : ℕ} (i : Fin d) :
    MeasurePreserving (fun p : ℝ × (Fin d → ℝ) ↦ Function.update p.2 i p.1)
      ((normal1).prod (standardNormal d)) (standardNormal d) := by
  refine ⟨measurable_updatePair i, ?_⟩
  unfold standardNormal
  symm
  refine Measure.pi_eq (fun s hs ↦ ?_)
  rw [Measure.map_apply (measurable_updatePair i) (MeasurableSet.univ_pi hs)]
  have he : (fun p : ℝ × (Fin d → ℝ) ↦ Function.update p.2 i p.1) ⁻¹' (univ.pi s) =
      s i ×ˢ univ.pi (Function.update s i univ) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro hp
      refine ⟨by simpa using hp i, fun j ↦ ?_⟩
      by_cases hj : j = i
      · simp [hj]
      · simpa [Function.update_of_ne hj] using hp j
    · intro hp j
      by_cases hj : j = i
      · simpa [hj] using hp.1
      · simpa [Function.update_of_ne hj] using hp.2 j
  rw [he, Measure.prod_prod, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl (fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])

private theorem average_step {d : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hb : ∀ x, h x ∈ Icc 0 1) (i : Fin d) (x : Fin d → ℝ) :
    normalMean (fun t ↦ average h (i.val + 1) (Function.update x i t)) = average h i.val x := by
  let f : (Fin d → ℝ) → ℝ := fun z ↦ h (hybrid i.val x z)
  have hf : Measurable f := hh.measurable.comp <| measurable_pi_iff.mpr (fun j ↦ by
    by_cases hj : j.val < i.val
    · simp [hybrid, hj]
    · simpa only [hybrid, if_neg hj] using measurable_pi_apply j)
  have hhybrid (t : ℝ) (z : Fin d → ℝ) :
      hybrid (i.val + 1) (Function.update x i t) z =
        hybrid i.val x (Function.update z i t) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [hybrid]
    · have hlt : j.val < i.val + 1 ↔ j.val < i.val := by
        have hne : j.val ≠ i.val := fun e ↦ hj (Fin.ext e)
        omega
      simp only [hybrid, hlt, Function.update_of_ne hj]
  simp only [normalMean, average, hhybrid]
  let g := fun p : ℝ × (Fin d → ℝ) ↦ Function.update p.2 i p.1
  have hg : Measurable g := measurable_updatePair i
  have hgi : Integrable (fun p ↦ f (g p)) ((normal1).prod (standardNormal d)) :=
    integrable_of_unitBound (hf.comp hg) (fun p ↦ hb _)
  change (∫ t, ∫ z, f (g (t, z)) ∂standardNormal d ∂normal1) =
    ∫ z, f z ∂standardNormal d
  rw [← integral_prod _ hgi, ← integral_map hg.aemeasurable hf.aestronglyMeasurable,
    (update_preserves i).map_eq]

private theorem continuous_update {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    Continuous (fun t : ℝ ↦ Function.update x i t) := by
  apply continuous_pi
  intro j
  by_cases hj : j = i
  · subst j
    simpa only [Function.update_self] using (continuous_id' : Continuous fun t : ℝ ↦ t)
  · simpa only [Function.update_of_ne hj] using (continuous_const : Continuous fun _ : ℝ ↦ x j)

private noncomputable def coordinateField {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  scalarSolution (fun t ↦ average h (i.val + 1) (Function.update x i t)) (x i)

private theorem measurable_coordinateField {d : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hb : ∀ x, h x ∈ Icc 0 1) (i : Fin d) : Measurable (fun x ↦ coordinateField h x i) := by
  have hcenter (x : Fin d → ℝ) (t : ℝ) :
      centered (fun y ↦ average h (i.val + 1) (Function.update x i y)) t =
        average h (i.val + 1) (Function.update x i t) - average h i.val x := by
    rw [centered, average_step hh hb]
  simp only [coordinateField, scalarSolution, primitive, hcenter]
  refine Measurable.div ?_ (by unfold weight; fun_prop)
  let s : Set ((Fin d → ℝ) × ℝ) := {p | p.2 ≤ p.1 i}
  have hs : MeasurableSet s := measurableSet_le measurable_snd
    ((measurable_pi_apply i).comp measurable_fst)
  have hu : Measurable (fun p : (Fin d → ℝ) × ℝ ↦ Function.update p.1 i p.2) :=
    (measurable_updatePair i).comp measurable_swap
  have hmeas : Measurable fun p : (Fin d → ℝ) × ℝ ↦
      (average h (i.val + 1) (Function.update p.1 i p.2) - average h i.val p.1) * weight p.2 :=
    (((average_continuous hh hb _).measurable.comp hu).sub
      ((average_continuous hh hb _).measurable.comp measurable_fst)).mul
      (by unfold weight; fun_prop)
  simp_rw [← integral_indicator measurableSet_Iic]
  exact (hmeas.indicator hs).stronglyMeasurable.integral_prod_right'.measurable

private theorem coordinate_deriv {d : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hb : ∀ x, h x ∈ Icc 0 1) (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t ↦ coordinateField h (Function.update x i t) i)
      (average h (i.val + 1) x - average h i.val x + x i * coordinateField h x i) (x i) := by
  let g : ℝ → ℝ := fun t ↦ average h (i.val + 1) (Function.update x i t)
  have hg : Continuous g := (average_continuous hh hb _).comp (continuous_update i x)
  have hd := scalarSolution_deriv hg (fun t ↦ average_bound hh hb _ _) (x i)
  have he (t : ℝ) : coordinateField h (Function.update x i t) i = scalarSolution g t := by
    simp [coordinateField, g]
  simp only [he]
  have hhmean : normalMean g = average h i.val x := average_step hh hb i x
  simpa [centered, g, hhmean, coordinateField, Function.update_eq_self] using hd

private theorem solve_continuous_test {d : ℕ} {h : (Fin d → ℝ) → ℝ} (hh : Continuous h)
    (hb : ∀ x, h x ∈ Icc 0 1) :
    ∃ f : SteinTest d, ∀ x, steinOperator f x = h x - ∫ z, h z ∂standardNormal d := by
  let k : (Fin d → ℝ) → Fin d → ℝ := coordinateField h
  let q : (Fin d → ℝ) → Fin d → ℝ := fun x i ↦
    average h (i.val + 1) x - average h i.val x + x i * k x i
  have hmeas (i : Fin d) : Measurable (fun x ↦ k x i) := measurable_coordinateField hh hb i
  refine ⟨⟨k, q, measurable_pi_iff.mpr hmeas, measurable_pi_iff.mpr (fun i ↦ ?_),
    coordinate_deriv hh hb, ?_, ?_⟩, fun x ↦ ?_⟩
  · exact (((average_continuous hh hb _).measurable).sub
      (average_continuous hh hb _).measurable).add ((measurable_pi_apply i).mul (hmeas i))
  · intro x i
    let g : ℝ → ℝ := fun t ↦ average h (i.val + 1) (Function.update x i t)
    exact scalarSolution_bound ((average_continuous hh hb _).measurable.comp
      (continuous_update i x).measurable) (fun t ↦ average_bound hh hb _ (Function.update x i t)) _
  · intro x i
    have h₁ := average_bound hh hb (i.val + 1) x
    have h₂ := average_bound hh hb i.val x
    have ha : |average h (i.val + 1) x - average h i.val x| ≤ 1 := by
      exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
    have hm : |x i * k x i| ≤ 1 :=
      scalarSolution_mul_bound ((average_continuous hh hb _).measurable.comp
        (continuous_update i x).measurable) (fun t ↦ average_bound hh hb _ (Function.update x i t)) _
    exact (abs_add_le _ _).trans (by linarith)
  · have hlast : average h d x = h x := by
      have he (z : Fin d → ℝ) : hybrid d x z = x := by
        ext j
        simp [hybrid, j.isLt]
      simp [average, he]
    have hfirst : average h 0 x = ∫ z, h z ∂standardNormal d := by
      have he (z : Fin d → ℝ) : hybrid 0 x z = z := by
        ext j
        simp [hybrid]
      simp [average, he]
    simpa only [steinOperator, q, add_sub_cancel_right, hlast, hfirst] using
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
        average h (i + 1) x - average h i x) d).trans
        (Finset.sum_range_sub (fun n ↦ average h n x) d)

private theorem set_difference_le_of_test_bound {d : ℕ}
    (μ ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : ℝ} (hD : ∀ h : (Fin d → ℝ) → ℝ, Continuous h → (∀ x, h x ∈ Icc 0 1) →
      (∫ x, h x ∂μ) - (∫ x, h x ∂ν) ≤ D)
    (s : Set (Fin d → ℝ)) (hs : MeasurableSet s) :
    μ.real s - ν.real s ≤ D := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : ENNReal.ofReal (ε / 2) ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨K, hKs, hK, hKm⟩ := hs.exists_isClosed_lt_add (μ := μ) (measure_ne_top _ _) hε'
  obtain ⟨U, hsU, hU, hUm⟩ := s.exists_isOpen_lt_add (μ := ν) (measure_ne_top _ _) hε'
  have hne (m : Measure (Fin d → ℝ)) [IsFiniteMeasure m] (s : Set (Fin d → ℝ)) :
      m s + ENNReal.ofReal (ε / 2) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩
  have hrealK : μ.real s < μ.real K + ε / 2 := by
    simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top μ s) (hne μ K)).mpr hKm
  have hrealU : ν.real U < ν.real s + ε / 2 := by
    simpa only [measureReal_def, ENNReal.toReal_add (measure_ne_top ν s) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (half_pos hε).le] using
      (ENNReal.toReal_lt_toReal (measure_ne_top ν U) (hne ν s)).mpr hUm
  obtain ⟨h, hzero, hone, hb⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hK (disjoint_left.mpr fun x hUc hKx ↦ hUc (hsU (hKs hKx)))
  have hlow : μ.real K ≤ ∫ x, h x ∂μ := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hK.measurableSet)
      (integrable_of_unitBound h.continuous.measurable hb) (fun x ↦ ?_)
    by_cases hx : x ∈ K
    · simp [hx, hone hx]
    · simpa only [indicator_of_notMem hx] using (hb x).1
  have hupp : (∫ x, h x ∂ν) ≤ ν.real U := by
    rw [← integral_indicator_one hU.measurableSet]
    refine integral_mono (integrable_of_unitBound h.continuous.measurable hb)
      ((integrable_const (1 : ℝ)).indicator hU.measurableSet) (fun x ↦ ?_)
    by_cases hx : x ∈ U
    · simpa only [indicator_of_mem hx, Pi.one_apply] using (hb x).2
    · simp [hx, hzero (show x ∈ Uᶜ from hx)]
  linarith [hD h h.continuous hb]

private noncomputable def steinMajorant {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (d : ℝ) * (2 + ‖x‖ * Real.sqrt (Real.pi / 2))

private theorem steinMajorant_integrable {d : ℕ} {μ : Measure (Fin d → ℝ)}
    [IsFiniteMeasure μ] (hμ : Integrable (fun x : Fin d → ℝ ↦ ‖x‖) μ) :
    Integrable steinMajorant μ :=
  ((integrable_const (2 : ℝ)).add (hμ.mul_const _)).const_mul _

private theorem steinOperator_le_majorant {d : ℕ} (f : SteinTest d) (x : Fin d → ℝ) :
    |steinOperator f x| ≤ steinMajorant x := by
  unfold steinOperator steinMajorant
  calc
    |∑ i, (f.diagonal x i - x i * f.field x i)| ≤
        ∑ i, |f.diagonal x i - x i * f.field x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (2 + ‖x‖ * Real.sqrt (Real.pi / 2)) := by
      refine Finset.sum_le_sum (fun i _ ↦ (abs_sub _ _).trans ?_)
      rw [abs_mul]
      have hxi : |x i| ≤ ‖x‖ := norm_le_pi_norm x i
      gcongr
      · exact f.diagonal_bound x i
      · exact f.field_bound x i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem steinSup_bddAbove {d : ℕ} {μ : Measure (Fin d → ℝ)} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : Fin d → ℝ ↦ ‖x‖) μ) :
    BddAbove (range (fun f : SteinTest d ↦ |∫ x, steinOperator f x ∂μ|)) := by
  refine ⟨∫ x, steinMajorant x ∂μ, ?_⟩
  rintro _ ⟨f, rfl⟩
  have hm : Measurable (steinOperator f) := by
    unfold steinOperator
    exact Finset.measurable_sum _ (fun i _ ↦
      ((measurable_pi_apply i).comp f.measurable_diagonal).sub
        ((measurable_pi_apply i).mul ((measurable_pi_apply i).comp f.measurable_field)))
  have hmaj := steinMajorant_integrable hμ
  have hi : Integrable (steinOperator f) μ :=
    hmaj.mono' hm.aestronglyMeasurable (ae_of_all _ (steinOperator_le_majorant f))
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono hi.norm hmaj (steinOperator_le_majorant f))

end OMA.S_mo_439940

open OMA.S_mo_439940

theorem OMA.solution : type_of% @OMA.S_mo_439940.main := by
  intro d μ _ hμ
  let ν := standardNormal d
  let D : ℝ := ⨆ f : SteinTest d, |∫ x, steinOperator f x ∂μ|
  have hD (h : (Fin d → ℝ) → ℝ) (hh : Continuous h) (hb : ∀ x, h x ∈ Icc 0 1) :
      |(∫ x, h x ∂μ) - (∫ x, h x ∂ν)| ≤ D := by
    obtain ⟨f, hf⟩ := solve_continuous_test hh hb
    have hle := le_ciSup (steinSup_bddAbove hμ) f
    simp_rw [hf] at hle
    rwa [integral_sub (integrable_of_unitBound hh.measurable hb) (integrable_const _),
      integral_const, probReal_univ, one_smul] at hle
  have : Nonempty {s : Set (Fin d → ℝ) // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  apply ciSup_le
  intro s
  have hμν := set_difference_le_of_test_bound μ ν
    (fun h hh hb ↦ (le_abs_self _).trans (hD h hh hb)) s.1 s.2
  have hνμ := set_difference_le_of_test_bound ν μ (D := D)
    (fun h hh hb ↦ by rw [← neg_sub]; exact (neg_le_abs _).trans (hD h hh hb)) s.1 s.2
  exact abs_le.mpr ⟨by linarith, hμν⟩
