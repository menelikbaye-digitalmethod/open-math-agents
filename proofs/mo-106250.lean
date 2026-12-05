import OMAStatements.S_mo_106250

-- Problem: Area of union of random circles in a plane
-- Upstream: formal-conjectures statements/mo-106250.lean:0 (declaration OMA.S_mo_106250.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace OMA.P106250
open OMA.S_mo_106250 OMA.S_mo_106250.CoverageLaw

lemma centerLaw_isProb (S : Set ℂ) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞) :
    IsProbabilityMeasure (centerLaw S) := by
  constructor
  simp [centerLaw, ENNReal.inv_mul_cancel h0 ht]

lemma centerLaw_closedBall (S : Set ℂ) (r : ℝ) (x : ℂ) :
    centerLaw S (closedBall x r) = overlap S r x := by
  simp [centerLaw, overlap, Measure.restrict_apply measurableSet_closedBall, div_eq_mul_inv,
    mul_comm]

lemma measurableSet_cov (n : ℕ) (r : ℝ) :
    MeasurableSet {p : (Fin n → ℂ) × ℂ | ∃ i, dist (p.1 i) p.2 ≤ r} := by
  have : {p : (Fin n → ℂ) × ℂ | ∃ i, dist (p.1 i) p.2 ≤ r}
      = ⋃ i, {p : (Fin n → ℂ) × ℂ | dist (p.1 i) p.2 ≤ r} := by
    ext p; simp
  rw [this]
  refine MeasurableSet.iUnion fun i => ?_
  apply IsClosed.measurableSet
  exact isClosed_le (by fun_prop) continuous_const

lemma pi_cov (μ : Measure ℂ) [IsProbabilityMeasure μ] (n : ℕ) (r : ℝ) (x : ℂ) :
    (Measure.pi fun _ : Fin n => μ) {c : Fin n → ℂ | ∃ i, dist (c i) x ≤ r}
      = 1 - (1 - μ (closedBall x r)) ^ n := by
  have hm : MeasurableSet {c : Fin n → ℂ | ∃ i, dist (c i) x ≤ r} :=
    (measurableSet_cov n r).preimage (measurable_prodMk_right (y := x))
  have hc : {c : Fin n → ℂ | ∃ i, dist (c i) x ≤ r}ᶜ
      = Set.pi Set.univ (fun _ : Fin n => (closedBall x r)ᶜ) := by
    ext c; simp [mem_closedBall]
  have h2 : (Measure.pi fun _ : Fin n => μ) ({c : Fin n → ℂ | ∃ i, dist (c i) x ≤ r}ᶜ)
      = (1 - μ (closedBall x r)) ^ n := by
    rw [hc, Measure.pi_pi]
    simp [prob_compl_eq_one_sub measurableSet_closedBall]
  have h3 := prob_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => μ) hm.compl
  rw [compl_compl] at h3
  rw [h3, h2]

theorem part1 (S : Set ℂ) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞) (n : ℕ) (r : ℝ) :
    expected (centerLaw S) n r = ∫⁻ x, 1 - (1 - overlap S r x) ^ n ∂volume := by
  have := centerLaw_isProb S h0 ht
  unfold expected
  have hA := measurableSet_cov n r
  have h1 : ∀ c : Fin n → ℂ, volume (covered r c)
      = ∫⁻ x, ({p : (Fin n → ℂ) × ℂ | ∃ i, dist (p.1 i) p.2 ≤ r}).indicator 1 (c, x) ∂volume := by
    intro c
    have hm : MeasurableSet (covered r c) := hA.preimage (measurable_prodMk_left (x := c))
    rw [← lintegral_indicator_one hm]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    have hm : MeasurableSet {c : Fin n → ℂ | ∃ i, dist (c i) x ≤ r} :=
      hA.preimage (measurable_prodMk_right (y := x))
    rw [← centerLaw_closedBall, ← pi_cov, ← lintegral_indicator_one hm]
    rfl
  · exact (measurable_one.indicator hA).aemeasurable



lemma integrableOn_exp_neg_mul_rpow' {p c : ℝ} (hp : 0 < p) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ => Real.exp (-c * u ^ p)) (Ioi 0) volume := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hp hc
  simpa using this

/-- Core Laplace-method lemma (rescaling + dominated convergence). -/
theorem laplace_core {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (p T M c : ℝ) (hp : 0 < p) (hT : 0 < T) (hc : 0 < c) (hM : 0 ≤ M)
    (G w : Θ → ℝ → ℝ) (L : Θ → ℝ → ℝ)
    (hGm : Measurable (Function.uncurry G)) (hwm : Measurable (Function.uncurry w))
    (hG0 : ∀ θ, ∀ t ∈ Ioo 0 T, 0 ≤ G θ t)
    (hGc : ∀ θ, ∀ t ∈ Ioo 0 T, G θ t ≤ Real.exp (-c * t ^ p))
    (hwM : ∀ θ, ∀ t ∈ Ioo 0 T, |w θ t| ≤ M)
    (hL : ∀ᵐ θ ∂ν, ∀ u, 0 < u → Tendsto (fun n : ℕ =>
        G θ ((n:ℝ) ^ (-(1/p)) * u) ^ n * w θ ((n:ℝ) ^ (-(1/p)) * u)) atTop (𝓝 (L θ u))) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (1/p) * ∫ θ, (∫ t in Ioo 0 T, (G θ t) ^ n * w θ t) ∂ν)
      atTop (𝓝 (∫ θ, (∫ u in Ioi 0, L θ u) ∂ν)) := by
  set H : ℕ → Θ → ℝ → ℝ := fun n θ u =>
    (Ioo 0 T).indicator (fun t => G θ t ^ n * w θ t) ((n:ℝ) ^ (-(1/p)) * u) with hH
  have hA : ∀ n : ℕ, 0 < n → ∀ θ, (n:ℝ) ^ (1/p) * ∫ t in Ioo 0 T, (G θ t) ^ n * w θ t
      = ∫ u in Ioi 0, H n θ u := by
    intro n hn θ
    have hs : (0:ℝ) < (n:ℝ) ^ (-(1/p)) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    have h1 := integral_comp_mul_left_Ioi
      (fun t => (Ioo 0 T).indicator (fun t => G θ t ^ n * w θ t) t) 0 hs
    simp only [mul_zero] at h1
    simp only [hH]
    rw [h1, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have h2 : Ioo 0 T ∩ Ioi 0 = Ioo 0 T := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; tauto
    rw [h2, Real.rpow_neg (Nat.cast_nonneg n), inv_inv, smul_eq_mul]
  have hbound : ∀ n : ℕ, 0 < n → ∀ θ u, 0 < u → |H n θ u| ≤ M * Real.exp (-c * u ^ p) := by
    intro n hn θ u hu
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hs : (0:ℝ) < (n:ℝ) ^ (-(1/p)) := Real.rpow_pos_of_pos hn' _
    simp only [hH]
    by_cases ht : (n:ℝ) ^ (-(1/p)) * u ∈ Ioo 0 T
    · rw [Set.indicator_of_mem ht, abs_mul, abs_pow, abs_of_nonneg (hG0 θ _ ht), mul_comm]
      have h1 : G θ ((n:ℝ) ^ (-(1/p)) * u) ^ n ≤ Real.exp (-c * u ^ p) := by
        calc G θ ((n:ℝ) ^ (-(1/p)) * u) ^ n
            ≤ (Real.exp (-c * ((n:ℝ) ^ (-(1/p)) * u) ^ p)) ^ n :=
              pow_le_pow_left₀ (hG0 θ _ ht) (hGc θ _ ht) n
          _ = Real.exp (-c * u ^ p) := by
              rw [← Real.exp_nat_mul, Real.mul_rpow hs.le hu.le, ← Real.rpow_mul hn'.le]
              have h3 : -(1/p) * p = -1 := by field_simp
              rw [h3, Real.rpow_neg_one]
              congr 1
              field_simp
      exact mul_le_mul (hwM θ _ ht) h1 (pow_nonneg (hG0 θ _ ht) n) hM
    · rw [Set.indicator_of_notMem ht, abs_zero]
      positivity
  have hHm : ∀ n : ℕ, Measurable (Function.uncurry (H n)) := by
    intro n
    have h1 : Measurable (fun q : Θ × ℝ => (q.1, (n:ℝ) ^ (-(1/p)) * q.2)) := by fun_prop
    have h2 : Measurable (fun q : Θ × ℝ => Function.uncurry G q ^ n * Function.uncurry w q) :=
      (hGm.pow_const n).mul hwm
    have h3 : MeasurableSet {q : Θ × ℝ | q.2 ∈ Ioo 0 T} := measurableSet_Ioo.preimage measurable_snd
    have h4 := (h2.indicator h3).comp h1
    convert h4 using 1
    ext ⟨θ, u⟩
    by_cases hm : (n:ℝ) ^ (-(1/p)) * u ∈ Ioo 0 T
    · simp [hH, Function.uncurry, Set.indicator]
    · simp [hH, Function.uncurry, Set.indicator]
  set J : ℝ := ∫ u in Ioi 0, Real.exp (-c * u ^ p) with hJ
  have hint := integrableOn_exp_neg_mul_rpow' hp hc
  -- inner convergence
  have hinner : ∀ᵐ θ ∂ν, Tendsto (fun n : ℕ => ∫ u in Ioi 0, H n θ u) atTop
      (𝓝 (∫ u in Ioi 0, L θ u)) := by
    filter_upwards [hL] with θ hθ
    have key := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (F := fun n u => H (n+1) θ u) (f := fun u => L θ u)
      (fun u => M * Real.exp (-c * u ^ p))
      (fun n => ((hHm (n+1)).comp (measurable_prodMk_left (x := θ))).aestronglyMeasurable)
      (hint.const_mul M)
      (fun n => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_eq_abs]
        exact hbound (n+1) (Nat.succ_pos n) θ u hu)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have h1 := (hθ u hu).comp (tendsto_add_atTop_nat 1)
        refine h1.congr' ?_
        have h2 : Tendsto (fun n : ℕ => ((n:ℝ)) ^ (-(1/p)) * u) atTop (𝓝 (0 * u)) :=
          ((tendsto_rpow_neg_atTop (by positivity : 0 < 1/p)).comp
            tendsto_natCast_atTop_atTop).mul_const u
        rw [zero_mul] at h2
        have h3 := (h2.comp (tendsto_add_atTop_nat 1)).eventually (Iio_mem_nhds hT)
        filter_upwards [h3] with n hn
        · have hpos : 0 < ((n+1 : ℕ):ℝ) ^ (-(1/p)) * u :=
            mul_pos (Real.rpow_pos_of_pos (by positivity) _) hu
          simp only [hH, Function.comp]
          rw [Set.indicator_of_mem (show _ ∈ Ioo 0 T from ⟨hpos, hn⟩)])
    exact (tendsto_add_atTop_iff_nat 1).mp key
  have houter := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun n θ => ∫ u in Ioi 0, H (n+1) θ u) (f := fun θ => ∫ u in Ioi 0, L θ u)
      (fun _ => M * J)
      (fun n => ((hHm (n+1)).stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioi 0))).aestronglyMeasurable)
      (integrable_const _)
      (fun n => Eventually.of_forall fun θ => by
        rw [hJ, ← integral_const_mul]
        refine norm_integral_le_of_norm_le (hint.const_mul M) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [Real.norm_eq_abs]
        exact hbound (n+1) (Nat.succ_pos n) θ u hu)
      (by filter_upwards [hinner] with θ hθ; exact hθ.comp (tendsto_add_atTop_nat 1))
  have h5 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ => ∫ θ, (∫ u in Ioi 0, H n θ u) ∂ν) 1).mp houter
  refine h5.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← integral_const_mul]
  exact (integral_congr_ae (Eventually.of_forall fun θ => hA n hn θ)).symm

lemma tendsto_scale {p u : ℝ} (hp : 0 < p) (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (-(1/p)) * u) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h2 : Tendsto (fun n : ℕ => ((n:ℝ)) ^ (-(1/p)) * u) atTop (𝓝 (0 * u)) :=
      ((tendsto_rpow_neg_atTop (by positivity : 0 < 1/p)).comp
        tendsto_natCast_atTop_atTop).mul_const u
    simpa using h2
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hu

lemma scale_rpow {p u : ℝ} (hp : 0 < p) (hu : 0 < u) {n : ℕ} (hn : 0 < n) :
    ((n:ℝ) ^ (-(1/p)) * u) ^ p = (n:ℝ)⁻¹ * u ^ p := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hn' _).le hu.le, ← Real.rpow_mul hn'.le]
  have h3 : -(1/p) * p = -1 := by field_simp
  rw [h3, Real.rpow_neg_one]

/-- Laplace method, finite local coefficient `b θ`. -/
theorem laplace_main {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (p T M c : ℝ) (hp : 0 < p) (hT : 0 < T) (hc : 0 < c) (hM : 0 ≤ M)
    (G w : Θ → ℝ → ℝ) (b w₀ : Θ → ℝ)
    (hGm : Measurable (Function.uncurry G)) (hwm : Measurable (Function.uncurry w))
    (hG0 : ∀ θ, ∀ t ∈ Ioo 0 T, 0 ≤ G θ t)
    (hGc : ∀ θ, ∀ t ∈ Ioo 0 T, G θ t ≤ Real.exp (-c * t ^ p))
    (hwM : ∀ θ, ∀ t ∈ Ioo 0 T, |w θ t| ≤ M)
    (hGb : ∀ᵐ θ ∂ν, Tendsto (fun t => (1 - G θ t) / t ^ p) (𝓝[>] 0) (𝓝 (b θ)))
    (hw0 : ∀ᵐ θ ∂ν, Tendsto (w θ) (𝓝[>] 0) (𝓝 (w₀ θ))) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (1/p) * ∫ θ, (∫ t in Ioo 0 T, (G θ t) ^ n * w θ t) ∂ν)
      atTop (𝓝 (∫ θ, (∫ u in Ioi 0, Real.exp (-(b θ) * u ^ p) * w₀ θ) ∂ν)) := by
  refine laplace_core ν p T M c hp hT hc hM G w _ hGm hwm hG0 hGc hwM ?_
  filter_upwards [hGb, hw0] with θ h1 h2 u hu
  have ht := tendsto_scale hp hu
  have hG := h1.comp ht
  have hw := h2.comp ht
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  have h3 : Tendsto (fun n : ℕ => (n:ℝ) * (G θ ((n:ℝ) ^ (-(1/p)) * u) - 1)) atTop
      (𝓝 (-(b θ) * u ^ p)) := by
    have h4 := (hG.mul_const (u ^ p)).neg
    rw [← neg_mul] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Function.comp]
    rw [scale_rpow hp hu hn]
    field_simp
    ring
  have h5 := Real.tendsto_one_add_pow_exp_of_tendsto h3
  simp only [add_sub_cancel] at h5
  exact h5.mul hw

/-- Laplace method, infinite local coefficient: the rescaled integral vanishes. -/
theorem laplace_zero {Θ : Type*} [MeasurableSpace Θ] (ν : Measure Θ) [IsFiniteMeasure ν]
    (p T M c : ℝ) (hp : 0 < p) (hT : 0 < T) (hc : 0 < c) (hM : 0 ≤ M)
    (G w : Θ → ℝ → ℝ)
    (hGm : Measurable (Function.uncurry G)) (hwm : Measurable (Function.uncurry w))
    (hG0 : ∀ θ, ∀ t ∈ Ioo 0 T, 0 ≤ G θ t)
    (hGc : ∀ θ, ∀ t ∈ Ioo 0 T, G θ t ≤ Real.exp (-c * t ^ p))
    (hwM : ∀ θ, ∀ t ∈ Ioo 0 T, |w θ t| ≤ M)
    (hGb : ∀ᵐ θ ∂ν, Tendsto (fun t => (1 - G θ t) / t ^ p) (𝓝[>] 0) atTop) :
    Tendsto (fun n : ℕ => (n:ℝ) ^ (1/p) * ∫ θ, (∫ t in Ioo 0 T, (G θ t) ^ n * w θ t) ∂ν)
      atTop (𝓝 0) := by
  have key := laplace_core ν p T M c hp hT hc hM G w (fun _ _ => 0) hGm hwm hG0 hGc hwM ?_
  · simpa using key
  filter_upwards [hGb] with θ h1 u hu
  have ht := tendsto_scale hp hu
  have hG := h1.comp ht
  have hup : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  have h3 : Tendsto (fun n : ℕ => (n:ℝ) * (1 - G θ ((n:ℝ) ^ (-(1/p)) * u))) atTop atTop := by
    have h4 := hG.atTop_mul_const hup
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Function.comp]
    rw [scale_rpow hp hu hn]
    field_simp
  have h6 : Tendsto (fun n : ℕ => M * Real.exp (-((n:ℝ) * (1 - G θ ((n:ℝ) ^ (-(1/p)) * u)))))
      atTop (𝓝 (M * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul M
  rw [mul_zero] at h6
  refine squeeze_zero_norm' ?_ h6
  have h7 := (tendsto_nhdsWithin_iff.mp ht).1.eventually (Iio_mem_nhds hT)
  filter_upwards [h7, eventually_gt_atTop 0] with n hn hn0
  have hmem : (n:ℝ) ^ (-(1/p)) * u ∈ Ioo 0 T :=
    ⟨mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn0) _) hu, hn⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hG0 θ _ hmem), mul_comm]
  refine mul_le_mul (hwM θ _ hmem) ?_ (pow_nonneg (hG0 θ _ hmem) n) hM
  calc G θ ((n:ℝ) ^ (-(1/p)) * u) ^ n
      ≤ (Real.exp (G θ ((n:ℝ) ^ (-(1/p)) * u) - 1)) ^ n :=
        pow_le_pow_left₀ (hG0 θ _ hmem) (by linarith [Real.add_one_le_exp (G θ ((n:ℝ) ^ (-(1/p)) * u) - 1)]) n
    _ = Real.exp (-((n:ℝ) * (1 - G θ ((n:ℝ) ^ (-(1/p)) * u)))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring


open OMA.S_mo_106250 OMA.S_mo_106250.CoverageLaw in
/-- Real-valued coverage probability of a point. -/
noncomputable def fr (S : Set ℂ) (r : ℝ) (x : ℂ) : ℝ := (overlap S r x).toReal

lemma overlap_le_one (S : Set ℂ) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞) (r : ℝ) (x : ℂ) :
    overlap S r x ≤ 1 := by
  have := centerLaw_isProb S h0 ht
  rw [← centerLaw_closedBall]; exact prob_le_one

lemma fr_nonneg (S : Set ℂ) (r : ℝ) (x : ℂ) : 0 ≤ fr S r x := ENNReal.toReal_nonneg

lemma fr_le_one (S : Set ℂ) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞) (r : ℝ) (x : ℂ) :
    fr S r x ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (overlap_le_one S h0 ht r x)
  simpa [fr] using this

lemma measurable_overlap {S : Set ℂ} (hS : MeasurableSet S) (r : ℝ) :
    Measurable (overlap S r) := by
  have hA : MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 ≤ r ∧ p.2 ∈ S} :=
    (measurableSet_le (continuous_snd.dist continuous_fst).measurable measurable_const).inter
      (hS.preimage measurable_snd)
  have h1 := measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) hA
  unfold overlap
  exact h1.div_const _

lemma measurable_fr {S : Set ℂ} (hS : MeasurableSet S) (r : ℝ) : Measurable (fr S r) :=
  (measurable_overlap hS r).ennreal_toReal

lemma region_deficit {S : Set ℂ} (hS : MeasurableSet S) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞)
    (r : ℝ) (n : ℕ) {X : Set ℂ} (hXf : volume X ≠ ∞) :
    (∫⁻ x in X, 1 - (1 - overlap S r x) ^ n).toReal
      = (volume X).toReal - ∫ x in X, (1 - fr S r x) ^ n := by
  have hm : Measurable (fun x => (1 - overlap S r x) ^ n) :=
    (measurable_const.sub (measurable_overlap hS r)).pow_const n
  have hle : ∀ x, (1 - overlap S r x) ^ n ≤ 1 := fun x => pow_le_one₀ bot_le tsub_le_self
  have hfin : ∫⁻ x in X, (1 - overlap S r x) ^ n ≤ volume X := by
    calc ∫⁻ x in X, (1 - overlap S r x) ^ n ≤ ∫⁻ _ in X, 1 := lintegral_mono hle
      _ = volume X := by simp
  have h1 : ∫⁻ x in X, 1 - (1 - overlap S r x) ^ n
      = volume X - ∫⁻ x in X, (1 - overlap S r x) ^ n := by
    rw [lintegral_sub hm (ne_top_of_le_ne_top hXf hfin) (ae_of_all _ hle)]
    simp
  rw [h1, ENNReal.toReal_sub_of_le hfin hXf]
  congr 1
  rw [← integral_toReal hm.aemeasurable
    (ae_of_all _ fun x => lt_of_le_of_lt (hle x) ENNReal.one_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [fr]
  rw [ENNReal.toReal_pow, ENNReal.toReal_sub_of_le (overlap_le_one S h0 ht r x) ENNReal.one_ne_top,
    ENNReal.toReal_one]

lemma deficit {S K : Set ℂ} (hS : MeasurableSet S) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞)
    (r : ℝ) (hK : MeasurableSet K) (hKf : volume K ≠ ∞)
    (hout : ∀ x, x ∉ K → overlap S r x = 0) (n : ℕ) :
    (volume K).toReal - (expected (centerLaw S) n r).toReal
      = ∫ x in K, (1 - fr S r x) ^ n := by
  rw [part1 S h0 ht n r]
  have h1 : ∫⁻ x, 1 - (1 - overlap S r x) ^ n = ∫⁻ x in K, 1 - (1 - overlap S r x) ^ n := by
    rw [← lintegral_indicator hK]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hout x hx]; simp
  rw [h1, region_deficit hS h0 ht r n hKf]
  ring

/-- Generic lower bound from convexity: a homothetic copy of `S` fits in `ball ∩ S`. -/
lemma overlap_ge_of_convex {S : Set ℂ} (hc : Convex ℝ S) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞)
    {v x : ℂ} {r t D : ℝ} (hv : v ∈ S) (hD : 0 < D) (hSD : S ⊆ closedBall v D)
    (ht0 : 0 ≤ t) (htD : t ≤ D) (hx : dist x v ≤ r - t) :
    ENNReal.ofReal ((t / D) ^ 2) ≤ overlap S r x := by
  have hl0 : 0 ≤ t / D := div_nonneg ht0 hD.le
  have hl1 : t / D ≤ 1 := (div_le_one hD).mpr htD
  have hsub : (AffineMap.homothety v (t / D)) '' S ⊆ closedBall x r ∩ S := by
    rintro _ ⟨s, hs, rfl⟩
    have hval : AffineMap.homothety v (t / D) s = v + (t / D) • (s - v) := by
      simp [AffineMap.homothety_apply, add_comm]
    rw [hval]
    refine ⟨?_, hc.add_smul_sub_mem hv hs ⟨hl0, hl1⟩⟩
    rw [mem_closedBall]
    have h1 : dist (v + (t / D) • (s - v)) v ≤ t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0,
        ← dist_eq_norm]
      have := hSD hs
      rw [mem_closedBall] at this
      calc t / D * dist s v ≤ t / D * D := mul_le_mul_of_nonneg_left this hl0
        _ = t := by field_simp
    calc dist (v + (t / D) • (s - v)) x ≤ dist (v + (t / D) • (s - v)) v + dist v x :=
          dist_triangle _ _ _
      _ ≤ t + (r - t) := add_le_add h1 (by rw [dist_comm]; exact hx)
      _ = r := by ring
  have hvol := Measure.addHaar_image_homothety (volume : Measure ℂ) v (t / D) S
  rw [Complex.finrank_real_complex, abs_of_nonneg (by positivity)] at hvol
  unfold overlap
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ht), ← hvol]
  exact measure_mono hsub

lemma fr_ge_of_convex {S : Set ℂ} (hc : Convex ℝ S) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞)
    {v x : ℂ} {r t D : ℝ} (hv : v ∈ S) (hD : 0 < D) (hSD : S ⊆ closedBall v D)
    (ht0 : 0 ≤ t) (htD : t ≤ D) (hx : dist x v ≤ r - t) :
    (t / D) ^ 2 ≤ fr S r x := by
  have h1 := overlap_ge_of_convex hc h0 ht hv hD hSD ht0 htD hx
  have h2 := ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (overlap_le_one S h0 ht r x)) h1
  rwa [ENNReal.toReal_ofReal (by positivity)] at h2

/-- The point with polar coordinates `(ρ, θ)` around `v`. -/
noncomputable def pol (v : ℂ) (ρ θ : ℝ) : ℂ := v + ρ * (Real.cos θ + Real.sin θ * Complex.I)

lemma continuous_pol (v : ℂ) : Continuous (fun q : ℝ × ℝ => pol v q.2 q.1) := by
  unfold pol
  fun_prop

/-- Polar coordinates around `v` for a bounded measurable function on a "polar rectangle". -/
theorem polar_gen (F : ℂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ z, |F z| ≤ C) (v : ℂ)
    (A : Set ℂ) (hA : MeasurableSet A) (I J : Set ℝ) (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (ρ₀ : ℝ) (hIs : I ⊆ Ioc 0 ρ₀) (hJs : J ⊆ Ioo (-Real.pi) Real.pi)
    (hchar : ∀ ρ θ, 0 < ρ → θ ∈ Ioo (-Real.pi) Real.pi → (pol v ρ θ ∈ A ↔ ρ ∈ I ∧ θ ∈ J)) :
    ∫ z in A, F z = ∫ θ in J, (∫ ρ in I, ρ * F (pol v ρ θ)) := by
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p + v = pol v p.1 p.2 := by
    intro p; rw [Complex.polarCoord_symm_apply, pol, add_comm]
  have hsub : I ×ˢ J ∩ polarCoord.target = I ×ˢ J := by
    rw [polarCoord_target]
    apply inter_eq_left.mpr
    exact prod_mono (fun x hx => (hIs hx).1) hJs
  have hint : IntegrableOn (fun q : ℝ × ℝ => q.2 * F (pol v q.2 q.1)) (J ×ˢ I)
      (volume.prod volume) := by
    refine Measure.integrableOn_of_bounded (M := ρ₀ * C) ?_ ?_ ?_
    · rw [Measure.prod_prod]
      refine ENNReal.mul_ne_top ?_ ?_
      · exact ne_top_of_le_ne_top (by simp) (measure_mono hJs)
      · exact ne_top_of_le_ne_top (by simp) (measure_mono hIs)
    · exact (measurable_snd.mul (hF.comp (continuous_pol v).measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (hJ.prod hI)] with q hq
      have h2 := hIs hq.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos h2.1]
      exact mul_le_mul h2.2 (hC _) (abs_nonneg _) (h2.1.le.trans h2.2)
  calc ∫ z in A, F z = ∫ z, A.indicator F z := (integral_indicator hA).symm
    _ = ∫ z, A.indicator F (z + v) := (integral_add_right_eq_self _ v).symm
    _ = ∫ p in polarCoord.target, p.1 • A.indicator F (Complex.polarCoord.symm p + v) :=
        (Complex.integral_comp_polarCoord_symm (fun z => A.indicator F (z + v))).symm
    _ = ∫ p in polarCoord.target,
          (I ×ˢ J).indicator (fun p : ℝ × ℝ => p.1 * F (pol v p.1 p.2)) p := by
        refine setIntegral_congr_fun
          (polarCoord_target ▸ (measurableSet_Ioi.prod measurableSet_Ioo)) ?_
        intro p hp
        rw [polarCoord_target] at hp
        simp only [hsymm, smul_eq_mul]
        by_cases h : pol v p.1 p.2 ∈ A
        · have := (hchar p.1 p.2 hp.1 hp.2).mp h
          rw [Set.indicator_of_mem h, Set.indicator_of_mem (show p ∈ I ×ˢ J from this)]
        · have : p ∉ I ×ˢ J := fun hh => h ((hchar p.1 p.2 hp.1 hp.2).mpr hh)
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem this, mul_zero]
    _ = ∫ p in I ×ˢ J, p.1 * F (pol v p.1 p.2) := by
        rw [integral_indicator (hI.prod hJ), Measure.restrict_restrict (hI.prod hJ), hsub]
    _ = ∫ q in J ×ˢ I, q.2 * F (pol v q.2 q.1) :=
        (setIntegral_prod_swap I J (fun p : ℝ × ℝ => p.1 * F (pol v p.1 p.2))).symm
    _ = ∫ θ in J, (∫ ρ in I, ρ * F (pol v ρ θ)) :=
        setIntegral_prod (fun q : ℝ × ℝ => q.2 * F (pol v q.2 q.1)) hint

lemma radial_flip (g : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    ∫ ρ in Ioc 0 T, ρ * g ρ = ∫ t in Ioo 0 T, g (T - t) * (T - t) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT,
    ← intervalIntegral.integral_of_le hT]
  have := intervalIntegral.integral_comp_sub_left (fun ρ => ρ * g ρ) T (a := 0) (b := T)
  simp only [sub_self, sub_zero] at this
  rw [← this]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

/-- Polar coordinates with the radial variable measured inwards from radius `T`. -/
theorem polar_flip (F : ℂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ z, |F z| ≤ C) (v : ℂ)
    (A : Set ℂ) (hA : MeasurableSet A) (J : Set ℝ) (hJ : MeasurableSet J)
    (T : ℝ) (hT : 0 ≤ T) (hJs : J ⊆ Ioo (-Real.pi) Real.pi)
    (hchar : ∀ ρ θ, 0 < ρ → θ ∈ Ioo (-Real.pi) Real.pi →
      (pol v ρ θ ∈ A ↔ ρ ∈ Ioc 0 T ∧ θ ∈ J)) :
    ∫ z in A, F z = ∫ θ in J, (∫ t in Ioo 0 T, F (pol v (T - t) θ) * (T - t)) := by
  rw [polar_gen F hF C hC v A hA (Ioc 0 T) J measurableSet_Ioc hJ T subset_rfl hJs hchar]
  refine setIntegral_congr_fun hJ fun θ _ => ?_
  exact radial_flip (fun ρ => F (pol v ρ θ)) T hT
lemma volume_by_vertical_slices (A : Set ℂ) (hA : MeasurableSet A) :
    volume A = ∫⁻ x, volume {y : ℝ | (⟨x, y⟩ : ℂ) ∈ A} := by
  have h1 := MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod
  have h2 := h1.measure_preimage hA.nullMeasurableSet
  rw [← h2, Measure.volume_eq_prod,
    Measure.prod_apply (Complex.measurableEquivRealProd.symm.measurable hA)]
  rfl

noncomputable def sliceHeight (R r d x : ℝ) : ℝ :=
  Real.sqrt (min (R^2 - x^2) (r^2 - (x-d)^2))

lemma vertical_lens_volume (R r d : ℝ) (hR : 0 ≤ R) (hr : 0 ≤ r) :
    volume (closedBall (d : ℂ) r ∩ closedBall 0 R)
      = ∫⁻ x, ENNReal.ofReal (2 * sliceHeight R r d x) := by
  rw [volume_by_vertical_slices _ (measurableSet_closedBall.inter measurableSet_closedBall)]
  refine lintegral_congr fun x => ?_
  let m := min (R^2 - x^2) (r^2 - (x-d)^2)
  have he (y : ℝ) : (⟨x,y⟩ : ℂ) ∈ closedBall (d:ℂ) r ∩ closedBall 0 R ↔ y^2 ≤ m := by
    simp only [mem_inter_iff, mem_closedBall, Complex.dist_eq_re_im, Real.sqrt_le_left hr,
      Real.sqrt_le_left hR, Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im,
      sub_zero, m, le_min_iff]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  by_cases hm : 0 ≤ m
  · have hset : {y : ℝ | (⟨x,y⟩ : ℂ) ∈ closedBall (d:ℂ) r ∩ closedBall 0 R} =
        Icc (-Real.sqrt m) (Real.sqrt m) := by
      ext y
      simpa only [mem_ofPred_eq, he, mem_Icc] using (Real.sq_le hm (x := y))
    rw [hset, Real.volume_Icc]
    unfold sliceHeight
    congr 1
    dsimp [m]
    ring
  · have hset : {y : ℝ | (⟨x,y⟩ : ℂ) ∈ closedBall (d:ℂ) r ∩ closedBall 0 R} = ∅ := by
      ext y
      simpa only [mem_ofPred_eq, he, mem_empty_iff_false, iff_false] using
        (show ¬ y^2 ≤ m by linarith [sq_nonneg y])
    rw [hset, measure_empty]
    change 0 = ENNReal.ofReal (2 * Real.sqrt m)
    simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hm)]

noncomputable def lensProfile (R r t u : ℝ) : ℝ :=
  2 * Real.sqrt (min (2*R*u - t*u^2) (2*r*(1-u) - t*(1-u)^2))

lemma lens_rescale {R r t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    2 * sliceHeight R r (R+r-t) (R-t*u) = Real.sqrt t * lensProfile R r t u := by
  unfold sliceHeight lensProfile
  have e1 : R^2 - (R-t*u)^2 = t*(2*R*u - t*u^2) := by ring
  have e2 : r^2 - (R-t*u-(R+r-t))^2 = t*(2*r*(1-u) - t*(1-u)^2) := by ring
  rw [e1, e2, ← mul_min_of_nonneg _ _ ht, Real.sqrt_mul ht]
  ring

lemma sliceHeight_zero_outside {R r t x : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hx : x ∉ Ioc (R-t) R) : sliceHeight R r (R+r-t) x = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  by_cases h : x ≤ R-t
  · apply (min_le_right _ _).trans
    nlinarith [mul_nonneg (show 0 ≤ R-t-x by linarith) (show 0 ≤ R-t-x+2*r by linarith)]
  · have hx' : R < x := lt_of_not_ge (fun hh => hx ⟨lt_of_not_ge h,hh⟩)
    apply (min_le_left _ _).trans
    nlinarith [mul_nonneg (sub_nonneg.mpr hx'.le) (show 0 ≤ x+R by linarith)]

lemma continuous_lensProfile (R r : ℝ) :
    Continuous (fun q : ℝ × ℝ => lensProfile R r q.1 q.2) := by
  unfold lensProfile
  fun_prop

lemma lens_real_rescaled {R r t : ℝ} (hR : 0 ≤ R) (hr : 0 ≤ r) (ht : 0 < t) :
    (volume (closedBall ((R+r-t : ℝ) : ℂ) r ∩ closedBall 0 R)).toReal
      = t * Real.sqrt t * ∫ u in (0:ℝ)..1, lensProfile R r t u := by
  let f := fun x => 2 * sliceHeight R r (R+r-t) x
  have hf : Continuous f := by unfold f sliceHeight; fun_prop
  rw [vertical_lens_volume R r _ hR hr, ← integral_toReal (hf.measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hnn (x : ℝ) : 0 ≤ 2 * sliceHeight R r (R+r-t) x := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  change (∫ x, (ENNReal.ofReal (2 * sliceHeight R r (R+r-t) x)).toReal) = _
  simp_rw [ENNReal.toReal_ofReal (hnn _)]
  change ∫ x, f x = _
  have hout : ∀ x ∉ Ioc (R-t) R, f x = 0 := by
    intro x hx
    dsimp [f]
    rw [sliceHeight_zero_outside hR hr hx, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← intervalIntegral.integral_of_le (by linarith : R-t ≤ R)]
  have he := intervalIntegral.integral_comp_sub_left f R (a := 0) (b := t)
  simp only [sub_zero] at he
  rw [← he]
  have he' := intervalIntegral.integral_comp_mul_left (fun x => f (R-x)) ht.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at he'
  have he'' : ∫ u in (0:ℝ)..1, f (R-t*u) = Real.sqrt t * ∫ u in (0:ℝ)..1, lensProfile R r t u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => lens_rescale ht.le u
  rw [he''] at he'
  field_simp at he'
  linarith

lemma integral_linear_cap {a b : ℝ} (hb : 0 < b) :
    ∫ u in (0:ℝ)..b, 2 * Real.sqrt (a*u) = b * (2 * Real.sqrt (a*b)) * (2/3) := by
  have he := intervalIntegral.integral_comp_mul_left (fun u => 2 * Real.sqrt (a*u)) hb.ne' (a:=0) (b:=1)
  simp only [mul_zero, mul_one, smul_eq_mul] at he
  have hrw : (∫ x in (0:ℝ)..1, 2 * Real.sqrt (a*(b*x))) =
      (2 * Real.sqrt (a*b)) * ∫ x in (0:ℝ)..1, x^(1/2:ℝ) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp only
    rw [← mul_assoc, Real.sqrt_mul' _ hx.1, ← Real.sqrt_eq_rpow]
    ring
  rw [hrw, integral_rpow (Or.inl (by norm_num))] at he
  norm_num at he
  field_simp at he
  rw [intervalIntegral.integral_const_mul]
  linarith

lemma integral_lensProfile_zero {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ u in (0:ℝ)..1, lensProfile R r 0 u =
      4 * Real.sqrt 2 / 3 * Real.sqrt (R*r/(R+r)) := by
  let b := r/(R+r)
  have hsum : 0 < R+r := by linarith
  have hb : 0 < b := div_pos hr hsum
  have hb' : b < 1 := (div_lt_one hsum).mpr (by linarith)
  have e : (R+r)*b = r := by dsimp [b]; field_simp
  have hrw : 2*r*(1-b) = 2*R*b := by linarith
  have hf : Continuous (lensProfile R r 0) :=
    (continuous_lensProfile R r).comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b 1)]
  have he1 : (∫ u in (0:ℝ)..b, lensProfile R r 0 u) = ∫ u in (0:ℝ)..b, 2 * Real.sqrt (2*R*u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hb.le] at hu
    have := mul_le_mul_of_nonneg_left hu.2 hsum.le
    simp [lensProfile, min_eq_left (show 2*R*u ≤ 2*r*(1-u) by linarith)]
  have he2 : (∫ u in b..1, lensProfile R r 0 u) = ∫ u in (0:ℝ)..(1-b), 2 * Real.sqrt (2*r*u) := by
    have he := intervalIntegral.integral_comp_sub_left (fun u => 2 * Real.sqrt (2*r*u)) 1 (a:=b) (b:=1)
    rw [sub_self] at he
    rw [← he]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hb'.le] at hu
    have := mul_le_mul_of_nonneg_left hu.1 hsum.le
    simp [lensProfile, min_eq_right (show 2*r*(1-u) ≤ 2*R*u by linarith)]
  rw [he1, he2, integral_linear_cap hb, integral_linear_cap (sub_pos.mpr hb'), hrw]
  have hrad : 2*R*b = 2*(R*r/(R+r)) := by dsimp [b]; ring
  rw [hrad, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

lemma tendsto_lens_real {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun t : ℝ => (volume (closedBall ((R+r-t : ℝ) : ℂ) r ∩ closedBall 0 R)).toReal /
      t^(3/2:ℝ)) (𝓝[>] 0) (𝓝 (4 * Real.sqrt 2 / 3 * Real.sqrt (R*r/(R+r)))) := by
  have hf : Continuous (fun t => ∫ u in (0:ℝ)..1, lensProfile R r t u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (continuous_lensProfile R r)
      continuous_const
  rw [← integral_lensProfile_zero hR hr]
  refine (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [lens_real_rescaled hR.le hr.le ht, show (3/2:ℝ) = 1 + 1/2 by norm_num,
    Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
  field_simp
lemma disc_volume_real {R : ℝ} (hR : 0 ≤ R) :
    (volume (closedBall (0:ℂ) R)).toReal = Real.pi*R^2 := by
  rw [Complex.volume_closedBall]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR, mul_comm]

lemma fr_disc_real {R : ℝ} (hR : 0 ≤ R) (r d : ℝ) :
    fr (closedBall 0 R) r (d:ℂ) =
    (volume (closedBall (d:ℂ) r ∩ closedBall 0 R)).toReal / (Real.pi*R^2) := by
  unfold fr overlap
  rw [ENNReal.toReal_div, disc_volume_real hR]

lemma tendsto_fr_disc {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun t : ℝ => fr (closedBall 0 R) r ((R+r-t:ℝ):ℂ) / t^(3/2:ℝ))
      (𝓝[>] 0) (𝓝 (4 * Real.sqrt 2 / 3 * Real.sqrt (R*r/(R+r)) / (Real.pi*R^2))) := by
  refine ((tendsto_lens_real hR hr).div_const _).congr fun t => ?_
  rw [fr_disc_real hR.le]; ring

lemma profile_integral_pos {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    0 < ∫ u in (0:ℝ)..1, lensProfile R r (R+r) u := by
  let u := R/(R+r)
  have hsum : 0 < R+r := by linarith
  have hu : 0 < u := div_pos hR hsum
  have hu' : u < 1 := (div_lt_one hsum).mpr (by linarith)
  have hu0 : (R+r)*u = R := by dsimp [u]; field_simp
  have hu1 : (R+r)*(1-u) = r := by linarith
  have h1 : 0 < 2*R*u - (R+r)*u^2 := by nlinarith [mul_pos hR hu, congrArg (· * u) hu0]
  have h2 : 0 < 2*r*(1-u) - (R+r)*(1-u)^2 := by
    nlinarith [mul_pos hr (sub_pos.mpr hu'), congrArg (· * (1-u)) hu1]
  have hf : Continuous (lensProfile R r (R+r)) :=
    (continuous_lensProfile R r).comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_pos zero_lt_one hf.continuousOn
    (fun _ _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    ⟨u, ⟨hu.le,hu'.le⟩, mul_pos (by norm_num) (Real.sqrt_pos.mpr (lt_min h1 h2))⟩

lemma disc_profile_lower {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo 0 (R+r)) :
    ((∫ u in (0:ℝ)..1, lensProfile R r (R+r) u) / (Real.pi*R^2)) * t^(3/2:ℝ) ≤
      fr (closedBall 0 R) r ((R+r-t:ℝ):ℂ) := by
  have hcont (z : ℝ) : Continuous (lensProfile R r z) :=
    (continuous_lensProfile R r).comp (continuous_const.prodMk continuous_id)
  have hm : (∫ u in (0:ℝ)..1, lensProfile R r (R+r) u) ≤ ∫ u in (0:ℝ)..1, lensProfile R r t u := by
    apply intervalIntegral.integral_mono_on zero_le_one ((hcont _).intervalIntegrable _ _)
      ((hcont _).intervalIntegrable _ _)
    intro u _
    unfold lensProfile
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.sqrt_le_sqrt (min_le_min (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg u)])
      (by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg (1-u))]))
  rw [fr_disc_real hR.le, lens_real_rescaled hR.le hr.le ht.1,
    show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add ht.1, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have H := mul_le_mul_of_nonneg_left hm (mul_nonneg ht.1.le (Real.sqrt_nonneg t))
  have D : 0 < Real.pi * R^2 := by positivity
  apply (le_div_iff₀ D).mpr
  convert H using 1 <;> field_simp

lemma disc_pol_rotate (R r d θ : ℝ) :
    fr (closedBall 0 R) r (pol 0 d θ) = fr (closedBall 0 R) r (d:ℂ) := by
  letI : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let e := Complex.orientation.rotation (θ : Real.Angle)
  have he (z : ℂ) : e z = ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) * z := by
    simp [e, Complex.rotation, Complex.exp_mul_I]
  have hpol : pol 0 d θ = e (d:ℂ) := by rw [he]; simp [pol, mul_comm]
  have hpre : e ⁻¹' (closedBall (e (d:ℂ)) r ∩ closedBall 0 R) =
      closedBall (d:ℂ) r ∩ closedBall 0 R := by
    ext z
    simp only [mem_preimage, mem_inter_iff, mem_closedBall]
    rw [e.dist_map]
    simp
  unfold fr overlap
  rw [hpol, ← e.measurePreserving.measure_preimage
    (measurableSet_closedBall.inter measurableSet_closedBall).nullMeasurableSet, hpre]

lemma norm_pol_zero (d θ : ℝ) (hd : 0 ≤ d) : ‖pol 0 d θ‖ = d := by
  simp [pol, Complex.ofReal_cos, Complex.ofReal_sin, Complex.norm_cos_add_sin_mul_I,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
theorem disc_limit (R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      (Real.pi*(R+r)^2-(expected (centerLaw (closedBall 0 R)) n r).toReal))
      atTop (𝓝 (CoverageAnswer.circleCoefficient R r)) := by
  let T := R+r
  let S := closedBall (0:ℂ) R
  let K := closedBall (0:ℂ) T
  let J := Ioo (-Real.pi) Real.pi
  have hT : 0 < T := add_pos hR hr
  have hS0 : volume S ≠ 0 := by
    change volume (closedBall (0:ℂ) R) ≠ 0
    exact fun h => by simpa [h, Real.pi_ne_zero, hR.ne'] using disc_volume_real hR.le
  have hSt : volume S ≠ ∞ := measure_closedBall_lt_top.ne
  have hKt : volume K ≠ ∞ := measure_closedBall_lt_top.ne
  let G := fun t : ℝ => 1 - fr S r ((T-t:ℝ):ℂ)
  have hG : Measurable G :=
    measurable_const.sub ((measurable_fr measurableSet_closedBall r).comp (by fun_prop))
  have hG0 (t : ℝ) : 0 ≤ G t := sub_nonneg.mpr (fr_le_one S hS0 hSt _ _)
  have hout (x : ℂ) (hx : x ∉ K) : overlap S r x = 0 := by
    have hem : closedBall x r ∩ S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hy1 := mem_closedBall.mp hy.1
      have hy2 := mem_closedBall.mp hy.2
      apply hx
      exact mem_closedBall.mpr ((dist_triangle x y 0).trans (by rw [dist_comm x y]; dsimp [T]; linarith))
    simp [overlap, hem]
  have hid (n : ℕ) :
      Real.pi*T^2 - (expected (centerLaw S) n r).toReal =
      ∫ θ in J, ∫ t in Ioo 0 T, G t ^ n * (T-t) := by
    rw [← disc_volume_real hT.le, deficit measurableSet_closedBall hS0 hSt r measurableSet_closedBall hKt hout]
    let F := fun z => (1 - fr S r z)^n
    have hF : Measurable F := (measurable_const.sub (measurable_fr measurableSet_closedBall r)).pow_const n
    have hbound (z) : |F z| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (fr_le_one S hS0 hSt r z)) n)]
      exact pow_le_one₀ (sub_nonneg.mpr (fr_le_one S hS0 hSt r z)) (sub_le_self _ (fr_nonneg S r z))
    rw [polar_flip F hF 1 hbound 0 K measurableSet_closedBall J measurableSet_Ioo T hT.le subset_rfl
      (by intro ρ θ hρ hθ; simp [K, mem_closedBall, dist_zero_right, norm_pol_zero _ _ hρ.le, hρ, J, hθ])]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ _
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t _
    simp [F, G, S, disc_pol_rotate]
  let c := (∫ u in (0:ℝ)..1, lensProfile R r T u) / (Real.pi*R^2)
  let b := 4 * Real.sqrt 2 / 3 * Real.sqrt (R*r/(R+r)) / (Real.pi*R^2)
  have hc : 0 < c := div_pos (profile_integral_pos hR hr) (by positivity)
  have hb : 0 < b := by dsimp [b]; positivity
  let ν : Measure ℝ := volume.restrict J
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,J]⟩
  have H := laplace_main ν (3/2) T T c (by norm_num) hT hc hT.le
    (fun _ => G) (fun _ t => T-t) (fun _ => b) (fun _ => T)
    (hG.comp measurable_snd) (measurable_const.sub measurable_snd)
    (fun _ t _ => hG0 t)
    (by
      intro θ t ht
      have he := disc_profile_lower hR hr ht
      have hex := Real.add_one_le_exp (-c*t^(3/2:ℝ))
      change 1 - fr S r ((T-t:ℝ):ℂ) ≤ _
      change c*t^(3/2:ℝ) ≤ fr S r ((T-t:ℝ):ℂ) at he
      linarith)
    (by intro θ t ht; rw [abs_of_pos (sub_pos.mpr ht.2)]; linarith [ht.1])
    (ae_of_all _ fun _ => by simpa [G, S, T, b] using tendsto_fr_disc hR hr)
    (ae_of_all _ fun _ => by
      simpa using (tendsto_const_nhds (x := T)).sub
        (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds))
  norm_num only [show (1/(3/2):ℝ) = 2/3 by norm_num] at H
  have hlim : (∫ θ, (∫ u in Ioi (0:ℝ), Real.exp (-b*u^(3/2:ℝ)) * T) ∂ν) =
      CoverageAnswer.circleCoefficient R r := by
    rw [integral_mul_const, integral_exp_neg_mul_rpow (by norm_num) hb]
    simp [ν,J, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (show 0 ≤ Real.pi - -Real.pi by linarith [Real.pi_pos]),
      CoverageAnswer.circleCoefficient, T, b, smul_eq_mul]
    ring_nf
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hlim] at H
  simpa only [hid, T, S, ν] using H
open scoped RealInnerProductSpace Pointwise

/-- Directions from the boundary point which enter the center region, truncated by the
limiting supporting line of the sampling disc. -/
def vertexSection (S : Set ℂ) (v e : ℂ) : Set ℂ :=
  {y | (∃ h : ℝ, 0 < h ∧ v + h • y ∈ S) ∧ -1 < (inner ℝ y e)}

private def zoomSection (S : Set ℂ) (v e : ℂ) (r t : ℝ) : Set ℂ :=
  {y | v + t • y ∈ S ∧ t * ‖y+e‖^2 ≤ 2*r*(1+(inner ℝ y e))}

private lemma zoom_disk {v e : ℂ} (he : ‖e‖ = 1) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (y : ℂ) :
    v + t • y ∈ closedBall (v+(r-t) • e) r ↔ t * ‖y+e‖^2 ≤ 2*r*(1+(inner ℝ y e)) := by
  rw [mem_closedBall, dist_eq_norm, add_sub_add_left_eq_sub, ← sq_le_sq₀ (norm_nonneg _) hr,
    norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, he, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht]
  simp only [mul_one, sq_abs]
  constructor <;> intro H <;> nlinarith only [H,ht, mul_pos ht (show 0 < 1 by norm_num)]

private lemma ray_shrink {S : Set ℂ} (hc : Convex ℝ S) {v y : ℂ} (hv : v ∈ S)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) (hu : v+u • y ∈ S) : v + t • y ∈ S := by
  have hu0 : 0 < u := ht.trans_le htu
  have h := hc.add_smul_sub_mem hv hu ⟨div_nonneg ht.le hu0.le, (div_le_one hu0).mpr htu⟩
  rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hu0.ne'] at h

private lemma zoom_anti {S : Set ℂ} (hc : Convex ℝ S) {v : ℂ} (hv : v ∈ S) (e : ℂ) (r : ℝ)
    {t u : ℝ} (ht : 0 < t) (htu : t ≤ u) :
    zoomSection S v e r u ⊆ zoomSection S v e r t := by
  intro y hy
  exact ⟨ray_shrink hc hv ht htu hy.1, (mul_le_mul_of_nonneg_right htu (sq_nonneg _)).trans hy.2⟩

private lemma zoom_vol (S : Set ℂ) (v e : ℂ) (he : ‖e‖ = 1) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    volume (zoomSection S v e r t) =
      ENNReal.ofReal (t⁻¹^2) * volume (closedBall (v+(r-t) • e) r ∩ S) := by
  let A := closedBall (v+(r-t) • e) r ∩ S
  have hset : zoomSection S v e r t = t⁻¹ • ((fun x => v+x) ⁻¹' A) := by
    ext y
    constructor
    · intro hy
      refine ⟨t • y, ⟨(zoom_disk he hr ht y).mpr hy.2, hy.1⟩, ?_⟩
      dsimp only
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
    · rintro ⟨z,hz,rfl⟩
      have hh : t • (t⁻¹ • z) = z := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      constructor
      · rw [hh]; exact hz.2
      · apply (zoom_disk he hr ht _).mp
        rw [hh]; exact hz.1
  rw [hset, Measure.addHaar_smul, Complex.finrank_real_complex, abs_of_nonneg (sq_nonneg _),
    measure_preimage_add]

theorem vertex_zoom_limit {S : Set ℂ} (hc : Convex ℝ S) {v : ℂ} (hv : v ∈ S) (e : ℂ)
    (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => ENNReal.ofReal (t⁻¹^2) * volume (closedBall (v+(r-t) • e) r ∩ S))
      (𝓝[>] 0) (𝓝 (volume (vertexSection S v e))) := by
  let F := fun q : ℝ => zoomSection S v e r (max 1 q)⁻¹
  have hpos (q : ℝ) : 0 < max 1 q := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hF : Monotone F := fun q l hql => zoom_anti hc hv e r (inv_pos.mpr (hpos l))
    (inv_anti₀ (hpos q) (max_le_max_left _ hql))
  have hs : (⋃ q, F q) =ᵐ[volume] vertexSection S v e := by
    filter_upwards [show ∀ᵐ y : ℂ ∂volume, y ≠ -e from by rw [ae_iff]; simp] with y hy
    apply propext
    constructor
    · intro h
      obtain ⟨q,hq⟩ := mem_iUnion.mp h
      have ht := inv_pos.mpr (hpos q)
      have hnorm : 0 < ‖y+e‖^2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa [add_eq_zero_iff_eq_neg] using hy))
      exact ⟨⟨_, ht, hq.1⟩, by nlinarith [hq.2, mul_pos ht hnorm]⟩
    · rintro ⟨⟨u,hu,hyu⟩, hy'⟩
      have hlim : Tendsto (fun q : ℝ => (max 1 q)⁻¹) atTop (𝓝 0) := by
        apply tendsto_inv_atTop_zero.congr'
        filter_upwards [eventually_ge_atTop (1:ℝ)] with q hq
        rw [max_eq_right hq]
      have hlim' := hlim.mul_const (‖y+e‖^2)
      rw [zero_mul] at hlim'
      obtain ⟨q,hq1,hq2⟩ := ((hlim.eventually (Iio_mem_nhds hu)).and
        (hlim'.eventually (Iio_mem_nhds (show 0 < 2*r*(1+(inner ℝ y e)) by nlinarith [mul_pos hr (show 0 < 1+(inner ℝ y e) by linarith)])))).exists
      exact mem_iUnion.mpr ⟨q, ray_shrink hc hv (inv_pos.mpr (hpos q)) (le_of_lt hq1) hyu, le_of_lt hq2⟩
  have H := (tendsto_measure_iUnion_atTop (μ := volume) hF).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  rw [measure_congr hs] at H
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually_ge_atTop (1:ℝ)] with t (ht : 0 < t) ht'
  change volume (zoomSection S v e r (max 1 t⁻¹)⁻¹) = _
  rw [max_eq_right ht', inv_inv, zoom_vol S v e he hr.le ht]

lemma vertex_zoom_fr {S : Set ℂ} (hc : Convex ℝ S) {v : ℂ} (hv : v ∈ S) {e : ℂ}
    (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) (hf : volume (vertexSection S v e) ≠ ∞) :
    Tendsto (fun t : ℝ => fr S r (v+(r-t) • e) / t^2) (𝓝[>] 0)
      (𝓝 ((volume (vertexSection S v e)).toReal / (volume S).toReal)) := by
  have H := ((ENNReal.tendsto_toReal hf).comp (vertex_zoom_limit hc hv e he hr)).div_const (volume S).toReal
  refine H.congr fun t => ?_
  simp only [Function.comp_apply, ENNReal.toReal_mul, fr,
    overlap, ENNReal.toReal_div]
  rw [ENNReal.toReal_ofReal (sq_nonneg t⁻¹)]
  simp only [div_eq_mul_inv, inv_pow]
  ring

lemma vertex_zoom_fr_top {S : Set ℂ} (hc : Convex ℝ S) (h0 : volume S ≠ 0) (ht : volume S ≠ ∞)
    {v : ℂ} (hv : v ∈ S) {e : ℂ} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r)
    (hi : volume (vertexSection S v e) = ∞) :
    Tendsto (fun t : ℝ => fr S r (v+(r-t) • e) / t^2) (𝓝[>] 0) atTop := by
  let V := fun t : ℝ => ENNReal.ofReal (t⁻¹^2) * volume (closedBall (v+(r-t) • e) r ∩ S)
  have hV : Tendsto V (𝓝[>] 0) (𝓝 ∞) := hi ▸ vertex_zoom_limit hc hv e he hr
  have hVf (t) : V t ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ht (measure_mono inter_subset_right))
  have hR : Tendsto (fun t => (V t).toReal) (𝓝[>] 0) atTop := by
    refine Filter.tendsto_atTop.mpr fun b => ?_
    have hh := hV.eventually (Ioi_mem_nhds (ENNReal.ofReal_lt_top (r := max 0 b)))
    filter_upwards [hh] with t ht'
    exact (le_max_right 0 b).trans ((ENNReal.ofReal_lt_iff_lt_toReal (le_max_left _ _) (hVf t)).mp ht').le
  have H := hR.atTop_mul_const (inv_pos.mpr (ENNReal.toReal_pos h0 ht))
  refine H.congr fun t => ?_
  simp only [V, ENNReal.toReal_mul, fr,
    overlap, ENNReal.toReal_div]
  rw [ENNReal.toReal_ofReal (sq_nonneg t⁻¹)]
  simp only [div_eq_mul_inv, inv_pow]
  ring

lemma face_exponential_bound {S : Set ℂ} (hc : Convex ℝ S) (h0 : volume S ≠ 0)
    (ht : volume S ≠ ∞) {v e : ℂ} (hv : v ∈ S) (he : ‖e‖ = 1)
    {D r t : ℝ} (hD : 0 < D) (hSD : S ⊆ closedBall v D) (hrD : r ≤ D) (htr : t ∈ Ioo 0 r) :
    1 - fr S r (v+(r-t) • e) ≤ Real.exp (-(D⁻¹^2) * t^(2:ℝ)) := by
  have hdist : dist (v+(r-t) • e) v ≤ r-t := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr htr.2)]
  have H := fr_ge_of_convex hc h0 ht hv hD hSD htr.1.le (htr.2.le.trans hrD) hdist
  have H' := Real.add_one_le_exp (-(D⁻¹^2) * t^(2:ℝ))
  rw [Real.rpow_two] at *
  rw [div_pow, div_eq_mul_inv, ← inv_pow] at H
  linarith
/-- A right triangle with intercepts `1/a` and `1/b`. -/
def quadrantTriangle (a b : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ a*z.re+b*z.im < 1}

lemma quadrantTriangle_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (volume (quadrantTriangle a b)).toReal = 1/(2*a*b) := by
  have hm : MeasurableSet (quadrantTriangle a b) := by
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
        (measurableSet_lt (show Measurable (fun z : ℂ => a*z.re+b*z.im) by fun_prop) measurable_const))
  rw [volume_by_vertical_slices _ hm]
  let I := Icc (0:ℝ) a⁻¹
  let f := fun x => (1-a*x)/b
  have hsl (x : ℝ) : volume {y : ℝ | (⟨x,y⟩:ℂ) ∈ quadrantTriangle a b} =
      I.indicator (fun x => ENNReal.ofReal (f x)) x := by
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      have he : {y : ℝ | (⟨x,y⟩:ℂ) ∈ quadrantTriangle a b} = Ico 0 (f x) := by
        ext y
        change (0 ≤ x ∧ 0 ≤ y ∧ a*x+b*y < 1) ↔ 0 ≤ y ∧ y < (1-a*x)/b
        rw [lt_div_iff₀ hb, and_iff_right hx.1]
        constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨h1, by linarith⟩
      rw [he, Real.volume_Ico, sub_zero]
    · rw [indicator_of_notMem hx]
      have he : {y : ℝ | (⟨x,y⟩:ℂ) ∈ quadrantTriangle a b} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y ⟨hx0,hy0,hxy⟩
        apply hx
        have hxy' : a*x+b*y < 1 := hxy
        refine ⟨hx0, ?_⟩
        rw [← one_div, le_div_iff₀ ha]
        nlinarith [mul_nonneg hb.le hy0]
      rw [he, measure_empty]
  simp_rw [hsl]
  rw [lintegral_indicator measurableSet_Icc]
  have hfm : Measurable f := by dsimp [f]; fun_prop
  rw [← integral_toReal (hfm.ennreal_ofReal.aemeasurable) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : (∫ x in I, (ENNReal.ofReal (f x)).toReal) = ∫ x in I, f x := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ENNReal.toReal_ofReal ?_
    apply div_nonneg _ hb.le
    have h := hx.2
    rw [← one_div, le_div_iff₀ ha] at h
    linarith
  rw [he]
  change ∫ x in Icc (0:ℝ) a⁻¹, (1-a*x)/b = _
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (inv_nonneg.mpr ha.le),
    intervalIntegral.integral_div, intervalIntegral.integral_sub (f := fun _ => 1) (g := fun x => a*x) (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp [smul_eq_mul]
  field_simp
  ring

lemma square_ray {s : ℝ} (hs : 0 < s) (y : ℂ) :
    (∃ h : ℝ, 0 < h ∧ (0:ℂ) + h • y ∈ CoveragePolygon.square s) ↔ 0 ≤ y.re ∧ 0 ≤ y.im := by
  simp only [zero_add]
  constructor
  · rintro ⟨h,hh,hy⟩
    simp only [CoveragePolygon.square, mem_ofPred_eq, mem_Icc, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hy
    change (0 ≤ h*y.re ∧ h*y.re ≤ s) ∧ (0 ≤ h*y.im ∧ h*y.im ≤ s) at hy
    exact ⟨nonneg_of_mul_nonneg_right hy.1.1 hh, nonneg_of_mul_nonneg_right hy.2.1 hh⟩
  · rintro ⟨hx,hy⟩
    let d := y.re+y.im+1
    have hd : 0 < d := by dsimp [d]; linarith
    refine ⟨s/d, div_pos hs hd, ?_⟩
    simp only [CoveragePolygon.square, mem_ofPred_eq, mem_Icc, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    change (0 ≤ s/d*y.re ∧ s/d*y.re ≤ s) ∧ (0 ≤ s/d*y.im ∧ s/d*y.im ≤ s)
    have h (x : ℝ) (hx : x ≤ d) : s/d*x ≤ s := by
      calc s/d*x ≤ s/d*d := mul_le_mul_of_nonneg_left hx (div_nonneg hs.le hd.le)
           _ = s := div_mul_cancel₀ _ hd.ne'
    exact ⟨⟨by positivity, h _ (by dsimp [d]; linarith)⟩, by positivity, h _ (by dsimp [d]; linarith)⟩

lemma square_vertex_section {s : ℝ} (hs : 0 < s) (a b : ℝ) :
    vertexSection (CoveragePolygon.square s) 0 (⟨-a,-b⟩ : ℂ) = quadrantTriangle a b := by
  ext y
  change ((∃ h : ℝ, 0 < h ∧ (0:ℂ) + h • y ∈ CoveragePolygon.square s) ∧
    -1 < inner ℝ y (⟨-a,-b⟩ : ℂ)) ↔ 0 ≤ y.re ∧ 0 ≤ y.im ∧ a*y.re+b*y.im < 1
  rw [square_ray hs, Complex.inner]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, neg_neg]
  constructor
  · rintro ⟨⟨hx,hy⟩,h⟩
    exact ⟨hx,hy,by linarith⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨⟨hx,hy⟩,by linarith⟩

lemma square_measurable (s : ℝ) : MeasurableSet (CoveragePolygon.square s) :=
  (measurableSet_Icc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Icc.preimage Complex.continuous_im.measurable)

lemma square_convex (s : ℝ) : Convex ℝ (CoveragePolygon.square s) :=
  ((convex_Icc 0 s).linear_preimage Complex.reLm).inter
    ((convex_Icc 0 s).linear_preimage Complex.imLm)

lemma square_volume (s : ℝ) : volume (CoveragePolygon.square s) = (ENNReal.ofReal s)^2 := by
  rw [volume_by_vertical_slices _ (square_measurable _)]
  have he (x : ℝ) : volume {y : ℝ | (⟨x,y⟩ : ℂ) ∈ CoveragePolygon.square s} =
      (Icc 0 s).indicator (fun _ => ENNReal.ofReal s) x := by
    change volume {y : ℝ | x ∈ Icc 0 s ∧ y ∈ Icc 0 s} = _
    by_cases h : x ∈ Icc 0 s <;> simp only [h, true_and, false_and, setOf_mem_eq,
      setOf_false, measure_empty, indicator_of_mem, indicator_of_notMem, Real.volume_Icc, sub_zero]
    exact (indicator_of_notMem h _).symm
  simp_rw [he]
  simp [lintegral_indicator measurableSet_Icc, Real.volume_Icc, pow_two]

lemma square_corner_probability {s r a b : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ha : 0 < a) (hb : 0 < b) (he : ‖(⟨-a,-b⟩ : ℂ)‖ = 1) :
    Tendsto (fun t : ℝ => fr (CoveragePolygon.square s) r ((r-t) • (⟨-a,-b⟩ : ℂ))/t^2)
      (𝓝[>] 0) (𝓝 (1/(2*a*b*s^2))) := by
  have hh : volume (quadrantTriangle a b) ≠ ∞ := by
    intro ht
    have H := quadrantTriangle_area ha hb
    rw [ht, ENNReal.toReal_top] at H
    exact (by positivity : 0 < 1/(2*a*b)).ne' H.symm
  have H := vertex_zoom_fr (square_convex s) (v:=0)
    (show (0:ℂ) ∈ CoveragePolygon.square s from ⟨⟨le_rfl,hs.le⟩,le_rfl,hs.le⟩)
    he hr (by rw [square_vertex_section hs]; exact hh)
  rw [square_vertex_section hs, quadrantTriangle_area ha hb, square_volume,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le, div_div] at H
  simpa only [zero_add] using H

lemma square_bottom_section {s x : ℝ} (hx : x ∈ Ioo 0 s) :
    vertexSection (CoveragePolygon.square s) (x:ℂ) (-Complex.I) = {y | y.im ∈ Ico 0 1} := by
  ext y
  have hdir : (∃ h : ℝ, 0 < h ∧ (x:ℂ)+h • y ∈ CoveragePolygon.square s) ↔ 0 ≤ y.im := by
    constructor
    · rintro ⟨h,hh,hy⟩
      have hy' := hy.2.1
      simp only [Complex.add_im, Complex.ofReal_im, Complex.smul_im, smul_eq_mul, zero_add] at hy'
      exact nonneg_of_mul_nonneg_right hy' hh
    · intro hy
      let d := |y.re|+|y.im|+1
      let m := min x (s-x)
      have hd : 0 < d := by dsimp [d]; positivity
      have hm : 0 < m := lt_min hx.1 (sub_pos.mpr hx.2)
      have hh := div_pos hm hd
      have hb (z : ℝ) (hz : z ≤ d) : m/d*z ≤ m := by
        calc m/d*z ≤ m/d*d := mul_le_mul_of_nonneg_left hz hh.le
             _ = m := div_mul_cancel₀ _ hd.ne'
      have h1 := hb y.re (by dsimp [d]; linarith [le_abs_self y.re, abs_nonneg y.im])
      have h2 := hb (-y.re) (by dsimp [d]; linarith [neg_le_abs y.re, abs_nonneg y.im])
      have h3 := hb y.im (by dsimp [d]; linarith [le_abs_self y.im, abs_nonneg y.re])
      have hm1 : m ≤ x := min_le_left _ _
      have hm2 : m ≤ s-x := min_le_right _ _
      refine ⟨m/d,hh,?_⟩
      simp only [CoveragePolygon.square, mem_ofPred_eq, mem_Icc, Complex.add_re, Complex.ofReal_re,
        Complex.add_im, Complex.ofReal_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, zero_add]
      exact ⟨⟨by linarith, by linarith⟩, mul_nonneg hh.le hy, by linarith [hx.1]⟩
  change (_ ∧ -1 < inner ℝ y (-Complex.I)) ↔ 0 ≤ y.im ∧ y.im < 1
  rw [hdir, Complex.inner]
  simp [Complex.mul_re]

lemma square_bottom_probability {s x r : ℝ} (hx : x ∈ Ioo 0 s) (hr : 0 < r) :
    Tendsto (fun t : ℝ => fr (CoveragePolygon.square s) r ((x:ℂ)+(r-t) • (-Complex.I)) /t^2)
      (𝓝[>] 0) atTop := by
  have hs : 0 < s := hx.1.trans hx.2
  apply vertex_zoom_fr_top (square_convex s)
  · rw [square_volume]; positivity
  · rw [square_volume]; finiteness
  · exact ⟨⟨hx.1.le,hx.2.le⟩,le_rfl,hs.le⟩
  · simp
  · exact hr
  rw [square_bottom_section hx]
  change volume (Complex.im ⁻¹' Ico 0 1) = ∞
  rw [volume_by_vertical_slices _ (measurableSet_Ico.preimage Complex.continuous_im.measurable)]
  change (∫⁻ _ : ℝ, volume (Ico (0:ℝ) 1)) = ∞
  simp [Real.volume_Ico]
/-- A boundary parametrization shared by flat sides and rounded vertex sectors. -/
noncomputable def faceGap (S : Set ℂ) (r : ℝ) (v e : ℝ → ℂ) (θ t : ℝ) : ℝ :=
  1 - fr S r (v θ + (r-t) • e θ)

lemma faceGap_measurable {S : Set ℂ} (hS : MeasurableSet S) (r : ℝ) {v e : ℝ → ℂ}
    (hv : Measurable v) (he : Measurable e) : Measurable (Function.uncurry (faceGap S r v e)) := by
  apply measurable_const.sub ((measurable_fr hS r).comp _)
  exact (hv.comp measurable_fst).add ((measurable_const.sub measurable_snd).smul (he.comp measurable_fst))

/-- The angular measure is restricted to the face in question. To satisfy the pointwise
hypotheses of the Laplace lemma, extend the parametrization by clamping at the endpoints. -/
theorem finite_face_limit {S : Set ℂ} (hS : MeasurableSet S) (hc : Convex ℝ S)
    (h0 : volume S ≠ 0) (ht : volume S ≠ ∞) {r D : ℝ} (hr : 0 < r) (hrD : r ≤ D)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (v e : ℝ → ℂ) (hvm : Measurable v) (hem : Measurable e)
    (hv : ∀ θ, v θ ∈ S) (he : ∀ θ, ‖e θ‖ = 1) (hD : ∀ θ, S ⊆ closedBall (v θ) D)
    (hfin : ∀ᵐ θ ∂ν, volume (vertexSection S (v θ) (e θ)) ≠ ∞)
    (hpos : ∀ᵐ θ ∂ν, volume (vertexSection S (v θ) (e θ)) ≠ 0) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ θ,
      (∫ t in Ioo 0 r, faceGap S r v e θ t ^ n * (r-t)) ∂ν) atTop
      (𝓝 (∫ θ, (((volume (vertexSection S (v θ) (e θ))).toReal / (volume S).toReal)^(-(1/2):ℝ)
        * Real.Gamma (3/2)) * r ∂ν)) := by
  let b := fun θ => (volume (vertexSection S (v θ) (e θ))).toReal / (volume S).toReal
  have hd := hr.trans_le hrD
  have H := laplace_main ν 2 r r (D⁻¹^2) (by norm_num) hr (by positivity) hr.le
    (faceGap S r v e) (fun _ t => r-t) b (fun _ => r) (faceGap_measurable hS r hvm hem)
    (measurable_const.sub measurable_snd) (fun θ t _ => sub_nonneg.mpr (fr_le_one _ h0 ht _ _))
    (fun θ _ ht' => face_exponential_bound hc h0 ht (hv θ) (he θ) hd (hD θ) hrD ht')
    (by intro θ t h; rw [abs_of_pos (sub_pos.mpr h.2)]; linarith [h.1])
    (by
      filter_upwards [hfin] with θ hf
      simpa only [faceGap, sub_sub_cancel, Real.rpow_two, b] using vertex_zoom_fr hc (hv θ) (he θ) hr hf)
    (ae_of_all _ fun _ => by
      simpa using (tendsto_const_nhds (x := r)).sub
        (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds))
  convert H using 2
  apply integral_congr_ae
  filter_upwards [hfin,hpos] with θ hf hp
  have hb : 0 < b θ := div_pos (ENNReal.toReal_pos hp hf) (ENNReal.toReal_pos h0 ht)
  rw [integral_mul_const, integral_exp_neg_mul_rpow (by norm_num) hb]
  norm_num [b]

theorem infinite_face_limit {S : Set ℂ} (hS : MeasurableSet S) (hc : Convex ℝ S)
    (h0 : volume S ≠ 0) (ht : volume S ≠ ∞) {r D : ℝ} (hr : 0 < r) (hrD : r ≤ D)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (v e : ℝ → ℂ) (hvm : Measurable v) (hem : Measurable e)
    (hv : ∀ θ, v θ ∈ S) (he : ∀ θ, ‖e θ‖ = 1) (hD : ∀ θ, S ⊆ closedBall (v θ) D)
    (hi : ∀ᵐ θ ∂ν, volume (vertexSection S (v θ) (e θ)) = ∞) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ θ,
      (∫ t in Ioo 0 r, faceGap S r v e θ t ^ n * 1) ∂ν) atTop (𝓝 0) := by
  have hd := hr.trans_le hrD
  apply laplace_zero ν 2 r 1 (D⁻¹^2) (by norm_num) hr (by positivity) zero_le_one _ (fun _ _ => 1)
    (faceGap_measurable hS r hvm hem) measurable_const
    (fun θ t _ => sub_nonneg.mpr (fr_le_one _ h0 ht _ _))
    (fun θ _ ht' => face_exponential_bound hc h0 ht (hv θ) (he θ) hd (hD θ) hrD ht')
    (by simp)
  filter_upwards [hi] with θ hf
  simpa only [faceGap, sub_sub_cancel, Real.rpow_two] using vertex_zoom_fr_top hc h0 ht (hv θ) (he θ) hr hf

theorem interior_limit {S : Set ℂ} (hS : MeasurableSet S) (hc : Convex ℝ S)
    (h0 : volume S ≠ 0) (ht : volume S ≠ ∞) {r D : ℝ} (hr : 0 < r) (hrD : r ≤ D)
    (hD : ∀ v ∈ S, S ⊆ closedBall v D) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ z in S, (1-fr S r z)^n) atTop (𝓝 0) := by
  let c := (r/D)^2
  have hc' : 0 < c := sq_pos_of_pos (div_pos hr (hr.trans_le hrD))
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) c hc').comp
    tendsto_natCast_atTop_atTop).mul_const (volume S).toReal
  rw [zero_mul] at hlim
  refine squeeze_zero (fun n => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (integral_nonneg (fun z => pow_nonneg (sub_nonneg.mpr (fr_le_one S h0 ht r z)) _))) ?_ hlim
  intro n
  have hint : (∫ z in S, (1-fr S r z)^n) ≤ (volume S).toReal * Real.exp (-c * n) := by
    have H : ∀ᵐ z ∂volume.restrict S, (1-fr S r z)^n ≤ Real.exp (-c * n) := by
      filter_upwards [ae_restrict_mem hS] with z hz
      have h := fr_ge_of_convex hc h0 ht hz (hr.trans_le hrD) (hD z hz) hr.le hrD
        (show dist z z ≤ r-r by simp)
      calc (1-fr S r z)^n ≤ (Real.exp (-c))^n :=
            pow_le_pow_left₀ (sub_nonneg.mpr (fr_le_one S h0 ht r z))
              (by linarith [Real.add_one_le_exp (-c)]) _
        _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
    have H' := integral_mono_of_nonneg
      (ae_of_all _ (fun z => pow_nonneg (sub_nonneg.mpr (fr_le_one S h0 ht r z)) n))
      (integrableOn_const ht) H
    simpa [Measure.real,smul_eq_mul] using H'
  change _ ≤ ((n:ℝ)^(1/2:ℝ) * Real.exp (-c*n)) * (volume S).toReal
  calc _ ≤ (n:ℝ)^(1/2:ℝ) * ((volume S).toReal * Real.exp (-c*n)) :=
            mul_le_mul_of_nonneg_left hint (Real.rpow_nonneg (Nat.cast_nonneg _) _)
       _ = _ := by ring
lemma square_angle_gamma :
    (∫ θ in Ioo 0 (Real.pi/2), Real.sqrt (Real.cos θ) * Real.sqrt (Real.sin θ)) =
      (Real.Gamma (3/4))^2 / Real.sqrt Real.pi := by
  let f := fun x : ℝ => Real.sqrt x * Real.exp (-x^2)
  let g := fun x : ℝ => x^2 * Real.exp (-x^2)
  let h := fun θ : ℝ => Real.sqrt (Real.cos θ) * Real.sqrt (Real.sin θ)
  let J := Ioo (-Real.pi) Real.pi
  let K := Ioo 0 (Real.pi/2)
  have hpi := Real.pi_pos
  have hf : (∫ x, f x) = 1/2 * Real.Gamma (3/4) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (f := f) (by intro x hx; simp [f,Real.sqrt_eq_zero_of_nonpos (not_lt.mp hx)])]
    have H := integral_rpow_mul_exp_neg_rpow (p:=2) (q:=1/2) (by norm_num) (by norm_num)
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, f, show ((1/2:ℝ)+1)/2 = 3/4 by norm_num] using H
  have hg : (∫ x in Ioi 0, g x) = Real.sqrt Real.pi / 4 := by
    have H := integral_rpow_mul_exp_neg_rpow (p:=2) (q:=2) (by norm_num) (by norm_num)
    have hGamma := Real.Gamma_add_one (s:=1/2) (by norm_num)
    rw [Real.Gamma_one_half_eq] at hGamma
    change (∫ x in Ioi 0, x^2 * Real.exp (-x^2)) = _
    simp only [Real.rpow_two] at H
    rw [H, show ((2:ℝ)+1)/2 = 1/2+1 by norm_num, hGamma]
    ring
  have hang : (∫ θ in J, h θ) = ∫ θ in K, h θ := by
    have hsub : K ⊆ J := fun θ hθ => ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [← Set.inter_eq_left.mpr hsub, ← Measure.restrict_restrict (show MeasurableSet K from measurableSet_Ioo),
      ← integral_indicator (show MeasurableSet K from measurableSet_Ioo)]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    by_cases hk : θ ∈ K
    · rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hk]
      by_cases h0 : θ ≤ 0
      · simp [h, Real.sqrt_eq_zero_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 hθ.1.le)]
      · have hh : Real.pi/2 ≤ θ := le_of_not_gt (fun hl => hk ⟨lt_of_not_ge h0, hl⟩)
        simp [h, Real.sqrt_eq_zero_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hh (by linarith [hθ.2]))]
  have H := integral_comp_polarCoord_symm (fun p : ℝ × ℝ => f p.1 * f p.2)
  rw [Measure.volume_eq_prod, integral_prod_mul, hf, polarCoord_target] at H
  have he : (∫ p in Ioi 0 ×ˢ J, p.1 • (f (polarCoord.symm p).1 * f (polarCoord.symm p).2)
      ∂(volume.prod volume)) = (∫ ρ in Ioi 0, g ρ) * ∫ θ in J, h θ := by
    rw [← setIntegral_prod_mul]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hρ : 0 ≤ p.1 := (show 0 < p.1 from hp.1).le
    rw [polarCoord_symm_apply]
    dsimp [f,g,h]
    rw [Real.sqrt_mul hρ, Real.sqrt_mul hρ]
    rw [show -(p.1 * Real.cos p.2)^2 = -p.1^2 * Real.cos p.2^2 by ring,
      show -(p.1 * Real.sin p.2)^2 = -p.1^2 * Real.sin p.2^2 by ring]
    have hsum : -p.1^2 * Real.cos p.2^2 + -p.1^2 * Real.sin p.2^2 = -p.1^2 := by
      nlinarith [congrArg (p.1^2 * ·) (Real.sin_sq_add_cos_sq p.2)]
    have hex := congrArg Real.exp hsum
    rw [Real.exp_add] at hex
    calc _ = p.1 * (Real.sqrt p.1)^2 * (Real.exp (-p.1^2 * Real.cos p.2^2) *
          Real.exp (-p.1^2 * Real.sin p.2^2)) * (Real.sqrt (Real.cos p.2) * Real.sqrt (Real.sin p.2)) := by
            ring
      _ = _ := by rw [Real.sq_sqrt hρ,hex]; ring
  rw [he,hg,hang] at H
  apply (eq_div_iff (Real.sqrt_pos.mpr hpi).ne').mpr
  change (∫ θ in K, h θ) * Real.sqrt Real.pi = _
  linarith
lemma square_radius {s D : ℝ} (hs : 0 < s) (hD : 2*s ≤ D) {v : ℂ}
    (hv : v ∈ CoveragePolygon.square s) : CoveragePolygon.square s ⊆ closedBall v D := by
  intro z hz
  have H (a b : ℝ) (ha : a ∈ Icc 0 s) (hb : b ∈ Icc 0 s) : (a-b)^2 ≤ s^2 := by
    have H' := mul_nonneg (show 0 ≤ s-(a-b) by linarith [ha.2,hb.1])
      (show 0 ≤ s+(a-b) by linarith [ha.1,hb.2])
    nlinarith
  apply closedBall_subset_closedBall hD
  rw [mem_closedBall,Complex.dist_eq_re_im,Real.sqrt_le_left (by positivity)]
  nlinarith [H z.re v.re hz.1 hv.1,H z.im v.im hz.2 hv.2,sq_nonneg s]

noncomputable def lowerCornerDir (θ : ℝ) : ℂ := ⟨-Real.cos θ,-Real.sin θ⟩

lemma lowerCornerDir_norm (θ : ℝ) : ‖lowerCornerDir θ‖ = 1 := by
  have H := Complex.sq_norm (lowerCornerDir θ)
  rw [Complex.normSq_apply] at H
  dsimp [lowerCornerDir] at H ⊢
  nlinarith [Real.sin_sq_add_cos_sq θ,norm_nonneg (⟨-Real.cos θ,-Real.sin θ⟩ : ℂ)]

lemma square_corner_limit {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ θ in Ioo 0 (Real.pi/2), ∫ t in Ioo 0 r,
      (1-fr (CoveragePolygon.square s) r ((r-t) • lowerCornerDir θ))^n * (r-t))
      atTop (𝓝 (Real.sqrt 2 * r * s * (Real.Gamma (3/4))^2 / 2)) := by
  let S := CoveragePolygon.square s
  let ν : Measure ℝ := volume.restrict (Ioo 0 (Real.pi/2))
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have h0 : volume S ≠ 0 := by rw [square_volume]; positivity
  have ht : volume S ≠ ∞ := by rw [square_volume]; finiteness
  have hv : (0:ℂ) ∈ S := ⟨⟨le_rfl,hs.le⟩,le_rfl,hs.le⟩
  have hD (θ : ℝ) : S ⊆ closedBall (0:ℂ) (r+2*s) := square_radius hs (by linarith) hv
  have ha (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi/2)) : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos],hθ.2⟩
  have hb (θ : ℝ) (hθ : θ ∈ Ioo 0 (Real.pi/2)) : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,Real.pi_pos])
  have hvol (θ) (hθ : θ ∈ Ioo 0 (Real.pi/2)) :
      (volume (vertexSection S 0 (lowerCornerDir θ))).toReal = 1/(2*Real.cos θ*Real.sin θ) := by
    rw [show vertexSection S 0 (lowerCornerDir θ) = _ from square_vertex_section hs _ _]
    exact quadrantTriangle_area (ha θ hθ) (hb θ hθ)
  have he (θ) (hθ : θ ∈ Ioo 0 (Real.pi/2)) :
      0 < (volume (vertexSection S 0 (lowerCornerDir θ))).toReal := by
    rw [hvol θ hθ]; exact one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (ha θ hθ)) (hb θ hθ))
  have hm : Measurable lowerCornerDir := by
    exact Complex.measurableEquivRealProd.symm.measurable.comp
      ((Real.continuous_cos.neg.measurable).prodMk (Real.continuous_sin.neg.measurable))
  have H := finite_face_limit (square_measurable s) (square_convex s) h0 ht hr
    (show r ≤ r+2*s by linarith) ν (fun _ => 0) lowerCornerDir measurable_const hm (fun _ => hv)
    lowerCornerDir_norm hD
    (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=Real.pi/2))]
          with θ hθ; exact (ENNReal.toReal_pos_iff.mp (he θ hθ)).2.ne)
    (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=Real.pi/2))]
          with θ hθ; exact (ENNReal.toReal_pos_iff.mp (he θ hθ)).1.ne')
  simp only [faceGap, zero_add] at H
  convert H using 2
  have hΓ := Real.Gamma_add_one (s:=1/2) (by norm_num)
  rw [Real.Gamma_one_half_eq] at hΓ
  have hcalc : (∫ θ, ((volume (vertexSection S 0 (lowerCornerDir θ))).toReal / (volume S).toReal)^(-(1/2):ℝ)
          * Real.Gamma (3/2) * r ∂ν) =
      ((Real.sqrt 2*s)*(Real.sqrt Real.pi/2)*r) * ∫ θ in Ioo 0 (Real.pi/2),
        Real.sqrt (Real.cos θ) * Real.sqrt (Real.sin θ) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    dsimp only
    have hcθ := ha θ hθ
    have hsθ := hb θ hθ
    rw [hvol θ hθ,show (volume S).toReal = _ from congrArg ENNReal.toReal (square_volume s),ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.le,
      Real.rpow_neg (by positivity : 0 ≤ 1/(2*Real.cos θ*Real.sin θ)/s^2), ← Real.sqrt_eq_rpow,
      show (3/2:ℝ) = 1/2+1 by norm_num,hΓ]
    rw [div_div,one_div,Real.sqrt_inv,inv_inv,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.cos θ*Real.sin θ),
      Real.sqrt_mul (by positivity : 0 ≤ 2*Real.cos θ),Real.sqrt_mul (by norm_num),Real.sqrt_sq hs.le]
    ring
  rw [hcalc, square_angle_gamma]
  field_simp

lemma square_edge_limit {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ x in Ioo 0 s, ∫ t in Ioo 0 r,
      (1-fr (CoveragePolygon.square s) r ((x:ℂ)+(r-t) • (-Complex.I)))^n)
      atTop (𝓝 0) := by
  let ν : Measure ℝ := volume.restrict (Ioo 0 s)
  let v : ℝ → ℂ := fun x => (max 0 (min x s) : ℝ)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hv (θ) : v θ ∈ CoveragePolygon.square s :=
    ⟨⟨le_max_left _ _,max_le hs.le (min_le_right _ _)⟩,le_rfl,hs.le⟩
  have h0 : volume (CoveragePolygon.square s) ≠ 0 := by rw [square_volume]; positivity
  have ht : volume (CoveragePolygon.square s) ≠ ∞ := by rw [square_volume]; finiteness
  have hv' (x) (hx : x ∈ Ioo 0 s) : v x = (x:ℂ) := by simp [v,min_eq_left hx.2.le,max_eq_right hx.1.le]
  have H := infinite_face_limit (square_measurable s) (square_convex s) h0 ht hr
    (show r ≤ r+2*s by linarith) ν v (fun _ => -Complex.I) (by dsimp [v]; fun_prop) measurable_const hv
    (by simp) (fun θ => square_radius hs (by linarith) (hv θ)) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=s))] with x hx
      rw [hv' x hx,square_bottom_section hx]
      change volume (Complex.im ⁻¹' Ico 0 1) = ∞
      rw [volume_by_vertical_slices _ (measurableSet_Ico.preimage Complex.continuous_im.measurable)]
      change (∫⁻ _ : ℝ, volume (Ico (0:ℝ) 1)) = ∞
      simp [Real.volume_Ico])
  apply H.congr fun n => ?_
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  simp [faceGap,hv' x hx]
noncomputable def squareTurn (s : ℝ) (z : ℂ) : ℂ := ⟨s-z.im,z.re⟩

lemma squareTurn_isometry (s : ℝ) : Isometry (squareTurn s) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [Complex.dist_eq_re_im,Complex.dist_eq_re_im]
  unfold squareTurn
  congr 1
  dsimp only
  ring

lemma squareTurn_iter_iso (s : ℝ) (n : ℕ) : Isometry ((squareTurn s)^[n]) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp (squareTurn_isometry s)

lemma squareTurn_preserving (s : ℝ) : MeasurePreserving (squareTurn s) := by
  letI : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  let e := Complex.orientation.rotation ((Real.pi/2 : ℝ) : Real.Angle)
  have he (z : ℂ) : e z = Complex.I*z := by
    simp [e, Complex.rotation, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h : squareTurn s = (fun z : ℂ => (s:ℂ)+z) ∘ e := by
    funext z
    apply Complex.ext <;> simp [squareTurn,he, Function.comp, Complex.I_mul_re, Complex.I_mul_im,sub_eq_add_neg]
  rw [h]
  exact (measurePreserving_add_left volume (s:ℂ)).comp e.measurePreserving

lemma squareTurn_mem (s : ℝ) (z : ℂ) :
    squareTurn s z ∈ CoveragePolygon.square s ↔ z ∈ CoveragePolygon.square s := by
  change ((0 ≤ s-z.im ∧ s-z.im ≤ s) ∧ (0 ≤ z.re ∧ z.re ≤ s)) ↔ _
  change _ ↔ (0 ≤ z.re ∧ z.re ≤ s) ∧ (0 ≤ z.im ∧ z.im ≤ s)
  constructor <;> rintro ⟨⟨h1,h2⟩,h3,h4⟩ <;> exact ⟨⟨by linarith, by linarith⟩,by linarith,by linarith⟩

lemma squareTurn_fr (s r : ℝ) (z : ℂ) :
    fr (CoveragePolygon.square s) r (squareTurn s z) = fr (CoveragePolygon.square s) r z := by
  have he : squareTurn s ⁻¹' (closedBall (squareTurn s z) r ∩ CoveragePolygon.square s) =
      closedBall z r ∩ CoveragePolygon.square s := by
    ext y
    simp only [mem_preimage,mem_inter_iff,mem_closedBall,(squareTurn_isometry s).dist_eq,squareTurn_mem]
  unfold fr overlap
  rw [← (squareTurn_preserving s).measure_preimage
    (measurableSet_closedBall.inter (square_measurable s)).nullMeasurableSet, he]

def bottomStrip (s r : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 s ∧ z.im ∈ Ico (-r) 0}
def cornerDisk (r : ℝ) : Set ℂ := {z | z.re < 0 ∧ z.im < 0 ∧ ‖z‖ ≤ r}
def bottomCell (s r : ℝ) := bottomStrip s r ∪ cornerDisk r
def squareShell (s r : ℝ) (j : Fin 4) := (squareTurn s)^[j.val] ⁻¹' bottomCell s r
def roundedSquare (s r : ℝ) := CoveragePolygon.square s ∪ ⋃ j, squareShell s r j

lemma squareShell_dir {s r : ℝ} (hs : 0 ≤ s) (j : Fin 4) {z : ℂ} (hz : z ∈ squareShell s r j) :
    ((squareTurn s)^[j.val] z).im < 0 ∧ ((squareTurn s)^[j.val] z).re ≤ s := by
  rcases hz with h | h
  · exact ⟨h.2.2,h.1.2⟩
  · exact ⟨h.2.1,h.1.le.trans hs⟩

lemma squareShell_disjoint {s r : ℝ} (hs : 0 ≤ s) :
    Pairwise (fun i j => Disjoint (squareShell s r i) (squareShell s r j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hi hj
  have h1 := squareShell_dir hs i hi
  have h2 := squareShell_dir hs j hj
  fin_cases i <;> fin_cases j <;> norm_num [Function.iterate_succ_apply',squareTurn] at h1 h2 hij <;> grind

lemma squareShell_base_disjoint {s r : ℝ} (hs : 0 ≤ s) :
    Disjoint (CoveragePolygon.square s) (⋃ j, squareShell s r j) := by
  rw [Set.disjoint_left]
  intro z hz hzz
  obtain ⟨j,hj⟩ := mem_iUnion.mp hzz
  have h1 := squareShell_dir hs j hj
  change (0 ≤ z.re ∧ z.re ≤ s) ∧ (0 ≤ z.im ∧ z.im ≤ s) at hz
  fin_cases j <;> norm_num [Function.iterate_succ_apply',squareTurn] at h1 <;> grind

lemma square_covered_subset {s r : ℝ} (hr : 0 ≤ r) {z w : ℂ} (hw : w ∈ CoveragePolygon.square s)
    (hz : dist z w ≤ r) : z ∈ roundedSquare s r := by
  by_cases h : z ∈ CoveragePolygon.square s
  · exact Or.inl h
  right
  have hex : ∃ j : Fin 4, ((squareTurn s)^[j.val] z).im < 0 ∧ ((squareTurn s)^[j.val] z).re ≤ s := by
    by_contra! hno
    have H0 := hno 0
    have H1 := hno 1
    have H2 := hno 2
    have H3 := hno 3
    norm_num [Function.iterate_succ_apply',squareTurn] at H0 H1 H2 H3
    change ¬ ((0 ≤ z.re ∧ z.re ≤ s) ∧ (0 ≤ z.im ∧ z.im ≤ s)) at h
    have hs := hw.1.1.trans hw.1.2
    grind
  obtain ⟨j,hj⟩ := hex
  refine mem_iUnion.mpr ⟨j,?_⟩
  let Z := (squareTurn s)^[j.val] z
  let W := (squareTurn s)^[j.val] w
  have hW : W ∈ CoveragePolygon.square s := by
    suffices ∀ n : ℕ, (squareTurn s)^[n] w ∈ CoveragePolygon.square s from this _
    intro n
    induction n with
    | zero => exact hw
    | succ n ih => rw [Function.iterate_succ_apply',squareTurn_mem]; exact ih
  have hd : dist Z W ≤ r := by simpa only [Z,W,(squareTurn_iter_iso s j.val).dist_eq] using hz
  rw [Complex.dist_eq_re_im,Real.sqrt_le_left hr] at hd
  change Z.im < 0 ∧ Z.re ≤ s at hj
  change Z ∈ bottomStrip s r ∪ cornerDisk r
  by_cases hZ : 0 ≤ Z.re
  · left
    refine ⟨⟨hZ,hj.2⟩, ?_, hj.1⟩
    have hw0 : 0 ≤ W.im := hW.2.1
    nlinarith [sq_nonneg (Z.re-W.re),sq_nonneg W.im,mul_nonpos_of_nonpos_of_nonneg hj.1.le hw0]
  · right
    refine ⟨lt_of_not_ge hZ,hj.1,?_⟩
    rw [← sq_le_sq₀ (norm_nonneg _) hr,Complex.sq_norm,Complex.normSq_apply]
    have hw0 : 0 ≤ W.im := hW.2.1
    have hw1 : 0 ≤ W.re := hW.1.1
    nlinarith [sq_nonneg W.im,sq_nonneg W.re,mul_nonpos_of_nonpos_of_nonneg hj.1.le hw0,
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hZ) hw1]

lemma bottomStrip_measurable (s r : ℝ) : MeasurableSet (bottomStrip s r) :=
  (measurableSet_Icc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable)

lemma cornerDisk_measurable (r : ℝ) : MeasurableSet (cornerDisk r) :=
  (measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
    ((measurableSet_lt Complex.continuous_im.measurable measurable_const).inter
      (measurableSet_le continuous_norm.measurable measurable_const))

lemma bottomCell_measurable (s r : ℝ) : MeasurableSet (bottomCell s r) :=
  (bottomStrip_measurable s r).union (cornerDisk_measurable r)

lemma shell_measurable (s r : ℝ) (j : Fin 4) : MeasurableSet (squareShell s r j) :=
  (bottomCell_measurable s r).preimage ((squareTurn_iter_iso s j.val).continuous.measurable)

lemma rounded_measurable (s r : ℝ) : MeasurableSet (roundedSquare s r) :=
  (square_measurable s).union (MeasurableSet.iUnion (shell_measurable s r))

lemma bottom_finite {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : volume (bottomCell s r) ≠ ∞ := by
  apply ne_top_of_le_ne_top (measure_closedBall_lt_top (x:=(0:ℂ)) (r:=s+r)).ne (measure_mono _)
  intro z hz
  rw [mem_closedBall, dist_zero_right]
  rcases hz with h | h
  · have hx : z.re ∈ Icc 0 s := h.1
    have hy : z.im ∈ Ico (-r) 0 := h.2
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg hs.le hr.le),Complex.sq_norm, Complex.normSq_apply]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hs.le hx.1),
      mul_nonneg (show 0 ≤ r+z.im by linarith [hy.1]) (show 0 ≤ r-z.im by linarith [hy.2]),mul_pos hs hr]
  · linarith [h.2.2]

lemma shell_finite {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (j : Fin 4) : volume (squareShell s r j) ≠ ∞ := by
  unfold squareShell
  rw [((squareTurn_preserving s).iterate j.val).measure_preimage (bottomCell_measurable s r).nullMeasurableSet]
  exact bottom_finite hs hr
lemma cornerDisk_integral {r : ℝ} (hr : 0 < r) (F : ℂ → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ z, |F z| ≤ C) :
    ∫ z in cornerDisk r, F z = ∫ θ in Ioo 0 (Real.pi/2), ∫ t in Ioo 0 r,
      F ((r-t) • lowerCornerDir θ) * (r-t) := by
  let A := (fun z : ℂ => -z) ⁻¹' cornerDisk r
  have hm : MeasurableSet A := (cornerDisk_measurable r).preimage measurable_neg
  have hpre := (LinearIsometryEquiv.neg ℝ (E:=ℂ)).measurePreserving.setIntegral_preimage_emb
    (MeasurableEquiv.neg ℂ).measurableEmbedding F (cornerDisk r)
  change (∫ z in A, F (-z)) = _ at hpre
  rw [← hpre]
  let J := Ioo 0 (Real.pi/2)
  have hpi := Real.pi_pos
  have hchar (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      pol 0 ρ θ ∈ A ↔ ρ ∈ Ioc 0 r ∧ θ ∈ J := by
    change ((-(pol 0 ρ θ)).re < 0 ∧ (-(pol 0 ρ θ)).im < 0 ∧ ‖-(pol 0 ρ θ)‖ ≤ r) ↔ _
    rw [norm_neg,norm_pol_zero ρ θ hρ.le]
    simp only [pol, zero_add,Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im,
      zero_mul,mul_zero,mul_one,add_zero,zero_add,sub_zero,neg_lt_zero,mul_pos_iff_of_pos_left hρ]
    change (0 < Real.cos θ ∧ 0 < Real.sin θ ∧ ρ ≤ r) ↔ (0 < ρ ∧ ρ ≤ r) ∧ 0 < θ ∧ θ < Real.pi/2
    constructor
    · rintro ⟨hc,hs,h⟩
      exact ⟨⟨hρ,h⟩,lt_of_not_ge (fun hh => hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le hh hθ.1.le)),
        lt_of_not_ge (fun hh => hc.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le hh (by linarith [hθ.2])))⟩
    · rintro ⟨⟨_,h⟩,hs,hc⟩
      exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith,hc⟩,Real.sin_pos_of_pos_of_lt_pi hs (by linarith),h⟩
  rw [polar_flip (fun z => F (-z)) (hF.comp measurable_neg) C (fun z => hC _) 0 A hm J
    measurableSet_Ioo r hr.le (fun θ hθ => ⟨by linarith [hθ.1],by linarith [hθ.2]⟩) hchar]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ _
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  have he : -(pol 0 (r-t) θ) = (r-t) • lowerCornerDir θ := by
    apply Complex.ext <;> simp [pol,lowerCornerDir,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin] <;> ring
  dsimp only
  rw [he]

lemma bottomStrip_integral {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (F : ℂ → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ z, |F z| ≤ C) :
    ∫ z in bottomStrip s r, F z =
      ∫ x in Ioo 0 s, ∫ t in Ioo 0 r, F ((x:ℂ)+(r-t) • (-Complex.I)) := by
  let e := Complex.measurableEquivRealProd.symm
  have H := (MeasurePreserving.symm Complex.measurableEquivRealProd Complex.volume_preserving_equiv_real_prod).setIntegral_preimage_emb
    e.measurableEmbedding F (bottomStrip s r)
  change (∫ p in Icc 0 s ×ˢ Ico (-r) 0, F (e p)) = _ at H
  rw [← H, Measure.volume_eq_prod]
  have hi : IntegrableOn (fun p : ℝ × ℝ => F (e p)) (Icc 0 s ×ˢ Ico (-r) 0) (volume.prod volume) := by
    apply Measure.integrableOn_of_bounded (M:=C)
    · rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (by simp) (by simp)
    · exact (hF.comp e.measurable).aestronglyMeasurable
    · exact ae_of_all _ (fun z => (Real.norm_eq_abs _).symm ▸ hC _)
  rw [setIntegral_prod _ hi,integral_Icc_eq_integral_Ioc,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  have he (t : ℝ) : (x:ℂ)+(r-t) • (-Complex.I) = e (x,t+(-r)) := by
    apply Complex.ext <;> simp [e,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> ring
  simp_rw [he]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_comp_add_right (fun y => F (e (x,y))) (-r),
    intervalIntegral.integral_of_le (by linarith)]
  simp only [zero_add,add_neg_cancel]
  exact integral_Ico_eq_integral_Ioc

lemma squareShells_finite {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : volume (⋃ j, squareShell s r j) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun j _ => shell_finite hs hr j))
    (measure_iUnion_fintype_le volume _)

lemma rounded_finite {s r : ℝ} (hs : 0 < s) (hr : 0 < r) : volume (roundedSquare s r) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨by rw [square_volume]; finiteness,squareShells_finite hs hr⟩)
    (measure_union_le _ _)

lemma rounded_integral {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (F : ℂ → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ z, |F z| ≤ C) (hturn : ∀ z, F (squareTurn s z) = F z) :
    ∫ z in roundedSquare s r, F z = (∫ z in CoveragePolygon.square s, F z) +
      4*((∫ x in Ioo 0 s, ∫ t in Ioo 0 r, F ((x:ℂ)+(r-t) • (-Complex.I))) +
      ∫ θ in Ioo 0 (Real.pi/2), ∫ t in Ioo 0 r, F ((r-t) • lowerCornerDir θ) * (r-t)) := by
  have hi {A : Set ℂ} (ha : volume A ≠ ∞) : IntegrableOn F A := Measure.integrableOn_of_bounded ha
    hF.aestronglyMeasurable (ae_of_all _ fun z => (Real.norm_eq_abs _).symm ▸ hC z)
  have he (n : ℕ) (z : ℂ) : F ((squareTurn s)^[n] z) = F z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',hturn,ih]
  have hcell (j : Fin 4) : (∫ z in squareShell s r j, F z) = ∫ z in bottomCell s r, F z := by
    have H := ((squareTurn_preserving s).iterate j.val).setIntegral_preimage_emb
      (squareTurn_iter_iso s j.val).isClosedEmbedding.measurableEmbedding F (bottomCell s r)
    simpa only [he,squareShell] using H
  have hdis : Disjoint (bottomStrip s r) (cornerDisk r) := Set.disjoint_left.mpr
    (fun z hz hc => (not_lt.mpr hz.1.1) hc.1)
  have hbot : (∫ z in bottomCell s r, F z) = (∫ z in bottomStrip s r, F z) + ∫ z in cornerDisk r, F z :=
    setIntegral_union hdis (cornerDisk_measurable r)
      (hi (ne_top_of_le_ne_top (bottom_finite hs hr) (measure_mono subset_union_left)))
      (hi (ne_top_of_le_ne_top (bottom_finite hs hr) (measure_mono subset_union_right)))
  unfold roundedSquare
  rw [setIntegral_union (squareShell_base_disjoint hs.le) (MeasurableSet.iUnion (shell_measurable s r))
    (hi (by rw [square_volume]; finiteness)) (hi (squareShells_finite hs hr)),
    Measure.restrict_iUnion (squareShell_disjoint hs.le) (shell_measurable s r),Measure.sum_fintype,
    integral_finset_sum_measure (fun j _ => hi (shell_finite hs hr j))]
  simp_rw [hcell,hbot,bottomStrip_integral hs hr F hF C hC,cornerDisk_integral hr F hF C hC]
  simp [mul_add]

lemma rounded_area {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    (volume (roundedSquare s r)).toReal = s^2+4*s*r+Real.pi*r^2 := by
  have H := rounded_integral hs hr (fun _ => 1) measurable_const 1 (by simp) (by simp)
  have ht : (∫ t in Ioo 0 r, r-t) = r^2/2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_sub (f:=fun _ => r) (g:=fun t => t) (continuous_const.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    simp [smul_eq_mul]; ring
  simp only [one_mul,ht, setIntegral_const,smul_eq_mul,Measure.real,square_volume,Real.volume_Ioo,
    ENNReal.toReal_pow,sub_zero,ENNReal.toReal_ofReal hs.le,ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi / 2 by positivity),mul_one] at H
  rw [H]; ring

theorem square_limit (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
      (s^2+4*s*r+Real.pi*r^2-(expected (centerLaw (CoveragePolygon.square s)) n r).toReal))
      atTop (𝓝 (2*Real.sqrt 2*r*s*(Real.Gamma (3/4))^2)) := by
  let S := CoveragePolygon.square s
  have h0 : volume S ≠ 0 := by rw [square_volume]; positivity
  have ht : volume S ≠ ∞ := by rw [square_volume]; finiteness
  have hi := interior_limit (square_measurable s) (square_convex s) h0 ht hr (D:=r+2*s)
    (by linarith) (fun _ hv => square_radius hs (by linarith) hv)
  have H := hi.add (((square_edge_limit hs hr).add (square_corner_limit hs hr)).const_mul 4)
  convert H.congr (f₂ := fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
      (s^2+4*s*r+Real.pi*r^2-(expected (centerLaw S) n r).toReal)) (fun n => ?_) using 2
  · ring
  · rw [← rounded_area hs hr, deficit (square_measurable s) h0 ht r (rounded_measurable s r) (rounded_finite hs hr)
      (by
        intro z hz
        have hem : closedBall z r ∩ S = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro w hw
          exact hz (square_covered_subset hr.le hw.2 ((dist_comm _ _).le.trans (mem_closedBall.mp hw.1)))
        dsimp [S] at hem
        simp [overlap,hem]) n]
    rw [rounded_integral hs hr (fun z => (1-fr (CoveragePolygon.square s) r z)^n) ((measurable_const.sub (measurable_fr (square_measurable s) r)).pow_const n)
      1 (fun z => by
        change |(1-fr S r z)^n| ≤ 1
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (fr_le_one S h0 ht _ _)) _)]
        exact pow_le_one₀ (sub_nonneg.mpr (fr_le_one S h0 ht _ _)) (sub_le_self _ (fr_nonneg _ _ _)))
      (by intro z; rw [squareTurn_fr])]
    ring
open CoverageRegularPolygon

lemma regular_angle {k : ℕ} (hk : 3 ≤ k) : 0 < angle k ∧ angle k < Real.pi/2 := by
  have hk' : (2:ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  have hk0 : (0:ℝ) < k := by linarith
  constructor
  · exact div_pos Real.pi_pos hk0
  · rw [angle,div_lt_div_iff₀ hk0 (by norm_num)]
    nlinarith [mul_pos (show 0 < (k:ℝ)-2 by linarith) Real.pi_pos]

lemma regular_dir_exp (t : ℝ) : direction t = Complex.exp ((t:ℂ)*Complex.I) := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  apply Complex.ext <;> simp only [direction,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring

lemma regular_vertex_pow {k : ℕ} (R : ℝ) (j : Fin k) :
    vertex k R j = (R:ℂ) * Complex.exp (2*(Real.pi:ℂ)*Complex.I/k)^j.val := by
  rw [vertex,regular_dir_exp,← Complex.exp_nat_mul]
  change (R:ℂ) * _ = _
  congr 2
  push_cast [angle]
  ring

lemma regular_zero_mem {k : ℕ} (hk : 3 ≤ k) (R : ℝ) : (0:ℂ) ∈ polygon k R := by
  let ζ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/k)
  have hζ := Complex.isPrimitiveRoot_exp k (by omega)
  have hsum : ∑ j : Fin k, vertex k R j = 0 := by
    simp_rw [regular_vertex_pow]
    rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range,hζ.geom_sum_eq_zero (by omega),mul_zero]
  have h := (convex_convexHull ℝ (range (vertex k R))).centerMass_mem
    (t:=Finset.univ) (w:=fun _ => (1:ℝ)) (z:=vertex k R) (by simp) (by simp; omega)
    (fun j _ => subset_convexHull ℝ _ (mem_range_self j))
  simpa [Finset.centerMass,hsum,polygon] using h

lemma regular_vertex_zero {k : ℕ} (hk : 3 ≤ k) (R : ℝ) :
    (R:ℂ) ∈ polygon k R := by
  have h := subset_convexHull ℝ (range (vertex k R)) (mem_range_self (⟨0,by omega⟩ : Fin k))
  rw [regular_vertex_pow] at h
  simpa [polygon] using h

lemma regular_halfplane {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 ≤ R) {z : ℂ}
    (hz : z ∈ polygon k R) :
    Real.cos (angle k)*z.re + Real.sin (angle k)*z.im ≤ R*Real.cos (angle k) := by
  let a := angle k
  let P := {z : ℂ | Real.cos a*z.re + Real.sin a*z.im ≤ R*Real.cos a}
  have hconv : Convex ℝ P :=
    (convex_Iic (R*Real.cos a)).linear_preimage ((Real.cos a) • Complex.reLm + (Real.sin a) • Complex.imLm)
  apply (convexHull_min (t:=P) _ hconv) hz
  rintro _ ⟨j,rfl⟩
  have ha := regular_angle hk
  have hka : (k:ℝ)*a = Real.pi := by dsimp [a,angle]; field_simp
  have hangle : Real.cos (2*((j.val:ℝ)*a)-a) ≤ Real.cos a := by
    by_cases hj : j.val = 0
    · simp [hj]
    have hj0 : (1:ℝ) ≤ j.val := by exact_mod_cast (show 1 ≤ j.val by omega)
    have hj1 : (j.val:ℝ) ≤ (k:ℝ)-1 := by
      have h : (j.val:ℝ)+1 ≤ k := by exact_mod_cast j.isLt
      linarith
    let u := 2*((j.val:ℝ)*a)-a
    have hu : a ≤ u := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_right hj0 ha.1.le]
    have hu' : u ≤ 2*Real.pi-a := by dsimp [u]; nlinarith [mul_le_mul_of_nonneg_right hj1 ha.1.le]
    change Real.cos u ≤ Real.cos a
    by_cases h : u ≤ Real.pi
    · exact Real.strictAntiOn_cos.antitoneOn ⟨ha.1.le,by linarith [ha.2,Real.pi_pos]⟩ ⟨ha.1.le.trans hu,h⟩ hu
    · rw [← Real.cos_two_pi_sub u]
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨ha.1.le,by linarith [ha.2,Real.pi_pos]⟩
      · constructor <;> linarith [show 0<a from ha.1]
      · linarith
  rw [Real.cos_sub] at hangle
  change Real.cos a*(vertex k R j).re + Real.sin a*(vertex k R j).im ≤ R*Real.cos a
  simp only [vertex, Complex.smul_re,Complex.smul_im,smul_eq_mul,direction]
  change Real.cos a*(R*Real.cos (2*((j.val:ℝ)*a))) + Real.sin a*(R*Real.sin (2*((j.val:ℝ)*a))) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hangle hR]

lemma regular_conj_mem {k : ℕ} (hk : 3 ≤ k) (R : ℝ) {z : ℂ} (hz : z ∈ polygon k R) :
    (starRingEnd ℂ) z ∈ polygon k R := by
  let f := Complex.conjLIE.toLinearEquiv.toLinearMap
  have H : f '' (polygon k R) ⊆ polygon k R := by
    rw [polygon,f.image_convexHull]
    apply convexHull_min _ (convex_convexHull _ _)
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    by_cases hj : j.val = 0
    · have h' : vertex k R j = (R:ℂ) := by simp [regular_vertex_pow,hj]
      rw [h']
      simpa [f,polygon] using regular_vertex_zero hk R
    let l : Fin k := ⟨k-j.val,by omega⟩
    have H := subset_convexHull ℝ (range (vertex k R)) (mem_range_self l)
    convert H using 1 <;> try rfl
    have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hangle : 2*((l.val:ℝ)*angle k) = 2*Real.pi - 2*((j.val:ℝ)*angle k) := by
      dsimp [l,angle]
      rw [Nat.cast_sub j.isLt.le]
      field_simp
    change (starRingEnd ℂ) (vertex k R j) = vertex k R l
    apply Complex.ext <;> simp only [vertex,Complex.smul_re,Complex.smul_im,smul_eq_mul,direction,
      Complex.conj_re,Complex.conj_im,hangle,Real.cos_two_pi_sub,Real.sin_two_pi_sub] <;> ring
  exact H (mem_image_of_mem f hz)

lemma regular_halfplane_neg {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 ≤ R) {z : ℂ}
    (hz : z ∈ polygon k R) :
    Real.cos (angle k)*z.re - Real.sin (angle k)*z.im ≤ R*Real.cos (angle k) := by
  simpa [sub_eq_add_neg] using regular_halfplane hk hR (regular_conj_mem hk R hz)

lemma regular_neighbour {k : ℕ} (hk : 3 ≤ k) (R : ℝ) :
    (⟨R*Real.cos (2*angle k), R*Real.sin (2*angle k)⟩:ℂ) ∈ polygon k R := by
  have h := subset_convexHull ℝ (range (vertex k R)) (mem_range_self (⟨1,by omega⟩ : Fin k))
  convert h using 1 <;> try rfl
  apply Complex.ext <;> simp [vertex,direction]

lemma regular_neighbour_neg {k : ℕ} (hk : 3 ≤ k) (R : ℝ) :
    (⟨R*Real.cos (2*angle k), -(R*Real.sin (2*angle k))⟩:ℂ) ∈ polygon k R :=
  regular_conj_mem hk R (regular_neighbour hk R)
/-- A linear image of the positive quadrant gives coordinates along the two rays of a vertex. -/
noncomputable def rayMap (u w : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  Complex.reLm.smulRight u + Complex.imLm.smulRight w

lemma rayMap_apply (u w z : ℂ) : rayMap u w z = z.re • u + z.im • w := rfl

lemma rayMap_det (u w : ℂ) :
    (rayMap u w).det = u.re*w.im - u.im*w.re := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, rayMap, Complex.basisOneI, mul_comm]

lemma two_ray_entry {S : Set ℂ} (hc : Convex ℝ S) {v u w : ℂ}
    (hv : v ∈ S) {d : ℝ} (hd : 0 < d) (hu : v+d • u ∈ S) (hw : v+d • w ∈ S)
    {z : ℂ} (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) :
    ∃ t : ℝ, 0 < t ∧ v+t • rayMap u w z ∈ S := by
  let m := z.re+z.im+1
  have hm : 0 < m := by dsimp [m]; linarith
  let b := z.im/m
  let a := z.re/(z.re+1)
  have h1 : b ∈ Icc 0 1 := ⟨div_nonneg hy hm.le,(div_le_one hm).mpr (by dsimp [m]; linarith)⟩
  have hx1 : 0 < z.re+1 := by linarith
  have h2 : a ∈ Icc 0 1 := ⟨div_nonneg hx hx1.le,(div_le_one hx1).mpr (by linarith)⟩
  have h3 := hc.add_smul_sub_mem hv hu h2
  have h4 := hc.add_smul_sub_mem h3 hw h1
  refine ⟨d/m,div_pos hd hm,?_⟩
  convert h4 using 1
  rw [rayMap_apply]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,a,b]
  all_goals field_simp; dsimp [m]; ring

lemma raySection_image {S : Set ℂ} (hc : Convex ℝ S) {v u w e : ℂ} (hv : v ∈ S)
    {d : ℝ} (hd : 0 < d) (hu : v+d • u ∈ S) (hw : v+d • w ∈ S)
    (hcone : ∀ z ∈ S, ∃ p : ℂ, 0 ≤ p.re ∧ 0 ≤ p.im ∧ z-v = rayMap u w p) :
    vertexSection S v e = rayMap u w '' quadrantTriangle (-(inner ℝ u e)) (-(inner ℝ w e)) := by
  ext y
  constructor
  · rintro ⟨⟨t,ht,hty⟩,he⟩
    obtain ⟨p,hp,hq,h⟩ := hcone _ hty
    rw [add_sub_cancel_left] at h
    refine ⟨t⁻¹ • p,?_,?_⟩
    · change 0 ≤ (t⁻¹ • p).re ∧ 0 ≤ (t⁻¹ • p).im ∧ _ < 1
      simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul]
      refine ⟨mul_nonneg (inv_nonneg.mpr ht.le) hp,mul_nonneg (inv_nonneg.mpr ht.le) hq,?_⟩
      have hh := congrArg (fun z => inner ℝ z e) h
      simp only [rayMap_apply, real_inner_smul_left,inner_add_left] at hh
      field_simp
      nlinarith [mul_pos ht (show 0 < 1 + inner ℝ y e by linarith)]
    · rw [map_smul,← h,smul_smul,inv_mul_cancel₀ ht.ne',one_smul]
  · rintro ⟨p,hp,rfl⟩
    refine ⟨two_ray_entry hc hv hd hu hw hp.1 hp.2.1,?_⟩
    rw [rayMap_apply,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith [hp.2.2]

noncomputable def edgeUp (a : ℝ) : ℂ := ⟨-Real.sin a,Real.cos a⟩
noncomputable def edgeDown (a : ℝ) : ℂ := ⟨-Real.sin a,-Real.cos a⟩

lemma regular_ray_image {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    vertexSection (polygon k R) (R:ℂ) (direction θ) =
    rayMap (edgeUp (angle k)) (edgeDown (angle k)) ''
      quadrantTriangle (Real.sin (angle k-θ)) (Real.sin (angle k+θ)) := by
  let a := angle k
  have ha := regular_angle hk
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,Real.pi_pos])
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩
  let d := 2*R*Real.sin a
  have hd : 0 < d := by dsimp [d]; positivity
  have hUp : (R:ℂ)+d • edgeUp a ∈ polygon k R := by
    convert regular_neighbour hk R using 1
    apply Complex.ext <;> simp only [edgeUp, d,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,Complex.ofReal_re, Complex.ofReal_im,zero_add,Real.sin_two_mul,Real.cos_two_mul] <;>
      dsimp only [a] at * <;> nlinarith [congrArg (R * ·) (Real.sin_sq_add_cos_sq (angle k))]
  have hDown : (R:ℂ)+d • edgeDown a ∈ polygon k R := by
    convert regular_neighbour_neg hk R using 1
    apply Complex.ext <;> simp only [edgeDown,d,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,Complex.ofReal_re,Complex.ofReal_im,zero_add,Real.sin_two_mul,Real.cos_two_mul] <;>
      dsimp only [a] at * <;> nlinarith [congrArg (R * ·) (Real.sin_sq_add_cos_sq (angle k))]
  have hA := raySection_image (convex_convexHull ℝ _) (regular_vertex_zero hk R) (e:=direction θ)
    hd hUp hDown (by
      intro z hz
      have hp := regular_halfplane hk hR.le hz
      have hm := regular_halfplane_neg hk hR.le hz
      let x := ((R-z.re)/Real.sin a + z.im/Real.cos a)/2
      let y := ((R-z.re)/Real.sin a - z.im/Real.cos a)/2
      refine ⟨⟨x,y⟩,?_,?_,?_⟩
      · change 0 ≤ ((R-z.re)/Real.sin a + z.im/Real.cos a)/2
        apply div_nonneg _ (by norm_num)
        rw [div_add_div _ _ hs.ne' hc.ne']
        apply div_nonneg _ (mul_pos hs hc).le
        change Real.cos a*z.re - Real.sin a*z.im ≤ R*Real.cos a at hm
        linarith
      · change 0 ≤ ((R-z.re)/Real.sin a - z.im/Real.cos a)/2
        apply div_nonneg _ (by norm_num)
        rw [div_sub_div _ _ hs.ne' hc.ne']
        apply div_nonneg _ (mul_pos hs hc).le
        change Real.cos a*z.re + Real.sin a*z.im ≤ R*Real.cos a at hp
        linarith
      · apply Complex.ext <;> simp only [rayMap_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
          Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,edgeUp,edgeDown,x,y]
        all_goals field_simp; ring)
  unfold polygon
  rw [hA]
  congr 2 <;> simp [Complex.inner,Complex.mul_re,edgeUp,edgeDown,direction,Real.sin_sub,Real.sin_add,a] <;> ring

lemma regular_vertex_area {k : ℕ} (hk : 3 ≤ k) {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Ioo 0 (angle k)) :
    (volume (vertexSection (polygon k R) (R:ℂ) (direction θ))).toReal =
    Real.sin (2*angle k)/(2*(Real.sin (angle k)^2-Real.sin θ^2)) := by
  let a := angle k
  have ha := regular_angle hk
  have h1 : 0 < Real.sin (angle k-θ) := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.2)
    (by linarith [ha.2,hθ.1,Real.pi_pos])
  have h2 : 0 < Real.sin (angle k+θ) := Real.sin_pos_of_pos_of_lt_pi (add_pos ha.1 hθ.1)
    (by linarith [ha.2,hθ.2])
  have hs : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,Real.pi_pos])
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩
  rw [regular_ray_image hk hR,Measure.addHaar_image_linearMap,rayMap_det,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),quadrantTriangle_area h1 h2]
  change |(-Real.sin a)*(-Real.cos a)-(Real.cos a)*(-Real.sin a)| * (1/(2*Real.sin (a-θ)*Real.sin (a+θ))) =
    Real.sin (2*a)/(2*(Real.sin a^2-Real.sin θ^2))
  have hid : Real.sin (a-θ)*Real.sin (a+θ) = Real.sin a^2-Real.sin θ^2 := by
    rw [Real.sin_add,Real.sin_sub]
    nlinarith [congrArg (Real.sin a^2 * ·) (Real.sin_sq_add_cos_sq θ),
      congrArg (· * Real.sin θ^2) (Real.sin_sq_add_cos_sq a)]
  rw [← hid,Real.sin_two_mul,abs_of_nonneg (by nlinarith [mul_pos hs hc])]
  ring
noncomputable def rot (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  letI : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  Complex.orientation.rotation (θ : Real.Angle)

lemma rot_mul (θ : ℝ) (z : ℂ) : rot θ z = direction θ * z := by
  rw [regular_dir_exp]
  simp [rot,Complex.rotation]

lemma dir_add (a b : ℝ) : direction (a+b) = direction a * direction b := by
  simp only [regular_dir_exp,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma rot_add (a b : ℝ) (z : ℂ) : rot (a+b) z = rot a (rot b z) := by
  simp only [rot_mul,dir_add,mul_assoc]

lemma dir_zero : direction 0 = 1 := by simp [regular_dir_exp]

lemma dir_neg (a : ℝ) : direction (-a) = (starRingEnd ℂ) (direction a) := by
  apply Complex.ext <;> simp [direction]

lemma pol_dir (ρ θ : ℝ) : pol 0 ρ θ = ρ • direction θ := by
  apply Complex.ext <;> simp [pol,direction,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]

lemma regular_rotation_image {k : ℕ} (hk : 3 ≤ k) (R : ℝ) :
    rot (2*angle k) '' polygon k R = polygon k R := by
  let e := rot (2*angle k)
  let ζ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/k)
  have he (z) : e z = ζ*z := by
    rw [show e z = direction (2*angle k)*z from rot_mul _ _,regular_dir_exp]
    congr 2
    push_cast [angle]
    ring
  have hz : ζ^k = 1 := (Complex.isPrimitiveRoot_exp k (by omega)).pow_eq_one
  have hk0 : k ≠ 0 := by omega
  have hstep (i j : Fin k) (h : j.val = (i.val+1)%k) : e (vertex k R i) = vertex k R j := by
    simp only [he,regular_vertex_pow]
    change ζ * ((R:ℂ)*ζ^i.val) = (R:ℂ)*ζ^j.val
    by_cases hlt : i.val+1 < k
    · rw [h,Nat.mod_eq_of_lt hlt,pow_succ]; ring
    · have heq : i.val+1 = k := by omega
      rw [h,heq,Nat.mod_self,pow_zero,mul_one]
      calc _ = (R:ℂ)*ζ^(i.val+1) := by rw [pow_succ]; ring
           _ = _ := by rw [heq,hz,mul_one]
  have himg : e '' range (vertex k R) = range (vertex k R) := by
    ext z
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨⟨(i.val+1)%k,Nat.mod_lt _ (by omega)⟩,(hstep _ _ rfl).symm⟩
    · rintro ⟨j,rfl⟩
      let i : Fin k := ⟨if j.val = 0 then k-1 else j.val-1, by split <;> omega⟩
      refine ⟨vertex k R i,mem_range_self _,hstep _ _ ?_⟩
      by_cases hj : j.val = 0
      · simp [i,hj,Nat.sub_add_cancel (by omega : 1 ≤ k)]
      · simp [i,hj,Nat.sub_add_cancel (by omega : 1 ≤ j.val),Nat.mod_eq_of_lt j.isLt]
  change e.toLinearEquiv.toLinearMap '' convexHull ℝ _ = convexHull ℝ _
  rw [LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ) himg

lemma regular_fr_rotation {k : ℕ} (hk : 3 ≤ k) (R r : ℝ) (z : ℂ) :
    fr (polygon k R) r (rot (2*angle k) z) = fr (polygon k R) r z := by
  let e := rot (2*angle k)
  have hm : MeasurableSet (polygon k R) := ((finite_range _).isCompact_convexHull ℝ).measurableSet
  have hp : e ⁻¹' polygon k R = polygon k R := by
    conv_lhs => rw [← regular_rotation_image hk R]
    exact Set.preimage_image_eq _ e.injective
  have hpre : e ⁻¹' (closedBall (e z) r ∩ polygon k R) = closedBall z r ∩ polygon k R := by
    rw [preimage_inter,hp]
    congr 1
    ext y
    simp only [mem_preimage,mem_closedBall,e.dist_map]
  unfold fr overlap
  change (volume (closedBall (e z) r ∩ polygon k R) / _).toReal = _
  rw [← e.measurePreserving.measure_preimage (measurableSet_closedBall.inter hm).nullMeasurableSet,hpre]

lemma regular_fr_conj {k : ℕ} (hk : 3 ≤ k) (R r : ℝ) (z : ℂ) :
    fr (polygon k R) r ((starRingEnd ℂ) z) = fr (polygon k R) r z := by
  let e := Complex.conjLIE
  have hm : MeasurableSet (polygon k R) := ((finite_range _).isCompact_convexHull ℝ).measurableSet
  have hp : e ⁻¹' polygon k R = polygon k R := by
    ext y
    constructor
    · intro h
      simpa [e] using regular_conj_mem hk R h
    · exact regular_conj_mem hk R
  have hpre : e ⁻¹' (closedBall (e z) r ∩ polygon k R) = closedBall z r ∩ polygon k R := by
    rw [preimage_inter,hp]
    congr 1
    ext y
    simp only [mem_preimage,mem_closedBall,e.dist_map]
  unfold fr overlap
  change (volume (closedBall (e z) r ∩ polygon k R) / _).toReal = _
  rw [← e.measurePreserving.measure_preimage (measurableSet_closedBall.inter hm).nullMeasurableSet,hpre]
def halfWedge (k : ℕ) : Set ℂ := {z | 0 < z.im ∧ (rot (-(angle k)) z).im < 0}

lemma halfWedge_measurable (k : ℕ) : MeasurableSet (halfWedge k) :=
  (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    (measurableSet_lt (Complex.continuous_im.measurable.comp (rot _).continuous.measurable) measurable_const)

lemma rot_pol (a ρ θ : ℝ) : rot a (pol 0 ρ θ) = pol 0 ρ (a+θ) := by
  simp only [pol_dir,map_smul,rot_mul,dir_add]

lemma halfWedge_pol {k : ℕ} (hk : 3 ≤ k) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    pol 0 ρ θ ∈ halfWedge k ↔ θ ∈ Ioo 0 (angle k) := by
  change (0 < (pol 0 ρ θ).im ∧ (rot _ (pol 0 ρ θ)).im < 0) ↔ _
  rw [rot_pol,pol_dir,pol_dir]
  have hneg (x : ℝ) : ρ*x < 0 ↔ x < 0 := by
    constructor
    · intro H; exact lt_of_not_ge (fun hx => H.not_ge (mul_nonneg hρ.le hx))
    · exact mul_neg_of_pos_of_neg hρ
  simp only [direction,Complex.smul_im,smul_eq_mul,mul_pos_iff_of_pos_left hρ,hneg]
  have ha := regular_angle hk
  constructor
  · rintro ⟨hs,hd⟩
    have hpos : 0 < θ := lt_of_not_ge (fun hh => hs.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le hh hθ.1.le))
    refine ⟨hpos,lt_of_not_ge fun hh => hd.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2,ha.1]))⟩
  · intro h
    refine ⟨Real.sin_pos_of_pos_of_lt_pi h.1 hθ.2,?_⟩
    rw [show -(angle k)+θ = -(angle k-θ) by ring,Real.sin_neg]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h.2) (by linarith [ha.2,h.1,Real.pi_pos]))

lemma angle_fold {k : ℕ} (hk : 3 ≤ k) (g : ℝ → ℝ) (hi : ∀ a b, IntervalIntegrable g volume a b)
    (hp : Function.Periodic g (2*angle k)) (he : ∀ θ, g (-θ) = g θ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, g θ) = 2*(k:ℝ)*∫ θ in Ioo 0 (angle k), g θ := by
  let a := angle k
  have ha := (regular_angle hk).1
  have hka : (k:ℝ)*(2*a) = 2*Real.pi := by dsimp [a,angle]; field_simp
  have hper : Function.Periodic g (2*Real.pi) := by
    rw [← hka]
    simpa only [nsmul_eq_mul] using hp.nsmul k
  have hseg (n : ℕ) : (∫ θ in (0:ℝ)..(n:ℝ)*(2*a), g θ) = n*∫ θ in (0:ℝ)..2*a, g θ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← intervalIntegral.integral_add_adjacent_intervals
        (hi 0 ((n:ℝ)*(2*a))) (hi _ _),ih,hp.intervalIntegral_add_eq ((n:ℝ)*(2*a)) 0,zero_add]
      ring
  have h2 : (∫ θ in (0:ℝ)..2*a, g θ) = 2*∫ θ in (0:ℝ)..a, g θ := by
    have H := hp.intervalIntegral_add_eq 0 (-a)
    rw [zero_add,show -a+2*angle k = a by dsimp [a]; ring] at H
    rw [H,← intervalIntegral.integral_add_adjacent_intervals (hi (-a) 0) (hi 0 a)]
    have H' := intervalIntegral.integral_comp_neg g (a:=0) (b:=a)
    simp only [neg_zero,he] at H'
    linarith
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le ha.le]
  have H := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi+2*Real.pi = Real.pi by ring,zero_add] at H
  rw [H,← hka,hseg,h2]
  ring

lemma regular_fundamental_integral {k : ℕ} (hk : 3 ≤ k) {B : ℝ} (hB : 0 < B)
    (F : ℂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ z, |F z| ≤ C)
    (hrot : ∀ z, F (rot (2*angle k) z) = F z) (hconj : ∀ z, F ((starRingEnd ℂ) z) = F z) :
    (∫ z in closedBall 0 B, F z) =
      2*(k:ℝ)*∫ z in closedBall 0 B ∩ halfWedge k, F z := by
  let I := Ioc 0 B
  let g := fun θ => ∫ ρ in I, ρ * F (pol 0 ρ θ)
  have hg : Measurable g :=
    (measurable_snd.mul (hF.comp (continuous_pol 0).measurable)).stronglyMeasurable.integral_prod_right'
      (ν:=volume.restrict I) |>.measurable
  have hb (θ) : ‖g θ‖ ≤ (volume I).toReal*(B*C) := by
    have H := norm_integral_le_of_norm_le (f:=fun ρ => ρ * F (pol 0 ρ θ)) (integrableOn_const (μ:=volume) (s:=I) (C:=B*C) (by simp [I])) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (show MeasurableSet I from measurableSet_Ioc)] with ρ hρ
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos hρ.1]
      exact mul_le_mul hρ.2 (hC (pol 0 ρ θ)) (abs_nonneg _) hB.le)
    simpa [Measure.real,smul_eq_mul] using H
  have hi (a b) : IntervalIntegrable g volume a b := by
    rw [intervalIntegrable_iff]
    exact Measure.integrableOn_of_bounded (by simp) hg.aestronglyMeasurable (ae_of_all _ hb)
  have hp : Function.Periodic g (2*angle k) := by
    intro θ
    dsimp [g]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro ρ _
    simp only [add_comm θ,← rot_pol,hrot]
  have he (θ) : g (-θ) = g θ := by
    dsimp [g]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro ρ _
    have hc : pol 0 ρ (-θ) = (starRingEnd ℂ) (pol 0 ρ θ) := by
      rw [pol_dir,pol_dir,dir_neg]; simp
    simp only [hc,hconj]
  have hu : Ioo (0:ℝ) (angle k) ⊆ Ioo (-Real.pi) Real.pi := fun _ h => ⟨by linarith [h.1,Real.pi_pos],
    by linarith [h.2,(regular_angle hk).2,Real.pi_pos]⟩
  rw [polar_gen F hF C hC 0 _ measurableSet_closedBall I (Ioo (-Real.pi) Real.pi)
    measurableSet_Ioc measurableSet_Ioo B subset_rfl subset_rfl
    (by intro ρ θ hρ hθ; simp [mem_closedBall,dist_zero_right,norm_pol_zero _ _ hρ.le,I,hρ,hθ]),
    polar_gen F hF C hC 0 _ (measurableSet_closedBall.inter (halfWedge_measurable k)) I _ measurableSet_Ioc
    measurableSet_Ioo B subset_rfl hu
    (by intro ρ θ hρ hθ; simp [mem_closedBall,dist_zero_right,norm_pol_zero _ _ hρ.le,
      halfWedge_pol hk hρ hθ,I,hρ])]
  exact angle_fold hk g hi hp he
lemma rot_dir (a b : ℝ) : rot a (direction b) = direction (a+b) := by rw [rot_mul,dir_add]

lemma rot_zero (z : ℂ) : rot 0 z = z := by rw [rot_mul,dir_zero,one_mul]

lemma rot_cancel (a : ℝ) (z : ℂ) : rot a (rot (-a) z) = z := by rw [← rot_add,add_neg_cancel,rot_zero]
lemma rot_cancel' (a : ℝ) (z : ℂ) : rot (-a) (rot a z) = z := by rw [← rot_add,neg_add_cancel,rot_zero]

lemma rot_re (a : ℝ) (z : ℂ) : (rot a z).re = Real.cos a*z.re - Real.sin a*z.im := by
  rw [rot_mul,Complex.mul_re]; rfl

lemma rot_im (a : ℝ) (z : ℂ) : (rot a z).im = Real.sin a*z.re + Real.cos a*z.im := by
  rw [rot_mul,Complex.mul_im]; dsimp [direction]; ring

/-- The polygon expressed in coordinates where its first side is vertical. -/
def sideFrame (k : ℕ) (R : ℝ) : Set ℂ := rot (angle k) ⁻¹' polygon k R

lemma frame_convex (k : ℕ) (R : ℝ) : Convex ℝ (sideFrame k R) :=
  (convex_convexHull ℝ _).linear_preimage (rot (angle k)).toLinearEquiv.toLinearMap

lemma frame_zero {k : ℕ} (hk : 3 ≤ k) (R : ℝ) : (0:ℂ) ∈ sideFrame k R := by
  change rot (angle k) 0 ∈ polygon k R
  rw [map_zero]; exact regular_zero_mem hk R

lemma frame_right {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 ≤ R) {p : ℂ} (hp : p ∈ sideFrame k R) :
    p.re ≤ R*Real.cos (angle k) := by
  have H := regular_halfplane hk hR hp
  rw [rot_re,rot_im] at H
  nlinarith [congrArg (p.re * ·) (Real.sin_sq_add_cos_sq (angle k))]

lemma frame_endpoints {k : ℕ} (hk : 3 ≤ k) (R : ℝ) :
    (⟨R*Real.cos (angle k),-(R*Real.sin (angle k))⟩ : ℂ) ∈ sideFrame k R ∧
    (⟨R*Real.cos (angle k),R*Real.sin (angle k)⟩ : ℂ) ∈ sideFrame k R := by
  have hh (t : ℝ) : R • direction t = (⟨R*Real.cos t,R*Real.sin t⟩ : ℂ) := by
    apply Complex.ext <;> simp only [direction,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  have hmap (u : ℝ) : rot (angle k) (R • direction u) = R • direction (angle k+u) := by rw [map_smul,rot_dir]
  constructor
  · have H := hmap (-(angle k))
    rw [add_neg_cancel,dir_zero,hh] at H
    simp only [Real.cos_neg,Real.sin_neg,mul_neg,Complex.real_smul, mul_one] at H
    change rot (angle k) _ ∈ polygon k R
    rw [H]
    exact regular_vertex_zero hk R
  · change rot (angle k) _ ∈ polygon k R
    rw [← hh,hmap,← two_mul,hh]
    exact regular_neighbour hk R

lemma frame_vertical {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 < R) {y : ℝ}
    (hy : |y| ≤ R*Real.sin (angle k)) :
    (⟨R*Real.cos (angle k),y⟩ : ℂ) ∈ sideFrame k R := by
  let h := R*Real.cos (angle k)
  let l := R*Real.sin (angle k)
  have hl : 0 < l := mul_pos hR (Real.sin_pos_of_pos_of_lt_pi (regular_angle hk).1 (by linarith [(regular_angle hk).2,Real.pi_pos]))
  have hmin := (abs_le.mp hy).1
  have hmax := (abs_le.mp hy).2
  have hc := (frame_convex k R).add_smul_sub_mem (frame_endpoints hk R).1 (frame_endpoints hk R).2
    (t:=(y+l)/(2*l)) ⟨div_nonneg (by dsimp [l]; linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by change y+l ≤ 2*l; change y ≤ l at hmax; linarith)⟩
  convert hc using 1
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.sub_re,
    Complex.sub_im,sub_self,smul_eq_mul,mul_zero,add_zero]
  change y = -l + (y+l)/(2*l)*(l- -l)
  field_simp; ring

lemma frame_triangle {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 < R) {p : ℂ} (hx : 0 < p.re)
    (hx' : p.re ≤ R*Real.cos (angle k)) (hy : |p.im| *(R*Real.cos (angle k)) ≤ p.re*(R*Real.sin (angle k))) :
    p ∈ sideFrame k R := by
  let h := R*Real.cos (angle k)
  have hh : 0 < h := mul_pos hR (Real.cos_pos_of_mem_Ioo ⟨by linarith [(regular_angle hk).1,Real.pi_pos],(regular_angle hk).2⟩)
  have hz := frame_vertical hk hR (y:=p.im*h/p.re) (by
    rw [abs_div,abs_mul,abs_of_pos hh,abs_of_pos hx,div_le_iff₀ hx]
    simpa [mul_comm] using hy)
  have H := (frame_convex k R).add_smul_sub_mem (frame_zero hk R) hz
    (t:=p.re/h) ⟨div_nonneg hx.le hh.le,(div_le_one hh).mpr hx'⟩
  convert H using 1
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,Complex.sub_re,
      Complex.sub_im,Complex.zero_re,Complex.zero_im,sub_zero,smul_eq_mul,zero_add]
  · change p.re = p.re/h*h
    field_simp
  · field_simp
lemma regular_compact (k : ℕ) (R : ℝ) : IsCompact (polygon k R) :=
  (finite_range (vertex k R)).isCompact_convexHull ℝ

lemma regular_bounded {k : ℕ} {R : ℝ} (hR : 0 ≤ R) : polygon k R ⊆ closedBall 0 R := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨j,rfl⟩
  rw [mem_closedBall,dist_zero_right,vertex,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
  have hu (t : ℝ) : ‖direction t‖ = 1 := by rw [regular_dir_exp]; simp
  rw [hu,mul_one]

lemma reg_angle_data {k : ℕ} (hk : 3 ≤ k) :
    0 < Real.sin (angle k) ∧ 0 < Real.cos (angle k) := by
  have ha := regular_angle hk
  exact ⟨Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2,Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1,Real.pi_pos],ha.2⟩⟩

lemma framed_wedge {k : ℕ} (p : ℂ) :
    rot (angle k) p ∈ halfWedge k ↔ 0 < Real.sin (angle k)*p.re+Real.cos (angle k)*p.im ∧ p.im < 0 := by
  change _ ∧ _ ↔ _
  rw [rot_cancel',rot_im]

lemma frame_wedge_mem {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 < R) {p : ℂ}
    (hw : rot (angle k) p ∈ halfWedge k) :
    p ∈ sideFrame k R ↔ p.re ≤ R*Real.cos (angle k) := by
  obtain ⟨h1,h2⟩ := (framed_wedge p).mp hw
  obtain ⟨hs,hc⟩ := reg_angle_data hk
  have hx : 0 < p.re := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le hh,mul_neg_of_pos_of_neg hc h2]
  refine ⟨frame_right hk hR.le, fun h => frame_triangle hk hR hx h ?_⟩
  rw [abs_of_neg h2]
  nlinarith [mul_pos hR h1]

lemma fundamental_triangle_area {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 < R) :
    (volume (polygon k R ∩ halfWedge k)).toReal =
      R^2*Real.cos (angle k)*Real.sin (angle k)/2 := by
  let a := angle k
  let H := R*Real.cos a
  obtain ⟨hs,hc⟩ := reg_angle_data hk
  have hH : 0 < H := mul_pos hR hc
  have hm := (regular_compact k R).measurableSet.inter (halfWedge_measurable k)
  rw [← (rot a).measurePreserving.measure_preimage hm.nullMeasurableSet,
    volume_by_vertical_slices _ (hm.preimage (rot a).continuous.measurable)]
  let f := fun x => x * (Real.sin a/Real.cos a)
  have he (x : ℝ) : volume {y : ℝ | (⟨x,y⟩ : ℂ) ∈ (rot a) ⁻¹' (polygon k R ∩ halfWedge k)} =
      (Ioc 0 H).indicator (fun x => ENNReal.ofReal (f x)) x := by
    have hmem (y : ℝ) : (⟨x,y⟩:ℂ) ∈ (rot a) ⁻¹' (polygon k R ∩ halfWedge k) ↔
        x ≤ H ∧ -(x*(Real.sin a/Real.cos a)) < y ∧ y < 0 := by
      change ((⟨x,y⟩:ℂ) ∈ sideFrame k R ∧ rot a _ ∈ halfWedge k) ↔ _
      have hiff : 0 < Real.sin a*x+Real.cos a*y ↔ -(x*(Real.sin a/Real.cos a)) < y := by
        rw [show -(x*(Real.sin a/Real.cos a)) = -(x*Real.sin a)/Real.cos a by ring,div_lt_iff₀ hc]
        constructor <;> intro h <;> linarith
      constructor
      · rintro ⟨hp,hw⟩
        obtain ⟨h1,h2⟩ := (framed_wedge _).mp hw
        exact ⟨(frame_wedge_mem hk hR hw).mp hp,hiff.mp h1,h2⟩
      · rintro ⟨hh,h1,h2⟩
        have hw := (framed_wedge (k:=k) (⟨x,y⟩:ℂ)).mpr ⟨hiff.mpr h1,h2⟩
        exact ⟨(frame_wedge_mem hk hR hw).mpr hh,hw⟩
    by_cases hx : x ∈ Ioc 0 H
    · have hset : {y : ℝ | (⟨x,y⟩:ℂ) ∈ (rot a) ⁻¹' (polygon k R ∩ halfWedge k)} = Ioo (-(f x)) 0 := by
        ext y; simp only [mem_ofPred_eq,hmem,and_iff_right hx.2,mem_Ioo,f]
      rw [hset,Real.volume_Ioo,zero_sub,neg_neg,indicator_of_mem hx]
    · have hset : {y : ℝ | (⟨x,y⟩:ℂ) ∈ (rot a) ⁻¹' (polygon k R ∩ halfWedge k)} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨hh,h1,h2⟩ := (hmem y).mp hy
        apply hx
        refine ⟨?_,hh⟩
        by_contra! hn
        linarith [mul_nonpos_of_nonpos_of_nonneg hn (div_nonneg hs.le hc.le)]
      rw [hset,measure_empty,indicator_of_notMem hx]
  simp_rw [he]
  rw [lintegral_indicator measurableSet_Ioc]
  have hf : Measurable f := by dsimp [f]; fun_prop
  rw [← integral_toReal (hf.ennreal_ofReal.aemeasurable) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he' : (∫ x in Ioc 0 H, (ENNReal.ofReal (f x)).toReal) = ∫ x in Ioc 0 H, f x := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ENNReal.toReal_ofReal ?_
    exact mul_nonneg hx.1.le (div_nonneg hs.le hc.le)
  rw [he',← intervalIntegral.integral_of_le hH.le]
  unfold f
  rw [intervalIntegral.integral_mul_const,integral_id]
  dsimp [H,a]
  field_simp
  ring

lemma regular_closed_invariant {k : ℕ} (hk : 3 ≤ k) (R : ℝ) (z : ℂ) :
    (rot (2*angle k) z ∈ polygon k R ↔ z ∈ polygon k R) ∧
    ((starRingEnd ℂ) z ∈ polygon k R ↔ z ∈ polygon k R) := by
  constructor
  · have H := regular_rotation_image hk R
    conv_lhs => rw [← H]
    exact (rot _).injective.mem_set_image
  · exact ⟨fun h => by simpa using regular_conj_mem hk R h,regular_conj_mem hk R⟩

lemma symmetric_region_integral {k : ℕ} (hk : 3 ≤ k) {B : ℝ} (hB : 0 < B)
    {A : Set ℂ} (hA : MeasurableSet A) (hb : A ⊆ closedBall 0 B)
    (hinv : ∀ z, (rot (2*angle k) z ∈ A ↔ z ∈ A) ∧ ((starRingEnd ℂ) z ∈ A ↔ z ∈ A))
    (F : ℂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ z, |F z| ≤ C)
    (hrot : ∀ z, F (rot (2*angle k) z) = F z) (hconj : ∀ z, F ((starRingEnd ℂ) z) = F z) :
    (∫ z in A, F z) = 2*(k:ℝ)*(∫ z in A ∩ halfWedge k, F z) := by
  have hC0 := (abs_nonneg _).trans (hC 0)
  have H := regular_fundamental_integral hk hB (A.indicator F) (hF.indicator hA) C
    (by intro z; by_cases h : z ∈ A <;> simp [h,hC,hC0])
    (by intro z; by_cases hz : z ∈ A <;> simp [Set.indicator,(hinv z).1,hz,hrot])
    (by intro z; by_cases hz : z ∈ A <;> simp [Set.indicator,(hinv z).2,hz,hconj])
  simp only [integral_indicator hA,Measure.restrict_restrict hA,inter_eq_left.mpr hb,← inter_assoc] at H
  simpa only [inter_eq_left.mpr hb] using H

lemma regular_volume {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 < R) :
    (volume (polygon k R)).toReal = CoverageRegularAnswer.polyArea k R := by
  have H := symmetric_region_integral hk hR (regular_compact k R).measurableSet (regular_bounded hR.le)
    (regular_closed_invariant hk R) (fun _ => 1) measurable_const 1 (by simp) (by simp) (by simp)
  simp only [setIntegral_const,Measure.real,smul_eq_mul,mul_one,fundamental_triangle_area hk hR] at H
  rw [H]
  simp only [CoverageRegularAnswer.polyArea,Real.sin_two_mul]
  ring
lemma reg_den_pos {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 < R) :
    0 < CoverageRegularAnswer.polyArea k R := by
  have ha := regular_angle hk
  have H := Real.sin_pos_of_pos_of_lt_pi (show 0 < 2*angle k by linarith [ha.1]) (by linarith [ha.2])
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold CoverageRegularAnswer.polyArea
  positivity

lemma reg_D {k : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {v : ℂ} (hv : v ∈ polygon k R) :
    polygon k R ⊆ closedBall v (r+2*R) := by
  intro z hz
  have h1 := mem_closedBall.mp (regular_bounded hR.le hz)
  have h2 := mem_closedBall.mp (regular_bounded hR.le hv)
  exact mem_closedBall.mpr ((dist_triangle z 0 v).trans (by rw [dist_comm (0:ℂ) v]; linarith))

lemma regular_corner_limit {k : ℕ} (hk : 3 ≤ k) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ θ in Ioo 0 (angle k), ∫ t in Ioo 0 r,
      (1-fr (polygon k R) r ((R:ℂ)+(r-t) • direction θ))^n * (r-t))
      atTop (𝓝 (r*Real.sqrt Real.pi/2 * ∫ θ in Ioo 0 (angle k),
        Real.sqrt (2*CoverageRegularAnswer.polyArea k R*(Real.sin (angle k)^2-Real.sin θ^2)/
          Real.sin (2*angle k)))) := by
  let S := polygon k R
  let ν : Measure ℝ := volume.restrict (Ioo 0 (angle k))
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hv := regular_vertex_zero hk R
  have hV := regular_volume hk hR
  have hpos := reg_den_pos hk hR
  have hVpos := ENNReal.toReal_pos_iff.mp (hV.symm ▸ hpos)
  have ha := regular_angle hk
  have hn : 0 < Real.sin (2*angle k) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ha.1]) (by linarith [ha.2])
  have Hden (θ) (hθ : θ ∈ Ioo 0 (angle k)) : 0 < Real.sin (angle k)^2-Real.sin θ^2 := by
    have hex : Real.sin θ < Real.sin (angle k) := Real.strictMonoOn_sin
      ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,ha.2]⟩
      ⟨by linarith [ha.1,Real.pi_pos],ha.2.le⟩ hθ.2
    have hθs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2,ha.2,Real.pi_pos])
    nlinarith [mul_pos (sub_pos.mpr hex) (show 0 < Real.sin (angle k)+Real.sin θ by linarith)]
  have he (θ) (hθ : θ ∈ Ioo 0 (angle k)) : 0 < (volume (vertexSection S R (direction θ))).toReal := by
    rw [regular_vertex_area hk hR hθ]; exact div_pos hn (mul_pos (by norm_num) (Hden θ hθ))
  have H := finite_face_limit (regular_compact k R).measurableSet (convex_convexHull ℝ _)
    hVpos.1.ne' hVpos.2.ne hr (show r ≤ r+2*R by linarith) ν (fun _ => (R:ℂ)) direction measurable_const
    (by simpa only [show direction = fun θ : ℝ => Complex.exp ((θ:ℂ)*Complex.I) from funext regular_dir_exp]
          using (show Measurable (fun θ : ℝ => Complex.exp ((θ:ℂ)*Complex.I)) by fun_prop))
    (fun _ => hv) (fun θ => by rw [regular_dir_exp]; simp) (fun _ => reg_D hR hr hv)
    (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=angle k))]
          with θ hθ; exact (ENNReal.toReal_pos_iff.mp (he θ hθ)).2.ne)
    (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=(0:ℝ)) (b:=angle k))]
          with θ hθ; exact (ENNReal.toReal_pos_iff.mp (he θ hθ)).1.ne')
  simp only [faceGap] at H
  convert H using 2
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  dsimp only
  rw [regular_vertex_area hk hR hθ,hV]
  have hd := Hden θ hθ
  have hΓ := Real.Gamma_add_one (s:=1/2) (by norm_num)
  rw [Real.Gamma_one_half_eq] at hΓ
  rw [Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow,← Real.sqrt_inv,
    show (3/2:ℝ) = 1/2+1 by norm_num,hΓ]
  have hx : (Real.sin (2*angle k)/(2*(Real.sin (angle k)^2-Real.sin θ^2))/
      CoverageRegularAnswer.polyArea k R)⁻¹ = 2*CoverageRegularAnswer.polyArea k R*
      (Real.sin (angle k)^2-Real.sin θ^2)/Real.sin (2*angle k) := by simp only [inv_div,div_div_eq_mul_div]; ring
  rw [hx]; ring

lemma frame_flat_top {k : ℕ} (hk : 3 ≤ k) {R y : ℝ} (hR : 0 < R)
    (hy : y ∈ Ioo (-(R*Real.sin (angle k))) 0) :
    volume (vertexSection (polygon k R) (rot (angle k) ⟨R*Real.cos (angle k),y⟩)
      (direction (angle k))) = ∞ := by
  let a := angle k
  let H := R*Real.cos a
  let L := R*Real.sin a
  have hh : 0 < H := mul_pos hR (reg_angle_data hk).2
  have hl : 0 < L := mul_pos hR (reg_angle_data hk).1
  let v : ℂ := ⟨H,y⟩
  let U := Complex.re ⁻¹' Ioo (-1:ℝ) 0
  have hm : MeasurableSet U := measurableSet_Ioo.preimage Complex.continuous_re.measurable
  have hvU : volume U = ∞ := by
    have he := Complex.volume_preserving_equiv_real_prod.measure_preimage
      ((measurableSet_Ioo (a:=(-1:ℝ)) (b:=0)).prod (MeasurableSet.univ : MeasurableSet (univ : Set ℝ))).nullMeasurableSet
    have hu : Complex.measurableEquivRealProd ⁻¹' (Ioo (-1:ℝ) 0 ×ˢ (univ : Set ℝ)) = U := by
      ext z; change (z.re ∈ Ioo (-1:ℝ) 0 ∧ z.im ∈ (univ : Set ℝ)) ↔ z.re ∈ Ioo (-1:ℝ) 0
      simp
    rw [hu] at he
    rw [he,Measure.volume_eq_prod,Measure.prod_prod]
    simp
  have hsub : rot a '' U ⊆ vertexSection (polygon k R) (rot a v) (direction a) := by
    rintro _ ⟨z,hz,rfl⟩
    change z.re ∈ Ioo (-1:ℝ) 0 at hz
    have hlim (f : ℝ → ℝ) (hf : Continuous f) (h : 0 < f 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f t :=
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds h)
    have hlt : |y| < L := by rw [abs_of_neg hy.2]; linarith [hy.1]
    have h1 := hlim (fun t => H+t*z.re) (by fun_prop) (by simpa using hh)
    have h2 := hlim (fun t => (H+t*z.re)*L - |y+t*z.im| * H) (by fun_prop)
      (by simp only [zero_mul,add_zero]; nlinarith [mul_lt_mul_of_pos_right hlt hh])
    obtain ⟨t,ht,htx,hty⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (h1.and h2)).exists
    have ht' : 0 < t := ht
    have hvz : v+t • z ∈ sideFrame k R := by
      apply frame_triangle hk hR
      · simpa only [v,Complex.add_re,Complex.smul_re,smul_eq_mul] using htx
      · simp only [v,Complex.add_re,Complex.smul_re,smul_eq_mul]
        change H+t*z.re ≤ H
        linarith [mul_nonpos_of_nonneg_of_nonpos ht'.le hz.2.le]
      · simp only [v,Complex.add_re,Complex.smul_re,Complex.add_im,Complex.smul_im,smul_eq_mul]
        change |y+t*z.im| * H ≤ (H+t*z.re)*L
        linarith
    refine ⟨⟨t,ht',?_⟩,?_⟩
    · change rot a (v+t • z) ∈ polygon k R at hvz
      rwa [map_add,map_smul] at hvz
    · have hOne : direction a = rot a 1 := by rw [rot_mul,mul_one]
      rw [hOne,(rot a).inner_map_map,Complex.inner]
      simpa using hz.1
  have h := measure_mono (μ:=(volume : Measure ℂ)) hsub
  have he := (rot a).measurePreserving.measure_preimage
    (((rot a).isometry.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr hm).nullMeasurableSet)
  rw [Set.preimage_image_eq _ (rot a).injective,hvU] at he
  exact top_unique (he.trans_le h)

lemma regular_edge_limit {k : ℕ} (hk : 3 ≤ k) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) * ∫ y in Ioo (-(R*Real.sin (angle k))) 0, ∫ t in Ioo 0 r,
      (1-fr (polygon k R) r (rot (angle k) (⟨R*Real.cos (angle k)+(r-t),y⟩:ℂ)))^n)
      atTop (𝓝 0) := by
  let a := angle k
  let L := R*Real.sin a
  let H := R*Real.cos a
  let ν : Measure ℝ := volume.restrict (Ioo (-L) 0)
  let u := fun y => max (-L) (min 0 y)
  let v := fun y => rot a (⟨H,u y⟩:ℂ)
  have hl : 0 < L := mul_pos hR (reg_angle_data hk).1
  haveI : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hu (y) (hy : y ∈ Ioo (-L) 0) : u y = y := by simp [u,min_eq_right hy.2.le,max_eq_right hy.1.le]
  have hv (y) : v y ∈ polygon k R := frame_vertical hk hR (y:=u y) (abs_le.mpr
    ⟨le_max_left _ _,max_le (by linarith) ((min_le_left _ _).trans hl.le)⟩)
  have hpos := reg_den_pos hk hR
  have Hvol := regular_volume hk hR
  have h0 := ENNReal.toReal_pos_iff.mp (Hvol.symm ▸ hpos)
  have hvm : Measurable v := (rot a).continuous.measurable.comp
    (Complex.measurableEquivRealProd.symm.measurable.comp
      (measurable_const.prodMk (show Measurable u by dsimp [u]; fun_prop)))
  have key := infinite_face_limit (regular_compact k R).measurableSet (convex_convexHull ℝ _)
    h0.1.ne' h0.2.ne hr (show r ≤ r+2*R by linarith) ν v (fun _ => direction a) hvm measurable_const hv
    (fun _ => by rw [regular_dir_exp]; simp) (fun y => reg_D hR hr (hv y)) (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=-L) (b:=0))] with y hy
      dsimp only [v]
      rw [hu y hy]
      exact frame_flat_top hk hR hy)
  refine key.congr fun n => ?_
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  have he : v y + (r-t) • direction a = rot a (⟨H+(r-t),y⟩:ℂ) := by
    have hdir : direction a = rot a 1 := by rw [rot_mul,mul_one]
    dsimp only [v]
    rw [hu y hy,hdir,← map_smul,← map_add]
    congr 1
    apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im]
  simp only [faceGap,he,mul_one,a,H]
open scoped Pointwise

def parallelRegion (S : Set ℂ) (r : ℝ) : Set ℂ := S + closedBall 0 r

lemma parallel_mem {S : Set ℂ} {r : ℝ} {z : ℂ} :
    z ∈ parallelRegion S r ↔ ∃ w ∈ S, dist z w ≤ r := by
  constructor
  · rintro ⟨w,hw,q,hq,rfl⟩
    exact ⟨w,hw,by simpa [dist_eq_norm] using hq⟩
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,z-w,by simpa [mem_closedBall,dist_eq_norm] using h,by abel⟩

lemma parallel_isometry_mem {S : Set ℂ} {f : ℂ → ℂ} (hi : Isometry f) (hs : Function.Surjective f)
    (hinv : ∀ z, f z ∈ S ↔ z ∈ S) (r : ℝ) (z : ℂ) :
    f z ∈ parallelRegion S r ↔ z ∈ parallelRegion S r := by
  simp only [parallel_mem]
  constructor
  · rintro ⟨u,hu,hd⟩
    obtain ⟨w,rfl⟩ := hs u
    exact ⟨w,(hinv _).mp hu,hi.dist_eq .. ▸ hd⟩
  · rintro ⟨u,hu,hd⟩
    exact ⟨f u,(hinv _).mpr hu,(hi.dist_eq ..).trans_le hd⟩

lemma regular_parallel_bound {k : ℕ} {R r : ℝ} (hR : 0 ≤ R) :
    parallelRegion (polygon k R) r ⊆ closedBall 0 (R+r) := by
  rintro _ ⟨w,hw,q,hq,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  exact (norm_add_le _ _).trans (add_le_add (by simpa using regular_bounded hR hw) (by simpa using hq))

noncomputable def regStrip (k : ℕ) (R r : ℝ) : Set ℂ :=
  (fun z => rot (-(angle k)) z) ⁻¹' {p | p.re ∈ Ioc (R*Real.cos (angle k)) (R*Real.cos (angle k)+r) ∧
    p.im ∈ Ico (-(R*Real.sin (angle k))) 0}

noncomputable def regCorner (k : ℕ) (R r : ℝ) : Set ℂ :=
  {z | z-(R:ℂ) ∈ halfWedge k ∧ ‖z-(R:ℂ)‖ ≤ r}

lemma regStrip_measurable (k : ℕ) (R r : ℝ) : MeasurableSet (regStrip k R r) :=
  (((measurableSet_Ioc.preimage Complex.continuous_re.measurable).inter
    (measurableSet_Ico.preimage Complex.continuous_im.measurable))).preimage (rot _).continuous.measurable

lemma regCorner_measurable (k : ℕ) (R r : ℝ) : MeasurableSet (regCorner k R r) :=
  ((halfWedge_measurable k).preimage (measurable_id.sub measurable_const)).inter
    (measurableSet_le ((continuous_id.sub continuous_const).norm.measurable) measurable_const)

lemma aligned_vertex (a R : ℝ) : rot (-a) (R:ℂ) = ⟨R*Real.cos a,-(R*Real.sin a)⟩ := by
  apply Complex.ext <;> simp only [rot_re,rot_im,Real.cos_neg,Real.sin_neg,Complex.ofReal_re,Complex.ofReal_im] <;> ring

lemma wedge_normal_pos {k : ℕ} (hk : 3 ≤ k) {q : ℂ} (hq : q ∈ halfWedge k) :
    0 < (rot (-(angle k)) q).re := by
  have H := (framed_wedge (rot (-(angle k)) q)).mp (by rwa [rot_cancel])
  obtain ⟨hs,hc⟩ := reg_angle_data hk
  by_contra! h
  linarith [mul_nonpos_of_nonneg_of_nonpos hs.le h,mul_neg_of_pos_of_neg hc H.2,H.1]

lemma corner_nearest {k : ℕ} (hk : 3 ≤ k) {R : ℝ} (hR : 0 < R) {z w : ℂ}
    (hw : w ∈ polygon k R) (hq : z-(R:ℂ) ∈ halfWedge k) :
    ‖z-(R:ℂ)‖ ≤ dist z w := by
  obtain ⟨hs,hc⟩ := reg_angle_data hk
  have h1 := regular_halfplane hk hR.le hw
  have h2 : w.re ≤ R := (Complex.re_le_norm _).trans (by simpa using regular_bounded hR.le hw)
  have hy : 0 < z.im := by simpa only [Complex.sub_im,Complex.ofReal_im,sub_zero] using hq.1
  have hq' := hq.2
  rw [rot_im,Real.sin_neg,Real.cos_neg,Complex.sub_im,Complex.ofReal_im,Complex.sub_re,
    Complex.ofReal_re,sub_zero] at hq'
  have hold : (w.re-R)*(z.re-R)+w.im*z.im ≤ 0 := by
    by_contra! hpos
    have hp := mul_pos hs hpos
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (show Real.cos (angle k)*(w.re-R)+Real.sin (angle k)*w.im ≤ 0 by linarith) hy.le,
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2)
        (show 0 ≤ Real.sin (angle k)*(z.re-R)-Real.cos (angle k)*z.im by linarith)]
  rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm,
    Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  nlinarith [sq_nonneg (w.re-R),sq_nonneg w.im]

lemma regular_partition {k : ℕ} (hk : 3 ≤ k) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    parallelRegion (polygon k R) r ∩ halfWedge k =
      (polygon k R ∩ halfWedge k) ∪ regStrip k R r ∪ regCorner k R r := by
  let a := angle k
  let H := R*Real.cos a
  let L := R*Real.sin a
  obtain ⟨hs,hc⟩ := reg_angle_data hk
  have hl : 0 < L := mul_pos hR hs
  ext z
  let p := rot (-a) z
  have hp : rot a p = z := rot_cancel _ _
  have hv := regular_vertex_zero hk R
  have hq : (rot (-a) (z-(R:ℂ))).im = p.im+L := by
    rw [map_sub,aligned_vertex,Complex.sub_im]; dsimp [p,L]; ring
  have hq' : (z-(R:ℂ)).im = z.im := by simp
  constructor
  · rintro ⟨hz,hw⟩
    have hw' : rot a p ∈ halfWedge k := hp ▸ hw
    by_cases h : p.re ≤ H
    · exact Or.inl (Or.inl ⟨hp ▸ (frame_wedge_mem hk hR hw').mpr h,hw⟩)
    obtain ⟨w,hws,hd⟩ := parallel_mem.mp hz
    by_cases hy : -L ≤ p.im
    · left; right
      have hwp : rot (-a) w ∈ sideFrame k R := by
        change rot a (rot (-a) w) ∈ polygon k R; rwa [rot_cancel]
      have h1 := frame_right hk hR.le hwp
      have h2 := (Complex.re_le_norm (p-rot (-a) w))
      rw [Complex.sub_re,← dist_eq_norm,(rot (-a)).dist_map] at h2
      exact ⟨⟨lt_of_not_ge h,by dsimp [H,a]; linarith⟩,hy,((framed_wedge _).mp hw').2⟩
    · right
      have Hq : z-(R:ℂ) ∈ halfWedge k := ⟨hq' ▸ hw.1,hq ▸ (by linarith : p.im+L < 0)⟩
      exact ⟨Hq,(corner_nearest hk hR hws Hq).trans hd⟩
  · rintro ((⟨hz,hw⟩|hs')|hcor)
    · exact ⟨parallel_mem.mpr ⟨z,hz,by simpa using hr.le⟩,hw⟩
    · change p.re ∈ Ioc H (H+r) ∧ p.im ∈ Ico (-L) 0 at hs'
      let u : ℂ := ⟨H,p.im⟩
      have hu : u ∈ sideFrame k R := frame_vertical hk hR (abs_le.mpr ⟨hs'.2.1,hs'.2.2.le.trans hl.le⟩)
      have hd : dist p u ≤ r := by
        rw [Complex.dist_eq_re_im,Real.sqrt_le_left hr.le]
        change (p.re-H)^2+(p.im-p.im)^2 ≤ r^2
        nlinarith [mul_nonneg (show 0 ≤ r-(p.re-H) by linarith [hs'.1.2])
          (show 0 ≤ r+(p.re-H) by linarith [hs'.1.1])]
      refine ⟨parallel_mem.mpr ⟨rot a u,hu,by rw [← hp,(rot a).dist_map]; exact hd⟩,?_⟩
      rw [← hp,framed_wedge]
      refine ⟨?_,hs'.2.2⟩
      have hx := mul_lt_mul_of_pos_left hs'.1.1 hs
      have hy := mul_le_mul_of_nonneg_left hs'.2.1 hc.le
      dsimp [H,L,a] at hx hy ⊢
      linarith
    · refine ⟨parallel_mem.mpr ⟨(R:ℂ),hv,by simpa [dist_eq_norm] using hcor.2⟩,?_⟩
      exact ⟨hq' ▸ hcor.1.1,by have hh := hcor.1.2; rw [hq] at hh; change p.im < 0; linarith⟩
lemma regCorner_integral {k : ℕ} (hk : 3 ≤ k) (R : ℝ) {r : ℝ} (hr : 0 < r)
    (F : ℂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ z, |F z| ≤ C) :
    ∫ z in regCorner k R r, F z = ∫ θ in Ioo 0 (angle k), ∫ t in Ioo 0 r,
      F ((R:ℂ)+(r-t) • direction θ)*(r-t) := by
  have ha := regular_angle hk
  have hc (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      pol R ρ θ ∈ regCorner k R r ↔ ρ ∈ Ioc 0 r ∧ θ ∈ Ioo 0 (angle k) := by
    change pol R ρ θ - (R:ℂ) ∈ halfWedge k ∧ ‖pol R ρ θ - (R:ℂ)‖ ≤ r ↔ _
    have h : pol R ρ θ - (R:ℂ) = pol 0 ρ θ := by simp [pol]
    rw [h,halfWedge_pol hk hρ hθ,norm_pol_zero ρ θ hρ.le]
    change _ ↔ (0 < ρ ∧ ρ ≤ r) ∧ _
    tauto
  rw [polar_flip F hF C hC (R:ℂ) _ (regCorner_measurable k R r) _ measurableSet_Ioo r hr.le
    (fun θ hθ => ⟨by linarith [hθ.1,Real.pi_pos],by linarith [hθ.2,ha.2,Real.pi_pos]⟩) hc]
  have he (t θ : ℝ) : pol R t θ = (R:ℂ)+t • direction θ := by
    rw [← pol_dir]; simp [pol]
  simp only [he]

lemma regStrip_integral (k : ℕ) (R : ℝ) {r : ℝ} (hr : 0 < r)
    (F : ℂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ z, |F z| ≤ C) :
    ∫ z in regStrip k R r, F z = ∫ y in Ioo (-(R*Real.sin (angle k))) 0, ∫ t in Ioo 0 r,
      F (rot (angle k) (⟨R*Real.cos (angle k)+(r-t),y⟩ : ℂ)) := by
  let a := angle k
  let H := R*Real.cos a
  let L := R*Real.sin a
  let e := Complex.measurableEquivRealProd.symm
  let f := fun p : ℝ × ℝ => F (rot a (e p))
  let I := Ioc H (H+r)
  let J := Ico (-L) 0
  have h1 := (rot a).measurePreserving.setIntegral_preimage_emb (rot a).isometry.isClosedEmbedding.measurableEmbedding
    F (regStrip k R r)
  have hpre : (rot a) ⁻¹' regStrip k R r = {p : ℂ | p.re ∈ I ∧ p.im ∈ J} := by
    ext p
    change ((rot (-a) (rot a p)).re ∈ I ∧ (rot (-a) (rot a p)).im ∈ J) ↔ _
    rw [rot_cancel']; rfl
  rw [← h1,hpre]
  have h2 := (MeasurePreserving.symm Complex.measurableEquivRealProd Complex.volume_preserving_equiv_real_prod).setIntegral_preimage_emb
    e.measurableEmbedding (fun z => F (rot a z)) {p : ℂ | p.re ∈ I ∧ p.im ∈ J}
  rw [← h2]
  change ∫ p in I ×ˢ J, f p = _
  rw [Measure.volume_eq_prod,← setIntegral_prod_swap]
  have hi : IntegrableOn (fun p : ℝ × ℝ => f p.swap) (J ×ˢ I) (volume.prod volume) := by
    apply Measure.integrableOn_of_bounded (M:=C)
    · rw [Measure.prod_prod]; exact ENNReal.mul_ne_top (by simp [J]) (by simp [I])
    · exact (hF.comp ((rot a).continuous.measurable.comp (e.measurable.comp measurable_swap))).aestronglyMeasurable
    · exact ae_of_all _ (fun z => (Real.norm_eq_abs _).symm ▸ hC _)
  rw [setIntegral_prod _ hi,integral_Ico_eq_integral_Ioc,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y _
  let g := fun x => F (rot a (⟨x,y⟩:ℂ))
  change (∫ x in Ioc H (H+r), g x) = ∫ t in Ioo 0 r, g (H+(r-t))
  rw [← intervalIntegral.integral_of_le (by linarith : H ≤ H+r),← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr.le]
  have he := intervalIntegral.integral_comp_sub_left g (H+r) (a:=0) (b:=r)
  simp only [add_sub_cancel_right,sub_zero] at he
  rw [← he]
  exact intervalIntegral.integral_congr fun t _ => congrArg g (by ring)

lemma regCell_disjoint {k : ℕ} (hk : 3 ≤ k) {R r : ℝ} (hR : 0 < R) :
    Disjoint (polygon k R ∩ halfWedge k) (regStrip k R r) ∧
    Disjoint ((polygon k R ∩ halfWedge k) ∪ regStrip k R r) (regCorner k R r) := by
  let a := angle k
  have hp (z : ℂ) (hz : z ∈ polygon k R) : (rot (-a) z).re ≤ R*Real.cos a := by
    apply frame_right hk hR.le
    change rot a (rot (-a) z) ∈ polygon k R
    rwa [rot_cancel]
  constructor
  · exact Set.disjoint_left.mpr (fun z hz h => h.1.1.not_ge (hp z hz.1))
  · apply Set.disjoint_left.mpr
    intro z hz h
    rcases hz with hh | hh
    · have hq := wedge_normal_pos hk h.1
      rw [map_sub,aligned_vertex,Complex.sub_re] at hq
      linarith [hp z hh.1]
    · have hq := h.1.2
      rw [map_sub,aligned_vertex,Complex.sub_im] at hq
      exact (not_lt.mpr hh.2.1) (by linarith)

lemma regular_parallel_integral {k : ℕ} (hk : 3 ≤ k) {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (F : ℂ → ℝ) (hF : Measurable F) (C : ℝ) (hC : ∀ z, |F z| ≤ C)
    (hrot : ∀ z, F (rot (2*angle k) z) = F z) (hconj : ∀ z, F ((starRingEnd ℂ) z) = F z) :
    (∫ z in parallelRegion (polygon k R) r, F z) = (∫ z in polygon k R, F z) +
      2*(k:ℝ)*((∫ y in Ioo (-(R*Real.sin (angle k))) 0, ∫ t in Ioo 0 r,
        F (rot (angle k) (⟨R*Real.cos (angle k)+(r-t),y⟩ : ℂ))) +
        ∫ θ in Ioo 0 (angle k), ∫ t in Ioo 0 r, F ((R:ℂ)+(r-t) • direction θ)*(r-t)) := by
  let P := polygon k R
  let K := parallelRegion P r
  let W := halfWedge k
  have hPm := (regular_compact k R).measurableSet
  have hKc : IsCompact K := (regular_compact k R).add (isCompact_closedBall _ _)
  have hbd : K ⊆ closedBall 0 (R+r) := regular_parallel_bound hR.le
  have hi {A : Set ℂ} (ha : A ⊆ K) : IntegrableOn F A := Measure.integrableOn_of_bounded
    (ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono ha)) hF.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_eq_abs _).symm ▸ hC z)
  have hI : ∀ z, ((rot (2*angle k) z ∈ K) ↔ z ∈ K) ∧ ((starRingEnd ℂ) z ∈ K ↔ z ∈ K) := fun z =>
    ⟨parallel_isometry_mem (rot _).isometry (rot _).surjective (fun z => (regular_closed_invariant hk R z).1) r z,
     parallel_isometry_mem Complex.conjLIE.isometry Complex.conjLIE.surjective (fun z => (regular_closed_invariant hk R z).2) r z⟩
  have h1 := symmetric_region_integral hk (add_pos hR hr) hKc.measurableSet hbd hI F hF C hC hrot hconj
  have h2 := symmetric_region_integral hk hR hPm (regular_bounded hR.le) (regular_closed_invariant hk R) F hF C hC hrot hconj
  have hsplit : K ∩ W = (P ∩ W) ∪ regStrip k R r ∪ regCorner k R r := regular_partition hk hR hr
  have hsub : (P ∩ W) ∪ regStrip k R r ∪ regCorner k R r ⊆ K := hsplit ▸ inter_subset_left
  obtain ⟨hd0,hd1⟩ := regCell_disjoint (r:=r) hk hR
  rw [h1,h2,hsplit,setIntegral_union hd1 (regCorner_measurable k R r)
    (hi (subset_union_left.trans hsub)) (hi (subset_union_right.trans hsub)),
    setIntegral_union hd0 (regStrip_measurable k R r) (hi (subset_union_left.trans (subset_union_left.trans hsub)))
      (hi (subset_union_right.trans (subset_union_left.trans hsub))),
    regStrip_integral k R hr F hF C hC,regCorner_integral hk R hr F hF C hC]
  ring

lemma regular_parallel_area {k : ℕ} (hk : 3 ≤ k) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    (volume (parallelRegion (polygon k R) r)).toReal =
      CoverageRegularAnswer.polyArea k R + 2*k*R*Real.sin (angle k)*r + Real.pi*r^2 := by
  have H := regular_parallel_integral hk hR hr (fun _ => 1) measurable_const 1 (by simp) (by simp) (by simp)
  have ht : (∫ t in Ioo 0 r, r-t) = r^2/2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_sub (f:=fun _ => r) (g:=fun t => t) (continuous_const.intervalIntegrable _ _)
        (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id]
    simp [smul_eq_mul]; ring
  have hl := mul_pos hR (reg_angle_data hk).1
  simp only [one_mul,ht, setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioo,sub_zero,zero_sub,neg_neg,
    ENNReal.toReal_ofReal (regular_angle hk).1.le,ENNReal.toReal_ofReal hl.le,ENNReal.toReal_ofReal hr.le,
    regular_volume hk hR,mul_one] at H
  rw [H]
  have hka : (k:ℝ)*angle k = Real.pi := by unfold angle; field_simp
  linear_combination r^2 * hka

theorem regular_limit (k : ℕ) (R r : ℝ) (hk : 3 ≤ k) (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
      (CoverageRegularAnswer.polyArea k R + 2*k*R*Real.sin (angle k)*r
        + Real.pi*r^2 - (expected (centerLaw (polygon k R)) n r).toReal))
      atTop (𝓝 (CoverageRegularAnswer.constant k R r)) := by
  let S := polygon k R
  let K := parallelRegion S r
  have hKc : IsCompact K := (regular_compact k R).add (isCompact_closedBall _ _)
  have Hvol := regular_volume hk hR
  have hpos := reg_den_pos hk hR
  have hVpos := ENNReal.toReal_pos_iff.mp (Hvol.symm ▸ hpos)
  have hi := interior_limit (regular_compact k R).measurableSet (convex_convexHull ℝ _)
    hVpos.1.ne' hVpos.2.ne hr (show r ≤ r+2*R by linarith) (fun _ hv => reg_D hR hr hv)
  have H := hi.add (((regular_edge_limit hk hR hr).add (regular_corner_limit hk hR hr)).const_mul (2*(k:ℝ)))
  convert H.congr (f₂ := fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
      (CoverageRegularAnswer.polyArea k R + 2*k*R*Real.sin (angle k)*r + Real.pi*r^2 -
      (expected (centerLaw S) n r).toReal)) (fun n => ?_) using 2
  · simp [CoverageRegularAnswer.constant]
  · have hout (z : ℂ) (hz : z ∉ K) : overlap S r z = 0 := by
      have hem : closedBall z r ∩ S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hz (parallel_mem.mpr ⟨w,hw.2,(dist_comm _ _).le.trans (mem_closedBall.mp hw.1)⟩)
      simp [overlap,hem]
    rw [← regular_parallel_area hk hR hr, deficit (regular_compact k R).measurableSet hVpos.1.ne' hVpos.2.ne r
      hKc.measurableSet hKc.measure_lt_top.ne hout n]
    have hF : Measurable (fun z => (1-fr S r z)^n) := (measurable_const.sub (measurable_fr (regular_compact k R).measurableSet r)).pow_const n
    rw [regular_parallel_integral hk hR hr (fun z => (1-fr S r z)^n) hF 1
      (fun z => by
        rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (fr_le_one S hVpos.1.ne' hVpos.2.ne r z)) _)]
        exact pow_le_one₀ (sub_nonneg.mpr (fr_le_one S hVpos.1.ne' hVpos.2.ne _ _)) (sub_le_self _ (fr_nonneg _ _ _)))
      (fun z => by simp only [S, regular_fr_rotation hk])
      (fun z => by simp only [S, regular_fr_conj hk])]
    ring
/-- Conjunct 2 (disc). -/
theorem part2 (R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(2/3:ℝ) *
      (Real.pi*(R+r)^2-(expected (centerLaw (closedBall 0 R)) n r).toReal))
      atTop (𝓝 (CoverageAnswer.circleCoefficient R r)) := by
  exact disc_limit R r hR hr

/-- Conjunct 3 (square). -/
theorem part3 (s r : ℝ) (hs : 0 < s) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
      (s^2+4*s*r+Real.pi*r^2-(expected (centerLaw (CoveragePolygon.square s)) n r).toReal))
      atTop (𝓝 (2*Real.sqrt 2*r*s*(Real.Gamma (3/4))^2)) := by
  exact square_limit s r hs hr

/-- Conjunct 4 (regular k-gon). -/
theorem part4 (k : ℕ) (R r : ℝ) (hk : 3 ≤ k) (hR : 0 < R) (hr : 0 < r) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ) *
      (CoverageRegularAnswer.polyArea k R + 2*k*R*Real.sin (CoverageRegularPolygon.angle k)*r
        + Real.pi*r^2 -
        (expected (centerLaw (CoverageRegularPolygon.polygon k R)) n r).toReal))
      atTop (𝓝 (CoverageRegularAnswer.constant k R r)) := by
  exact regular_limit k R r hk hR hr

end OMA.P106250

theorem OMA.solution : type_of% @OMA.S_mo_106250.main :=
  ⟨OMA.P106250.part1, fun R r hR hr => OMA.P106250.part2 R r hR hr,
    fun s r hs hr => OMA.P106250.part3 s r hs hr,
    fun k R r hk hR hr => OMA.P106250.part4 k R r hk hR hr⟩
