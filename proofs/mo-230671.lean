import OMAStatements.S_mo_230671

/-!
# mo-230671: high level sets of a distance sum (or average) are circles

One argument covers both settings of the question. Let `μ` be a nonzero finite measure and let
`e` be measurable with `‖e x‖ ≤ R`. Put `F(z) = ∫ |z − e x| dμ` and `m = μ(univ)`.

* `m(‖z‖ − R) ≤ F z ≤ m(‖z‖ + R)`, and `F` is `m`-Lipschitz (`F_lower`, `F_upper`, `F_continuous`).
* Along a unit ray, `r ↦ F(r u)` is strictly increasing for `r ≥ R`. Pointwise,
  `|r₂u − y|² − |r₁u − y|² ≥ (r₂ − r₁)(r₂ + r₁ − 2R) > 0` when `|y| ≤ R`, which gives a uniform gap
  (`F_strict_ray`).
* For `t > 2Rm`, each ray meets `{F = t}` beyond `R`, by the intermediate value theorem on
  `[R, t/m + R]` (`exists_on_ray`).
* So `z ↦ z/‖z‖` is a continuous bijection from the compact level set onto the unit circle, hence a
  homeomorphism (`level_homeo`).
* Three foci: the counting measure on `Fin 3`. Compact group: a Haar measure (finite, nonzero)
  pushed through the embedding, whose range is compact.
-/

namespace Sol230671

open MeasureTheory Set OMA.S_mo_230671

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The averaged distance function `F(z) = ∫ |z - e x| dμ`. -/
def F {X : Type*} [MeasurableSpace X] (μ : Measure X) (e : X → E2) (z : E2) : ℝ :=
  ∫ x, dist z (e x) ∂μ

/-! ### Basic estimates (worker A) -/

lemma integrable_dist {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (e : X → E2) (he : Measurable e) {R : ℝ} (hR : ∀ x, ‖e x‖ ≤ R) (z : E2) :
    Integrable (fun x => dist z (e x)) μ := by
  have hm : Measurable (fun x => dist z (e x)) := measurable_const.dist he
  refine Integrable.of_bound hm.aestronglyMeasurable (‖z‖ + R) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  linarith [dist_le_norm_add_norm z (e x), hR x]

lemma F_upper {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (e : X → E2) (he : Measurable e) {R : ℝ} (hR : ∀ x, ‖e x‖ ≤ R) (z : E2) :
    F μ e z ≤ (μ univ).toReal * (‖z‖ + R) := by
  have h : ∫ x, dist z (e x) ∂μ ≤ ∫ _x, (‖z‖ + R) ∂μ :=
    integral_mono (integrable_dist μ e he hR z) (integrable_const _)
      (fun x => by linarith [dist_le_norm_add_norm z (e x), hR x])
  rw [integral_const, smul_eq_mul, measureReal_def] at h
  exact h

lemma F_lower {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (e : X → E2) (he : Measurable e) {R : ℝ} (hR : ∀ x, ‖e x‖ ≤ R) (z : E2) :
    (μ univ).toReal * (‖z‖ - R) ≤ F μ e z := by
  have h : ∫ _x, (‖z‖ - R) ∂μ ≤ ∫ x, dist z (e x) ∂μ :=
    integral_mono (integrable_const _) (integrable_dist μ e he hR z)
      (fun x => by
        have h1 : ‖z‖ - ‖e x‖ ≤ ‖z - e x‖ := norm_sub_norm_le z (e x)
        rw [dist_eq_norm]
        linarith [hR x])
  rw [integral_const, smul_eq_mul, measureReal_def] at h
  exact h

lemma F_continuous {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (e : X → E2) (he : Measurable e) {R : ℝ} (hR : ∀ x, ‖e x‖ ≤ R) :
    Continuous (F μ e) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (μ univ).toReal)
    (fun z w => ?_)).continuous
  rw [Real.dist_eq, Real.coe_toNNReal _ ENNReal.toReal_nonneg]
  unfold F
  rw [← integral_sub (integrable_dist μ e he hR z) (integrable_dist μ e he hR w)]
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => dist z (e x) - dist w (e x)) (C := dist z w)
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs]
      exact abs_dist_sub_le z w (e x)))
  rw [Real.norm_eq_abs, measureReal_def] at h
  linarith

/-! ### Strictly increasing along rays beyond `R` (worker B) -/

lemma ray_dist_sq (u y : E2) (hu : ‖u‖ = 1) (r : ℝ) :
    dist (r • u) y ^ 2 = r ^ 2 - 2 * r * inner ℝ u y + ‖y‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, real_inner_smul_left, hu,
    Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma ray_dist_le (u y : E2) (hu : ‖u‖ = 1) {R r : ℝ} (hy : ‖y‖ ≤ R) (hr : 0 ≤ r) :
    dist (r • u) y ≤ r + R := by
  calc dist (r • u) y ≤ ‖r • u‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
    _ ≤ r + R := by
      rw [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]; linarith

lemma ray_pointwise {u y : E2} (hu : ‖u‖ = 1) {R r₁ r₂ : ℝ} (hR0 : 0 ≤ R) (hy : ‖y‖ ≤ R)
    (h₁ : R ≤ r₁) (h₁₂ : r₁ < r₂) :
    dist (r₁ • u) y + (r₂ - r₁) * (r₂ + r₁ - 2 * R) / (r₁ + r₂ + 2 * R)
      ≤ dist (r₂ • u) y := by
  have ha : inner ℝ u y ≤ R := by
    have := real_inner_le_norm u y
    rw [hu, one_mul] at this
    linarith
  have h1 := ray_dist_sq u y hu r₁
  have h2 := ray_dist_sq u y hu r₂
  have ht1 := ray_dist_le u y hu hy (by linarith : (0 : ℝ) ≤ r₁)
  have ht2 := ray_dist_le u y hu hy (by linarith : (0 : ℝ) ≤ r₂)
  have hd1 : 0 ≤ dist (r₁ • u) y := dist_nonneg
  have hd2 : 0 ≤ dist (r₂ • u) y := dist_nonneg
  set d₁ := dist (r₁ • u) y
  set d₂ := dist (r₂ • u) y
  have hS : 0 < r₁ + r₂ + 2 * R := by linarith
  have hκ0 : 0 ≤ (r₂ - r₁) * (r₂ + r₁ - 2 * R) := by
    apply mul_nonneg <;> linarith
  have hκ : (r₂ - r₁) * (r₂ + r₁ - 2 * R) ≤ d₂ ^ 2 - d₁ ^ 2 := by
    rw [h1, h2]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁₂.le) (sub_nonneg.mpr ha)]
  have hle : d₁ ≤ d₂ := by nlinarith
  have key : (r₂ - r₁) * (r₂ + r₁ - 2 * R) ≤ (d₂ - d₁) * (r₁ + r₂ + 2 * R) := by
    nlinarith [mul_le_mul_of_nonneg_left (show d₁ + d₂ ≤ r₁ + r₂ + 2 * R by linarith)
      (sub_nonneg.mpr hle)]
  have : (r₂ - r₁) * (r₂ + r₁ - 2 * R) / (r₁ + r₂ + 2 * R) ≤ d₂ - d₁ :=
    (div_le_iff₀ hS).mpr key
  linarith

lemma F_strict_ray {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (e : X → E2) (he : Measurable e) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x, ‖e x‖ ≤ R) {u : E2} (hu : ‖u‖ = 1) {r₁ r₂ : ℝ} (h₁ : R ≤ r₁) (h₁₂ : r₁ < r₂) :
    F μ e (r₁ • u) < F μ e (r₂ • u) := by
  have hint1 := integrable_dist μ e he hR (r₁ • u)
  have hint2 := integrable_dist μ e he hR (r₂ • u)
  set c := (r₂ - r₁) * (r₂ + r₁ - 2 * R) / (r₁ + r₂ + 2 * R) with hc
  have hcpos : 0 < c := by
    apply div_pos
    · apply mul_pos <;> linarith
    · linarith
  have hm : 0 < (μ univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)
  have hmono : ∫ x, (dist (r₁ • u) (e x) + c) ∂μ ≤ ∫ x, dist (r₂ • u) (e x) ∂μ :=
    integral_mono (hint1.add (integrable_const c)) hint2
      (fun x => ray_pointwise hu hR0 (hR x) h₁ h₁₂)
  rw [integral_add hint1 (integrable_const c), integral_const, smul_eq_mul,
    measureReal_def] at hmono
  have hpos : 0 < (μ univ).toReal * c := mul_pos hm hcpos
  unfold F
  linarith

/-! ### Every ray beyond `R` meets each high level (worker C) -/

lemma exists_on_ray {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (e : X → E2) (he : Measurable e) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x, ‖e x‖ ≤ R) {u : E2} (hu : ‖u‖ = 1) {t : ℝ}
    (ht : (μ univ).toReal * (2 * R) < t) :
    ∃ r : ℝ, R < r ∧ F μ e (r • u) = t := by
  set m := (μ univ).toReal with hm_def
  have hm : 0 < m := by
    rw [hm_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)
  have hnorm : ∀ r : ℝ, 0 ≤ r → ‖r • u‖ = r := by
    intro r hr
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  have hFR : F μ e (R • u) < t := by
    have h := F_upper μ e he hR (R • u)
    rw [hnorm R hR0] at h
    have h2 : R + R = 2 * R := by ring
    rw [h2] at h
    exact lt_of_le_of_lt h ht
  have htm : 0 ≤ t / m := by
    apply div_nonneg _ hm.le
    nlinarith
  set r₁ := t / m + R with hr₁_def
  have hRr₁ : R ≤ r₁ := by linarith
  have hFr₁ : t ≤ F μ e (r₁ • u) := by
    have h := F_lower μ e he hR (r₁ • u)
    rw [hnorm r₁ (by linarith)] at h
    have h2 : m * (r₁ - R) = t := by
      rw [hr₁_def]
      field_simp
      ring
    rw [h2] at h
    exact h
  have hcont : Continuous (fun r : ℝ => F μ e (r • u)) :=
    (F_continuous μ e he hR).comp (continuous_id.smul continuous_const)
  have hmem : t ∈ Icc ((fun r : ℝ => F μ e (r • u)) R) ((fun r : ℝ => F μ e (r • u)) r₁) :=
    ⟨hFR.le, hFr₁⟩
  obtain ⟨r, ⟨hr1, _⟩, hr⟩ := intermediate_value_Icc hRr₁ hcont.continuousOn hmem
  refine ⟨r, lt_of_le_of_ne hr1 ?_, hr⟩
  rintro rfl
  exact absurd hr (ne_of_lt hFR)

/-! ### The level set is a circle (worker D) -/

lemma level_homeo {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (e : X → E2) (he : Measurable e) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ x, ‖e x‖ ≤ R) {t : ℝ} (ht : (μ univ).toReal * (2 * R) < t) :
    Nonempty ({z | F μ e z = t} ≃ₜ Metric.sphere (0 : E2) 1) := by
  have hm : 0 < (μ univ).toReal :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ) (measure_ne_top μ univ)
  have hnorm : ∀ z : E2, F μ e z = t → R < ‖z‖ := by
    intro z hz
    by_contra h
    push Not at h
    have h1 := F_upper μ e he hR z
    have h2 : (μ univ).toReal * (‖z‖ + R) ≤ (μ univ).toReal * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) hm.le
    linarith
  have hne : ∀ z : {z | F μ e z = t}, ‖(z : E2)‖ ≠ 0 := by
    intro z h0
    have := hnorm z z.2
    linarith
  let φ : {z | F μ e z = t} → Metric.sphere (0 : E2) 1 := fun z =>
    ⟨‖(z : E2)‖⁻¹ • (z : E2), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne z)]⟩
  have hφc : Continuous φ := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ hne).smul continuous_subtype_val
  have hφi : Function.Injective φ := by
    intro z w hzw
    have hv : ‖(z : E2)‖⁻¹ • (z : E2) = ‖(w : E2)‖⁻¹ • (w : E2) := congrArg Subtype.val hzw
    set u := ‖(z : E2)‖⁻¹ • (z : E2) with hu_def
    have hu : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne z)]
    have hz : (z : E2) = ‖(z : E2)‖ • u := by
      rw [hu_def, smul_smul, mul_inv_cancel₀ (hne z), one_smul]
    have hw : (w : E2) = ‖(w : E2)‖ • u := by
      rw [hv, smul_smul, mul_inv_cancel₀ (hne w), one_smul]
    have hFz : F μ e z = t := z.2
    have hFw : F μ e w = t := w.2
    have hRz := hnorm z z.2
    have hRw := hnorm w w.2
    rcases lt_trichotomy ‖(z : E2)‖ ‖(w : E2)‖ with hlt | heq | hgt
    · have := F_strict_ray μ hμ e he hR0 hR hu hRz.le hlt
      rw [← hz, ← hw] at this
      linarith
    · apply Subtype.ext
      rw [hz, hw, heq]
    · have := F_strict_ray μ hμ e he hR0 hR hu hRw.le hgt
      rw [← hz, ← hw] at this
      linarith
  have hφs : Function.Surjective φ := by
    intro u
    have hu : ‖(u : E2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    obtain ⟨r, hr, hrt⟩ := exists_on_ray μ hμ e he hR0 hR hu ht
    have hr0 : 0 < r := lt_of_le_of_lt hR0 hr
    refine ⟨⟨r • (u : E2), hrt⟩, ?_⟩
    apply Subtype.ext
    change ‖r • (u : E2)‖⁻¹ • (r • (u : E2)) = u
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hr0, smul_smul,
      inv_mul_cancel₀ hr0.ne', one_smul]
  have hclosed : IsClosed {z | F μ e z = t} :=
    isClosed_eq (F_continuous μ e he hR) continuous_const
  have hbdd : Bornology.IsBounded {z | F μ e z = t} := by
    apply (Metric.isBounded_closedBall (x := (0 : E2)) (r := t / (μ univ).toReal + R)).subset
    intro z hz
    have hz' : F μ e z = t := hz
    have h1 := F_lower μ e he hR z
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖z‖ - R ≤ t / (μ univ).toReal := by
      rw [le_div_iff₀ hm]
      linarith
    linarith
  have hcpt : IsCompact {z | F μ e z = t} := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have : CompactSpace {z | F μ e z = t} := isCompact_iff_compactSpace.mp hcpt
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩) hφc⟩

/-! ### The two settings of the source (worker E) -/

lemma levelThree_eq (a b c : E2) (t : ℝ) :
    levelThree a b c t = {z | F (Measure.count : Measure (Fin 3)) ![a, b, c] z = t} := by
  ext z
  simp [levelThree, F, Fin.sum_univ_three]

lemma count_finite : IsFiniteMeasure (Measure.count : Measure (Fin 3)) := by
  infer_instance

lemma count_ne_zero : (Measure.count : Measure (Fin 3)) ≠ 0 := by
  simp

lemma three_bound (a b c : E2) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ‖(![a, b, c] : Fin 3 → E2) x‖ ≤ R := by
  refine ⟨‖a‖ + ‖b‖ + ‖c‖, by positivity, fun x => ?_⟩
  fin_cases x <;> simp <;> linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]

lemma group_finite {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    IsFiniteMeasure μ := by
  infer_instance

lemma group_ne_zero {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    μ ≠ 0 := by
  exact NeZero.ne μ

lemma group_bound {G : Type} [TopologicalSpace G] [CompactSpace G] {e : G → E2}
    (he : Topology.IsEmbedding e) : ∃ R : ℝ, 0 ≤ R ∧ ∀ x, ‖e x‖ ≤ R := by
  obtain ⟨R, hR⟩ := (isCompact_range he.continuous).isBounded.exists_norm_le
  exact ⟨max R 0, le_max_right _ _, fun x => (hR _ (mem_range_self x)).trans (le_max_left _ _)⟩

end

end Sol230671

open Sol230671 in
theorem OMA.solution : type_of% @OMA.S_mo_230671.main := by
  refine ⟨fun a b c => ?_, fun G _ _ _ _ _ _ μ _ e he => ?_⟩
  · obtain ⟨R, hR0, hR⟩ := three_bound a b c
    have := count_finite
    refine ⟨((MeasureTheory.Measure.count : MeasureTheory.Measure (Fin 3)) Set.univ).toReal * (2 * R) + 1,
      fun t ht => ?_⟩
    rw [levelThree_eq]
    exact level_homeo _ count_ne_zero _ (measurable_of_finite _) hR0 hR (by linarith)
  · obtain ⟨R, hR0, hR⟩ := group_bound he
    have := group_finite μ
    refine ⟨(μ Set.univ).toReal * (2 * R) + 1, fun t ht => ?_⟩
    exact level_homeo μ (group_ne_zero μ) e he.continuous.measurable hR0 hR (by linarith)
