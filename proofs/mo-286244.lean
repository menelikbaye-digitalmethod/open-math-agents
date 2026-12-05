import OMAStatements.S_mo_286244

/-!
# mo-286244: an affine characterization of ellipsoids? No, already in the plane.

Counterexample: the affine-regular hexagon `K = {|x| ≤ c, |y| ≤ c, |x - y| ≤ c}`, `c = 1/√3`, of
area `3c² = 1`. For every boundary point `x`, the hull of `K` and its reflection `2x - K` has area
`7c² = 7/3`, so `f_K` is constant, but `K` is not an ellipse.

* `K` is centrally symmetric and convex, so the hull of `K ∪ (2x - K)` is `K` swept along the
  segment from `0` to `2x`, the Minkowski sum `K + [0, 2x]` (`hull_eq`).
* Sweeping a compact convex set `A` horizontally by `L` adds `L` times the length of its
  projection to the vertical axis (`volume_add_hsegment`, by Cavalieri: each horizontal slice, an
  interval, grows by `L`).
* The maps `(u, v) ↦ (u - v, u)` (order 6) and `-id` have determinant one and preserve `K`, so
  they preserve `f_K`; they carry every boundary point to the edge `(c, s)`, `0 ≤ s ≤ c`
  (`f_invariant`, `f_eq_edge`).
* On that edge, the shear `(u, v) ↦ (u, v - (s/c) u)` of determinant one turns `[0, 2x]` into the
  horizontal segment of length `2c` and keeps the projection of `K` of length `2c`, so
  `f_K(c, s) = 3c² + 2c · 2c = 7c²` (`f_edge`; area `K_volume` by the same sweep of a parallelogram).
* An ellipse is strictly convex and `K` has a straight edge (`not_ellipsoid`).
-/

namespace Sol286244

open MeasureTheory Set
open scoped Pointwise

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The point `(a, b)`. -/
def pt (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

/-- Half-width of the hexagon, chosen so that its area is `3 c² = 1`. -/
def c : ℝ := 1 / Real.sqrt 3

/-- The affine-regular hexagon `|x| ≤ c, |y| ≤ c, |x - y| ≤ c`. -/
def K : Set E2 := {x | |x 0| ≤ c ∧ |x 1| ≤ c ∧ |x 0 - x 1| ≤ c}

/-- The linear map of `E2` with matrix `M`. -/
abbrev lin (M : Matrix (Fin 2) (Fin 2) ℝ) : E2 →ₗ[ℝ] E2 := Matrix.toEuclideanLin M

/-- `(u, v) ↦ (u, v - t u)`. -/
def shearM (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -t, 1]
/-- `(u, v) ↦ (u - v, u)`, a symmetry of the hexagon of order 6. -/
def rotM : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 1, 0]
/-- `(u, v) ↦ (v, v - u)`, the inverse of `rotM`. -/
def rotInvM : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 1]
/-- `(u, v) ↦ (-u, -v)`. -/
def negM : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -1]

lemma c_pos : 0 < c := by
  unfold c
  positivity

lemma c_sq : c ^ 2 = 1 / 3 := by
  unfold c
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-! ### The hexagon (worker A) -/

lemma K_isClosed : IsClosed K := by
  have h0 : Continuous (fun x : E2 => x 0) := by fun_prop
  have h1 : Continuous (fun x : E2 => x 1) := by fun_prop
  exact (isClosed_le (continuous_abs.comp h0) continuous_const).inter
    ((isClosed_le (continuous_abs.comp h1) continuous_const).inter
      (isClosed_le (continuous_abs.comp (h0.sub h1)) continuous_const))

lemma K_isCompact : IsCompact K := by
  apply Metric.isCompact_of_isClosed_isBounded K_isClosed
  rw [Metric.isBounded_iff_subset_closedBall (0 : E2)]
  have hc := c_pos
  refine ⟨2 * c, fun x hx => ?_⟩
  obtain ⟨h0, h1, -⟩ := hx
  rw [EuclideanSpace.closedBall_zero_eq _ (by linarith)]
  show ∑ i, x i ^ 2 ≤ (2 * c) ^ 2
  rw [Fin.sum_univ_two]
  rw [abs_le] at h0 h1
  nlinarith [h0.1, h0.2, h1.1, h1.2]

lemma K_convex : Convex ℝ K := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  rw [abs_le] at hx0 hx1 hx2 hy0 hy1 hy2
  refine ⟨?_, ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> nlinarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> nlinarith

lemma K_interior : (interior K).Nonempty := by
  have hc := c_pos
  have h0 : Continuous (fun x : E2 => x 0) := by fun_prop
  have h1 : Continuous (fun x : E2 => x 1) := by fun_prop
  let U : Set E2 := {x | |x 0| < c ∧ |x 1| < c ∧ |x 0 - x 1| < c}
  have hU : IsOpen U :=
    (isOpen_lt (continuous_abs.comp h0) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp h1) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (h0.sub h1)) continuous_const))
  have hUK : U ⊆ K := fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩
  refine ⟨0, interior_mono hUK (hU.interior_eq.symm ▸ ?_)⟩
  show |(0 : E2) 0| < c ∧ |(0 : E2) 1| < c ∧ |(0 : E2) 0 - (0 : E2) 1| < c
  simp [hc]

lemma K_neg {y : E2} (hy : y ∈ K) : -y ∈ K := by
  obtain ⟨h0, h1, h2⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simpa [PiLp.neg_apply] using h0
  · simpa [PiLp.neg_apply] using h1
  · rw [PiLp.neg_apply, PiLp.neg_apply, neg_sub_neg, abs_sub_comm]
    exact h2

/-- For the centrally symmetric convex `K`, the hull of `K` and its reflection in `x` is `K` swept
along the segment from `0` to `2x`. -/
lemma hull_eq (x : E2) :
    convexHull ℝ (K ∪ (fun y => (2 : ℝ) • x - y) '' K) = K + segment ℝ 0 ((2 : ℝ) • x) := by
  apply Subset.antisymm
  · apply convexHull_min _ (K_convex.add (convex_segment _ _))
    rintro z (hz | ⟨y, hy, rfl⟩)
    · have := Set.add_mem_add hz (left_mem_segment ℝ (0 : E2) ((2 : ℝ) • x))
      rwa [add_zero] at this
    · have := Set.add_mem_add (K_neg hy) (right_mem_segment ℝ (0 : E2) ((2 : ℝ) • x))
      convert this using 1
      exact sub_eq_neg_add _ _
  · rintro z ⟨y, hy, s, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    have hp : y ∈ K ∪ (fun y => (2 : ℝ) • x - y) '' K := Or.inl hy
    have hq : (2 : ℝ) • x - -y ∈ K ∪ (fun y => (2 : ℝ) • x - y) '' K :=
      Or.inr ⟨-y, K_neg hy, rfl⟩
    have := convex_convexHull ℝ _ (subset_convexHull ℝ _ hp) (subset_convexHull ℝ _ hq) ha hb hab
    convert this using 1
    obtain rfl : a = 1 - b := by linarith
    module

/-! ### Sweeping horizontally adds width × height (worker B) -/

lemma pt_add (a b c d : ℝ) : pt a b + pt c d = pt (a + c) (b + d) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_sub (a b c d : ℝ) : pt a b - pt c d = pt (a - c) (b - d) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_smul (t a b : ℝ) : t • pt a b = pt (t * a) (t * b) := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_zero : pt 0 0 = 0 := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_apply_zero (a b : ℝ) : pt a b 0 = a := by simp [pt]

lemma pt_apply_one (a b : ℝ) : pt a b 1 = b := by simp [pt]

lemma eq_pt (x : E2) : x = pt (x 0) (x 1) := by
  ext i; fin_cases i <;> simp [pt]

lemma mem_hseg {L : ℝ} (hL : 0 ≤ L) {s : E2} :
    s ∈ segment ℝ 0 (pt L 0) ↔ ∃ t ∈ Icc 0 L, s = pt t 0 := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨b * L, ⟨by positivity, by nlinarith⟩, ?_⟩
    rw [smul_zero, zero_add, pt_smul, mul_zero]
  · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
    rcases hL.eq_or_lt with h | h
    · have : t = 0 := by linarith
      rw [this, pt_zero]
      exact left_mem_segment ℝ 0 _
    · refine ⟨1 - t / L, t / L, ?_, by positivity, by ring, ?_⟩
      · rw [sub_nonneg, div_le_one h]; exact htL
      · rw [smul_zero, zero_add, pt_smul, mul_zero, div_mul_cancel₀ t h.ne']

lemma slice_add_hseg {A : Set E2} {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    {u : ℝ | pt u y ∈ A + segment ℝ 0 (pt L 0)} = {u : ℝ | pt u y ∈ A} + Icc 0 L := by
  ext u
  constructor
  · intro hu
    obtain ⟨a, ha, s, hs, hsum⟩ := Set.mem_add.1 hu
    obtain ⟨t, ht, rfl⟩ := (mem_hseg hL).1 hs
    have : a = pt (u - t) y := by rw [eq_sub_of_add_eq hsum, pt_sub, sub_zero]
    refine Set.mem_add.2 ⟨u - t, ?_, t, ht, by ring⟩
    show pt (u - t) y ∈ A
    rw [← this]; exact ha
  · intro hu
    obtain ⟨v, hv, t, ht, rfl⟩ := Set.mem_add.1 hu
    show pt (v + t) y ∈ A + segment ℝ 0 (pt L 0)
    refine Set.mem_add.2 ⟨pt v y, hv, pt t 0, (mem_hseg hL).2 ⟨t, ht, rfl⟩, ?_⟩
    rw [pt_add, add_zero]

lemma Icc_add_Icc_zero {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L) :
    Icc a b + Icc 0 L = Icc a (b + L) := by
  apply Subset.antisymm
  · simpa using Set.Icc_add_Icc_subset a b 0 L
  · rintro x ⟨hax, hxb⟩
    rcases le_total x b with h | h
    · exact Set.mem_add.2 ⟨x, ⟨hax, h⟩, 0, ⟨le_rfl, hL⟩, add_zero x⟩
    · exact Set.mem_add.2 ⟨b, ⟨hab, le_rfl⟩, x - b, ⟨by linarith, by linarith⟩, by ring⟩

lemma volume_add_Icc {C : Set ℝ} (hC : IsCompact C) (hCc : Convex ℝ C) (hne : C.Nonempty)
    {L : ℝ} (hL : 0 ≤ L) : volume (C + Icc 0 L) = volume C + ENNReal.ofReal L := by
  have hab : sInf C ≤ sSup C := csInf_le_csSup hne hC.bddBelow hC.bddAbove
  have hC' : C = Icc (sInf C) (sSup C) := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨csInf_le hC.bddBelow hx, le_csSup hC.bddAbove hx⟩
    · exact hCc.ordConnected.out (hC.sInf_mem hne) (hC.sSup_mem hne)
  rw [hC', Icc_add_Icc_zero hab hL, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (sub_nonneg.2 hab) hL]
  congr 1
  ring

lemma slice_eq_image (A : Set E2) (y : ℝ) :
    {u : ℝ | pt u y ∈ A} = (fun x : E2 => x 0) '' (A ∩ {x | x 1 = y}) := by
  ext u
  constructor
  · intro hu
    exact ⟨pt u y, ⟨hu, pt_apply_one u y⟩, pt_apply_zero u y⟩
  · rintro ⟨x, ⟨hx, hx1⟩, rfl⟩
    show pt (x 0) y ∈ A
    rw [← show x 1 = y from hx1, ← eq_pt]
    exact hx

lemma slice_isCompact {A : Set E2} (hA : IsCompact A) (y : ℝ) :
    IsCompact {u : ℝ | pt u y ∈ A} := by
  rw [slice_eq_image]
  exact (hA.inter_right (isClosed_eq (by fun_prop) continuous_const)).image (by fun_prop)

lemma slice_convex {A : Set E2} (hA : Convex ℝ A) (y : ℝ) :
    Convex ℝ {u : ℝ | pt u y ∈ A} := by
  intro u hu v hv a b ha hb hab
  have := hA hu hv ha hb hab
  show pt (a • u + b • v) y ∈ A
  convert this using 1
  simp only [smul_eq_mul]
  rw [pt_smul, pt_smul, pt_add, ← add_mul, hab, one_mul]

lemma volume_eq_lintegral_slice {S : Set E2} (hS : MeasurableSet S) :
    volume S = ∫⁻ y, volume {u : ℝ | pt u y ∈ S} := by
  have hmp := (PiLp.volume_preserving_toLp (Fin 2)).comp
    (volume_preserving_finTwoArrow ℝ).symm
  rw [← hmp.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm (hmp.measurable hS)]
  congr 1

lemma volume_add_hsegment {A : Set E2} (hA : IsCompact A) (hAc : Convex ℝ A) {L : ℝ}
    (hL : 0 ≤ L) :
    volume (A + segment ℝ 0 (pt L 0)) =
      volume A + ENNReal.ofReal L * volume ((fun x : E2 => x 1) '' A) := by
  have hseg : IsCompact (segment ℝ (0 : E2) (pt L 0)) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hS : IsCompact (A + segment ℝ 0 (pt L 0)) := hA.add hseg
  rw [volume_eq_lintegral_slice hS.measurableSet, volume_eq_lintegral_slice hA.measurableSet]
  have hP : MeasurableSet ((fun x : E2 => x 1) '' A) := (hA.image (by fun_prop)).measurableSet
  rw [← lintegral_indicator_const hP, ← lintegral_add_right _ (measurable_const.indicator hP)]
  congr 1
  funext y
  rw [slice_add_hseg hL]
  by_cases hy : y ∈ (fun x : E2 => x 1) '' A
  · rw [indicator_of_mem hy]
    refine volume_add_Icc (slice_isCompact hA y) (slice_convex hAc y) ?_ hL
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨x 0, ?_⟩
    show pt (x 0) (x 1) ∈ A
    rw [← eq_pt]
    exact hx
  · rw [indicator_of_notMem hy, add_zero]
    have : {u : ℝ | pt u y ∈ A} = ∅ := by
      ext u
      simp only [mem_empty_iff_false, iff_false]
      intro hu
      exact hy ⟨pt u y, hu, pt_apply_one u y⟩
    rw [this, Set.empty_add]

/-! ### The area of the hexagon (worker C) -/

/-- The box `[-c, 0] × [0, c]`. -/
def boxC : Set E2 := {x | -c ≤ x 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ c}

/-- The parallelogram with vertices `0, (0,c), (-c,0), (-c,-c)`. -/
def parC : Set E2 := {x | -c ≤ x 0 ∧ x 0 ≤ 0 ∧ 0 ≤ x 1 - x 0 ∧ x 1 - x 0 ≤ c}

lemma ptC_apply0 (a b : ℝ) : pt a b 0 = a := by simp [pt]

lemma ptC_apply1 (a b : ℝ) : pt a b 1 = b := by simp [pt]

lemma ptC_ext {x y : E2} (h0 : x 0 = y 0) (h1 : y 1 = x 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1.symm

lemma linC_apply0 (M : Matrix (Fin 2) (Fin 2) ℝ) (x : E2) :
    lin M x 0 = M 0 0 * x 0 + M 0 1 * x 1 := by
  simp [lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma linC_apply1 (M : Matrix (Fin 2) (Fin 2) ℝ) (x : E2) :
    lin M x 1 = M 1 0 * x 0 + M 1 1 * x 1 := by
  simp [lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma boxC_volume : volume boxC = ENNReal.ofReal (c ^ 2) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv
    (Icc ![-c, 0] ![0, c])
  have hset : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Icc ![-c, 0] ![0, c]) = boxC := by
    ext x
    simp [boxC, Pi.le_def, Fin.forall_fin_two]
    tauto
  rw [hset] at h
  rw [h, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp
  rw [sq, ENNReal.ofReal_mul c_pos.le]

lemma parC_eq : parC = lin !![1, 0; 1, 1] '' boxC := by
  ext x
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨pt (x 0) (x 1 - x 0), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals simp only [ptC_apply0, ptC_apply1]
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · apply ptC_ext
      · simp [linC_apply0, ptC_apply0, ptC_apply1]
      · simp [linC_apply1, ptC_apply0, ptC_apply1]
  · rintro ⟨y, ⟨h1, h2, h3, h4⟩, rfl⟩
    simp only [parC, Set.mem_ofPred_eq, linC_apply0, linC_apply1]
    simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

lemma parC_volume : volume parC = ENNReal.ofReal (c ^ 2) := by
  rw [parC_eq, MeasureTheory.Measure.addHaar_image_linearMap, boxC_volume]
  rw [lin, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  simp [Matrix.det_fin_two_of]

lemma parC_sub_K : parC ⊆ K := by
  rintro x ⟨h1, h2, h3, h4⟩
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
    abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma parC_isClosed : IsClosed parC := by
  have h0 : Continuous fun x : E2 => x 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun x : E2 => x 1 := PiLp.continuous_apply 2 _ 1
  have h10 : Continuous fun x : E2 => x 1 - x 0 := h1.sub h0
  have e : parC = {x : E2 | -c ≤ x 0} ∩ ({x : E2 | x 0 ≤ 0} ∩
      ({x : E2 | 0 ≤ x 1 - x 0} ∩ {x : E2 | x 1 - x 0 ≤ c})) := rfl
  rw [e]
  exact (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
    ((isClosed_le continuous_const h10).inter (isClosed_le h10 continuous_const)))

lemma parC_isCompact : IsCompact parC :=
  K_isCompact.of_isClosed_subset parC_isClosed parC_sub_K

lemma parC_convex : Convex ℝ parC := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  obtain rfl : b = 1 - a := by linarith
  simp only [parC, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]
  · nlinarith [mul_le_mul_of_nonneg_left hx4 ha, mul_le_mul_of_nonneg_left hy4 hb]

lemma memC_seg {z : E2} : z ∈ segment ℝ 0 (pt c 0) ↔ ∃ t ∈ Icc 0 c, z = pt t 0 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨θ * c, ⟨mul_nonneg h0 c_pos.le, by nlinarith [c_pos]⟩, ?_⟩
    apply ptC_ext
    · simp [ptC_apply0]
    · simp [ptC_apply1]
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    refine ⟨t / c, ⟨div_nonneg h0 c_pos.le, (div_le_one c_pos).2 h1⟩, ?_⟩
    apply ptC_ext
    · simp [ptC_apply0]
      field_simp [c_pos.ne']
    · simp [ptC_apply1]

lemma K_eq_parC_add : K = parC + segment ℝ 0 (pt c 0) := by
  have hc := c_pos
  ext x
  rw [Set.mem_add]
  constructor
  · rintro ⟨hx0, hx1, hx2⟩
    rw [abs_le] at hx0 hx1 hx2
    obtain ⟨hx0a, hx0b⟩ := hx0
    obtain ⟨hx1a, hx1b⟩ := hx1
    obtain ⟨hx2a, hx2b⟩ := hx2
    refine ⟨pt (x 0 - max 0 (x 0 - min 0 (x 1))) (x 1), ?_, pt (max 0 (x 0 - min 0 (x 1))) 0,
      memC_seg.2 ⟨max 0 (x 0 - min 0 (x 1)), ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · simp only [parC, Set.mem_ofPred_eq, ptC_apply0, ptC_apply1]
      simp only [max_def, min_def]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> linarith
    · exact le_max_left _ _
    · simp only [max_def, min_def]
      split_ifs <;> linarith
    · apply ptC_ext
      · simp [ptC_apply0]
      · simp [ptC_apply1]
  · rintro ⟨a, ⟨ha1, ha2, ha3, ha4⟩, z, hz, rfl⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := memC_seg.1 hz
    simp only [K, Set.mem_ofPred_eq, PiLp.add_apply, ptC_apply0, ptC_apply1, add_zero]
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩,
      abs_le.2 ⟨by linarith, by linarith⟩⟩

lemma parC_proj : (fun x : E2 => x 1) '' parC = Icc (-c) c := by
  have hc := c_pos
  ext y
  constructor
  · rintro ⟨x, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨pt (min 0 y) y, ?_, ptC_apply1 _ _⟩
    simp only [parC, Set.mem_ofPred_eq, ptC_apply0, ptC_apply1]
    simp only [min_def]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> linarith

lemma K_volume : volume K = ENNReal.ofReal (3 * c ^ 2) := by
  have hc := c_pos
  rw [K_eq_parC_add, volume_add_hsegment parC_isCompact parC_convex hc.le, parC_proj,
    Real.volume_Icc, parC_volume, ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_add (by positivity) (by nlinarith)]
  congr 1
  ring

/-! ### Linear maps of determinant one (worker D) -/

lemma lin_apply (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    lin M (pt a b) = pt (M 0 0 * a + M 0 1 * b) (M 1 0 * a + M 1 1 * b) := by
  ext i
  fin_cases i <;> simp [lin, pt, Matrix.toLpLin_apply]

lemma volume_image_lin {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) (s : Set E2) :
    volume (lin M '' s) = volume s := by
  rw [MeasureTheory.Measure.addHaar_image_linearMap]
  simp [lin, LinearMap.det_toLpLin, hM]

lemma lin_coord0 (M : Matrix (Fin 2) (Fin 2) ℝ) (x : E2) :
    lin M x 0 = M 0 0 * x 0 + M 0 1 * x 1 := by
  simp [lin, Matrix.toLpLin_apply]

lemma lin_coord1 (M : Matrix (Fin 2) (Fin 2) ℝ) (x : E2) :
    lin M x 1 = M 1 0 * x 0 + M 1 1 * x 1 := by
  simp [lin, Matrix.toLpLin_apply]

lemma lin_image_K_of {M N : Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ x ∈ K, lin M x ∈ K)
    (hN : ∀ x ∈ K, lin N x ∈ K) (hMN : ∀ x, lin M (lin N x) = x) : lin M '' K = K := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hM x hx
  · intro x hx
    exact ⟨lin N x, hN x hx, hMN x⟩

lemma rotM_mem {x : E2} (hx : x ∈ K) : lin rotM x ∈ K := by
  obtain ⟨h0, h1, h2⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · rw [lin_coord0]; simpa [rotM, sub_eq_add_neg] using h2
  · rw [lin_coord1]; simpa [rotM] using h0
  · rw [lin_coord0, lin_coord1]; simpa [rotM] using h1

lemma rotInvM_mem {x : E2} (hx : x ∈ K) : lin rotInvM x ∈ K := by
  obtain ⟨h0, h1, h2⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · rw [lin_coord0]; simpa [rotInvM] using h1
  · rw [lin_coord1]
    have e : rotInvM 1 0 * x 0 + rotInvM 1 1 * x 1 = -(x 0 - x 1) := by simp [rotInvM]; ring
    rw [e, abs_neg]
    exact h2
  · rw [lin_coord0, lin_coord1]; simpa [rotInvM] using h0

lemma negM_mem {x : E2} (hx : x ∈ K) : lin negM x ∈ K := by
  obtain ⟨h0, h1, h2⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · rw [lin_coord0]; simpa [negM] using h0
  · rw [lin_coord1]; simpa [negM] using h1
  · rw [lin_coord0, lin_coord1]
    have e : negM 0 0 * x 0 + negM 0 1 * x 1 - (negM 1 0 * x 0 + negM 1 1 * x 1) =
        -(x 0 - x 1) := by simp [negM]; ring
    rw [e, abs_neg]
    exact h2

lemma rot_rotInv (x : E2) : lin rotM (lin rotInvM x) = x := by
  ext i
  fin_cases i
  · simp [lin_coord0, lin_coord1, rotM, rotInvM]
  · simp [lin_coord0, lin_coord1, rotM, rotInvM]

lemma rotInv_rot (x : E2) : lin rotInvM (lin rotM x) = x := by
  ext i
  fin_cases i
  · simp [lin_coord0, lin_coord1, rotM, rotInvM]
  · simp [lin_coord0, lin_coord1, rotM, rotInvM]

lemma negM_negM (x : E2) : lin negM (lin negM x) = x := by
  ext i
  fin_cases i
  · simp [lin_coord0, lin_coord1, negM]
  · simp [lin_coord0, lin_coord1, negM]

lemma rot_image_K : lin rotM '' K = K :=
  lin_image_K_of (fun _ hx => rotM_mem hx) (fun _ hx => rotInvM_mem hx) rot_rotInv
lemma rotInv_image_K : lin rotInvM '' K = K :=
  lin_image_K_of (fun _ hx => rotInvM_mem hx) (fun _ hx => rotM_mem hx) rotInv_rot
lemma neg_image_K : lin negM '' K = K :=
  lin_image_K_of (fun _ hx => negM_mem hx) (fun _ hx => negM_mem hx) negM_negM

/-! ### Reduction to one edge (worker E) -/

lemma f_invariant {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.det = 1) (hK : lin M '' K = K)
    (x : E2) : OMA.S_mo_286244.f K (lin M x) = OMA.S_mo_286244.f K x := by
  unfold OMA.S_mo_286244.f
  have h1 : lin M '' ((fun y => (2 : ℝ) • x - y) '' K) =
      (fun y => (2 : ℝ) • lin M x - y) '' K := by
    conv_rhs => rw [← hK]
    rw [Set.image_image, Set.image_image]
    congr 1
    funext y
    simp [map_sub, map_smul]
  rw [← volume_image_lin hM (convexHull ℝ (K ∪ (fun y => (2 : ℝ) • x - y) '' K)),
    LinearMap.image_convexHull, Set.image_union, hK, h1]

lemma rotM_det : rotM.det = 1 := by
  rw [rotM, Matrix.det_fin_two_of]; norm_num

lemma rotInvM_det : rotInvM.det = 1 := by
  rw [rotInvM, Matrix.det_fin_two_of]; norm_num

lemma negM_det : negM.det = 1 := by
  rw [negM, Matrix.det_fin_two_of]; norm_num

lemma f_rot (y : E2) : OMA.S_mo_286244.f K (lin rotM y) = OMA.S_mo_286244.f K y :=
  f_invariant rotM_det rot_image_K y

lemma f_rotInv (y : E2) : OMA.S_mo_286244.f K (lin rotInvM y) = OMA.S_mo_286244.f K y :=
  f_invariant rotInvM_det rotInv_image_K y

lemma f_neg (y : E2) : OMA.S_mo_286244.f K (lin negM y) = OMA.S_mo_286244.f K y :=
  f_invariant negM_det neg_image_K y

/-- Every boundary point is carried to a point `(c, s)`, `0 ≤ s ≤ c`, of one edge by a symmetry. -/
lemma f_eq_edge {x : E2} (hx : x ∈ frontier K) :
    ∃ s ∈ Icc 0 c, OMA.S_mo_286244.f K x = OMA.S_mo_286244.f K (pt c s) := by
  have hxK : x ∈ K := K_isCompact.isClosed.frontier_subset hx
  have hxi : x ∉ interior K := hx.2
  have hc0 : Continuous (fun y : E2 => y 0) := by fun_prop
  have hc1 : Continuous (fun y : E2 => y 1) := by fun_prop
  have hopen : IsOpen {y : E2 | |y 0| < c ∧ |y 1| < c ∧ |y 0 - y 1| < c} := by
    refine (isOpen_lt (hc0.abs) continuous_const).inter
      ((isOpen_lt (hc1.abs) continuous_const).inter (isOpen_lt ((hc0.sub hc1).abs)
        continuous_const))
  have hsub : {y : E2 | |y 0| < c ∧ |y 1| < c ∧ |y 0 - y 1| < c} ⊆ K := fun y hy =>
    ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
  have hnot : ¬ (|x 0| < c ∧ |x 1| < c ∧ |x 0 - x 1| < c) := fun h =>
    hxi (interior_maximal hsub hopen h)
  obtain ⟨h0, h1, h2⟩ := hxK
  rw [eq_pt x] at hnot ⊢
  rw [pt_apply_zero, pt_apply_one] at hnot
  generalize x 0 = a at h0 h1 h2 hnot ⊢
  generalize x 1 = b at h0 h1 h2 hnot ⊢
  have hc := c_pos
  obtain ⟨h0l, h0u⟩ := abs_le.mp h0
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  have htight : |a| = c ∨ |b| = c ∨ |a - b| = c := by
    by_contra hh
    push Not at hh
    exact hnot ⟨lt_of_le_of_ne h0 hh.1, lt_of_le_of_ne h1 hh.2.1, lt_of_le_of_ne h2 hh.2.2⟩
  rcases htight with ha | hb | hab
  · rcases (abs_eq hc.le).1 ha with ha | ha
    · exact ⟨b, ⟨by linarith, h1u⟩, by rw [ha]⟩
    · refine ⟨-b, ⟨by linarith, by linarith⟩, ?_⟩
      have e : lin negM (pt a b) = pt c (-b) := by
        rw [lin_apply]
        congr 1
        · simp [negM]; linarith
        · simp [negM]
      rw [← f_neg (pt a b), e]
  · rcases (abs_eq hc.le).1 hb with hb | hb
    · refine ⟨c - a, ⟨by linarith, by linarith⟩, ?_⟩
      have e : lin rotInvM (pt a b) = pt c (c - a) := by
        rw [lin_apply]
        congr 1
        · simp [rotInvM]; linarith
        · simp [rotInvM]; linarith
      rw [← f_rotInv (pt a b), e]
    · refine ⟨c + a, ⟨by linarith, by linarith⟩, ?_⟩
      have e1 : lin negM (pt a b) = pt (-a) c := by
        rw [lin_apply]
        congr 1
        · simp [negM]
        · simp [negM]; linarith
      have e2 : lin rotInvM (pt (-a) c) = pt c (c + a) := by
        rw [lin_apply]
        congr 1
        · simp [rotInvM]
        · simp [rotInvM]; linarith
      rw [← f_neg (pt a b), e1, ← f_rotInv (pt (-a) c), e2]
  · rcases (abs_eq hc.le).1 hab with hab | hab
    · refine ⟨a, ⟨by linarith, by linarith⟩, ?_⟩
      have e : lin rotM (pt a b) = pt c a := by
        rw [lin_apply]
        congr 1
        · simp [rotM]; linarith
        · simp [rotM]
      rw [← f_rot (pt a b), e]
    · refine ⟨-a, ⟨by linarith, by linarith⟩, ?_⟩
      have e1 : lin negM (pt a b) = pt (-a) (-b) := by
        rw [lin_apply]
        congr 1
        · simp [negM]
        · simp [negM]
      have e2 : lin rotM (pt (-a) (-b)) = pt c (-a) := by
        rw [lin_apply]
        congr 1
        · simp [rotM]; linarith
        · simp [rotM]
      rw [← f_neg (pt a b), e1, ← f_rot (pt (-a) (-b)), e2]

/-! ### The value on that edge (worker F) -/

lemma pt_eta (x : E2) : x = pt (x 0) (x 1) := by
  ext i
  fin_cases i <;> simp [pt]

lemma shear_apply (t : ℝ) (x : E2) : lin (shearM t) x = pt (x 0) (x 1 - t * x 0) := by
  conv_lhs => rw [pt_eta x]
  rw [lin_apply]
  simp [shearM]
  ring_nf

lemma proj_shear_K {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fun x : E2 => x 1) '' (lin (shearM t) '' K) = Icc (-c) c := by
  ext y
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [shear_apply, pt_apply_one]
    obtain ⟨h0, h1, h01⟩ := hx
    rw [abs_le] at h0 h1 h01
    have ht1' : 0 ≤ 1 - t := sub_nonneg.2 ht1
    constructor
    · nlinarith [mul_nonneg ht1' (show 0 ≤ x 1 + c by linarith),
        mul_nonneg ht0 (show 0 ≤ x 1 - x 0 + c by linarith)]
    · nlinarith [mul_nonneg ht1' (show 0 ≤ c - x 1 by linarith),
        mul_nonneg ht0 (show 0 ≤ c - (x 1 - x 0) by linarith)]
  · rintro ⟨h1, h2⟩
    have hc := c_pos
    refine ⟨_, ⟨pt 0 y, ?_, rfl⟩, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [pt_apply_zero, abs_zero]
        exact hc.le
      · rw [pt_apply_one, abs_le]
        exact ⟨h1, h2⟩
      · rw [pt_apply_zero, pt_apply_one, zero_sub, abs_neg, abs_le]
        exact ⟨h1, h2⟩
    · simp only [shear_apply, pt_apply_zero, pt_apply_one]
      ring

lemma f_edge {s : ℝ} (hs : s ∈ Icc 0 c) :
    OMA.S_mo_286244.f K (pt c s) = ENNReal.ofReal (7 * c ^ 2) := by
  have hc := c_pos
  have hdet : (shearM (s / c)).det = 1 := by
    simp [shearM, Matrix.det_fin_two_of]
  have hw : lin (shearM (s / c)) ((2 : ℝ) • pt c s) = pt (2 * c) 0 := by
    rw [map_smul, shear_apply, pt_apply_zero, pt_apply_one]
    have : s - s / c * c = 0 := by field_simp; ring
    rw [this]
    ext i
    fin_cases i <;> simp [pt]
  have himg : lin (shearM (s / c)) '' (K + segment ℝ 0 ((2 : ℝ) • pt c s)) =
      lin (shearM (s / c)) '' K + segment ℝ 0 (pt (2 * c) 0) := by
    have hseg := image_segment ℝ (lin (shearM (s / c))).toAffineMap 0 ((2 : ℝ) • pt c s)
    simp only [LinearMap.coe_toAffineMap, map_zero] at hseg
    rw [Set.image_add, hseg, hw]
  have hcomp : IsCompact (lin (shearM (s / c)) '' K) :=
    K_isCompact.image (LinearMap.continuous_of_finiteDimensional _)
  have hconv : Convex ℝ (lin (shearM (s / c)) '' K) := K_convex.linear_image _
  have ht0 : 0 ≤ s / c := div_nonneg hs.1 hc.le
  have ht1 : s / c ≤ 1 := (div_le_one hc).2 hs.2
  unfold OMA.S_mo_286244.f
  rw [hull_eq, ← volume_image_lin hdet, himg, volume_add_hsegment hcomp hconv (by linarith),
    volume_image_lin hdet, K_volume, proj_shear_K ht0 ht1, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by nlinarith)]
  congr 1
  ring

/-! ### The hexagon is not an ellipse (worker G) -/

lemma norm_pt_zero (a : ℝ) : ‖pt a 0‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_one]
  simp [Real.sqrt_sq_eq_abs]

lemma K_strictConvex_of_ellipsoid (h : OMA.S_mo_286244.IsEllipsoid K) : StrictConvex ℝ K := by
  obtain ⟨A, hA⟩ := h
  have hpre : K = A.symm.toAffineMap ⁻¹' Metric.closedBall 0 1 := by
    rw [hA, ← AffineEquiv.preimage_symm]
    rfl
  rw [hpre]
  exact (strictConvex_closedBall ℝ (0 : E2) 1).affine_preimage
    A.symm.toAffineMap.continuous_of_finiteDimensional A.symm.injective

lemma not_ellipsoid : ¬ OMA.S_mo_286244.IsEllipsoid K := by
  intro h
  have hs := K_strictConvex_of_ellipsoid h
  have hc := c_pos
  have hp : pt c 0 ∈ K := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [pt_apply_zero, pt_apply_one, abs_of_pos hc, hc.le]
  have hq : pt c c ∈ K := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [pt_apply_zero, pt_apply_one, abs_of_pos hc, hc.le]
  have hpq : pt c 0 ≠ pt c c := by
    intro he
    have := congrArg (fun x : E2 => x 1) he
    simp only [pt_apply_one] at this
    exact hc.ne this
  have hm := hs hp hq hpq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hm
  obtain ⟨ε, hε, hball⟩ := hm
  set m : E2 := (1 / 2 : ℝ) • pt c 0 + (1 / 2 : ℝ) • pt c c with hm_def
  have hy : m + pt (ε / 2) 0 ∈ Metric.ball m ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pt_zero,
      abs_of_pos (by linarith)]
    linarith
  have hyK := (hball hy).1
  have h0 : (m + pt (ε / 2) 0) 0 = c + ε / 2 := by
    simp only [hm_def, PiLp.add_apply, PiLp.smul_apply, pt_apply_zero, smul_eq_mul]
    ring
  rw [h0, abs_of_pos (by linarith)] at hyK
  linarith

end

end Sol286244

open Sol286244 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286244.main) := by
  intro h
  apply not_ellipsoid
  refine h 2 (by norm_num) K K_isCompact K_convex K_interior ?_ ⟨ENNReal.ofReal (7 * c ^ 2), fun x hx => ?_⟩
  · rw [K_volume, c_sq]
    norm_num
  · obtain ⟨s, hs, hfs⟩ := f_eq_edge hx
    rw [hfs, f_edge hs]
