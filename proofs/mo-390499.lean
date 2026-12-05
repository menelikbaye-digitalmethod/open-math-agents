import OMAStatements.S_mo_390499
import Mathlib

open MeasureTheory Set
open scoped Pointwise ENNReal NNReal

namespace ProjectionCounterexample

private abbrev P := ℝ × ℝ
private abbrev W := P × P
private abbrev S := P × ℝ

private def triangle : Set P := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

private theorem triangle_closed : IsClosed triangle :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

private theorem triangle_compact : IsCompact triangle := by
  refine (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).of_isClosed_subset triangle_closed ?_
  intro x hx
  change 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 at hx
  exact ⟨⟨hx.1, by linarith [hx.2.1, hx.2.2]⟩, ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩⟩

private theorem triangle_convex : Convex ℝ triangle := by
  intro x hx y hy u v hu hv huv
  change 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1 at hx
  change 0 ≤ y.1 ∧ 0 ≤ y.2 ∧ y.1 + y.2 ≤ 1 at hy
  change (0 ≤ u * x.1 + v * y.1) ∧ (0 ≤ u * x.2 + v * y.2) ∧
    (u * x.1 + v * y.1 + (u * x.2 + v * y.2) ≤ 1)
  exact ⟨add_nonneg (mul_nonneg hu hx.1) (mul_nonneg hv hy.1),
    add_nonneg (mul_nonneg hu hx.2.1) (mul_nonneg hv hy.2.1), by
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hx.2.2),
      mul_nonneg hv (sub_nonneg.mpr hy.2.2)]⟩

private theorem triangle_open_box : Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (0 : ℝ) (1 / 2) ⊆ triangle := by
  intro x hx
  rcases hx with ⟨⟨hx₁, hx₂⟩, ⟨hy₁, hy₂⟩⟩
  exact ⟨hx₁.le, hy₁.le, by linarith⟩

private theorem zero_triangle : (0 : P) ∈ triangle := by
  change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) + 0 ≤ 1
  norm_num

private def hexagon : Set P := triangle - triangle

private theorem mem_hexagon (x : P) :
    x ∈ hexagon ↔
      -1 ≤ x.1 ∧ x.1 ≤ 1 ∧ -1 ≤ x.2 ∧ x.2 ≤ 1 ∧ -1 ≤ x.1 + x.2 ∧ x.1 + x.2 ≤ 1 := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a.1 + a.2 ≤ 1 at ha
    change 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b.1 + b.2 ≤ 1 at hb
    change -1 ≤ a.1 - b.1 ∧ a.1 - b.1 ≤ 1 ∧ -1 ≤ a.2 - b.2 ∧ a.2 - b.2 ≤ 1 ∧
      -1 ≤ a.1 - b.1 + (a.2 - b.2) ∧ a.1 - b.1 + (a.2 - b.2) ≤ 1
    rcases ha with ⟨ha₁, ha₂, ha₃⟩
    rcases hb with ⟨hb₁, hb₂, hb₃⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hx₁, hx₂, hy₁, hy₂, hs₁, hs₂⟩
    refine ⟨(max x.1 0, max x.2 0), ?_, (max (-x.1) 0, max (-x.2) 0), ?_, ?_⟩
    · refine ⟨le_max_right _ _, le_max_right _ _, ?_⟩
      change max x.1 0 + max x.2 0 ≤ 1
      rcases le_total x.1 0 with h | h <;> rcases le_total x.2 0 with k | k
      · simpa [max_eq_right h, max_eq_right k] using (zero_le_one : (0 : ℝ) ≤ 1)
      · simpa [max_eq_right h, max_eq_left k] using hy₂
      · simpa [max_eq_left h, max_eq_right k] using hx₂
      · simpa [max_eq_left h, max_eq_left k] using hs₂
    · refine ⟨le_max_right _ _, le_max_right _ _, ?_⟩
      change max (-x.1) 0 + max (-x.2) 0 ≤ 1
      rcases le_total (-x.1) 0 with h | h <;> rcases le_total (-x.2) 0 with k | k
      · simpa [max_eq_right h, max_eq_right k] using (zero_le_one : (0 : ℝ) ≤ 1)
      · rw [max_eq_right h, max_eq_left k]
        linarith
      · rw [max_eq_left h, max_eq_right k]
        linarith
      · rw [max_eq_left h, max_eq_left k]
        linarith
    · have recover (y : ℝ) : max y 0 - max (-y) 0 = y := by
        rcases le_total y 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
          ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
          ring
      exact Prod.ext (recover x.1) (recover x.2)

private theorem hexagon_compact : IsCompact hexagon := by
  have h : (fun x : P × P => x.1 - x.2) '' (triangle ×ˢ triangle) = hexagon := by
    ext p
    constructor
    · rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
      exact ⟨x,hx,y,hy,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
  rw [← h]
  exact (triangle_compact.prod triangle_compact).image (continuous_fst.sub continuous_snd)

private theorem hexagon_convex : Convex ℝ hexagon := triangle_convex.sub triangle_convex

private def fiber (A : Set P) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' A

private theorem triangle_fiber (x : ℝ) :
    fiber triangle x = if x ∈ Icc 0 1 then Icc 0 (1 - x) else ∅ := by
  ext y
  change (0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1) ↔ y ∈ (if x ∈ Icc 0 1 then Icc 0 (1 - x) else ∅)
  split_ifs with h
  · rcases h with ⟨h₁, h₂⟩
    simp only [mem_Icc]
    constructor
    · rintro ⟨_, hy, hs⟩
      exact ⟨hy, by linarith⟩
    · rintro ⟨hy, hs⟩
      exact ⟨h₁, hy, by linarith⟩
  · simp only [mem_empty_iff_false, iff_false]
    rintro ⟨hx, hy, hs⟩
    exact h ⟨hx, by linarith⟩

private theorem hexagon_fiber (x : ℝ) :
    fiber hexagon x = if x ∈ Icc (-1) 0 then Icc (-1 - x) 1
      else if x ∈ Ioc 0 1 then Icc (-1) (1 - x) else ∅ := by
  ext y
  change (x, y) ∈ hexagon ↔ _
  rw [mem_hexagon]
  simp only [mem_Icc, mem_Ioc, Prod.fst, Prod.snd]
  split_ifs with h k
  · rcases h with ⟨h₁, h₂⟩
    simp only [mem_Icc]
    constructor
    · rintro ⟨_, _, _, hy, hs, _⟩
      exact ⟨by linarith, hy⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨h₁, by linarith, by linarith, hy', by linarith, by linarith⟩
  · rcases k with ⟨k₁, k₂⟩
    simp only [mem_Icc]
    constructor
    · rintro ⟨_, _, hy, _, _, hs⟩
      exact ⟨hy, by linarith⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨by linarith, k₂, hy, by linarith, by linarith, by linarith⟩
  · simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h₁, h₂, -, -, -, -⟩
    rcases le_or_gt x 0 with hx | hx
    · exact h ⟨h₁, hx⟩
    · exact k ⟨hx, h₂⟩

private theorem compact_convex_interval {A : Set ℝ} (hc : IsCompact A) (hv : Convex ℝ A)
    (hn : A.Nonempty) : ∃ a b, a ≤ b ∧ A = Icc a b := by
  obtain ⟨a, ha⟩ := hc.exists_isLeast hn
  obtain ⟨b, hb⟩ := hc.exists_isGreatest hn
  exact ⟨a, b, ha.2 hb.1, Subset.antisymm (fun _ hx => ⟨ha.2 hx, hb.2 hx⟩)
    (hv.ordConnected.out ha.1 hb.1)⟩

private theorem affine_lintegral (a b m c : ℝ) (hab : a ≤ b)
    (hpos : ∀ x ∈ Icc a b, 0 ≤ c + m * x) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (c + m * x) =
      ENNReal.ofReal ((b - a) * c + m * ((b ^ 2 - a ^ 2) / 2)) := by
  have hcnt : Continuous (fun x : ℝ => c + m * x) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hfi : IntegrableOn (fun x : ℝ => c + m * x) (Icc a b) :=
    hcnt.continuousOn.integrableOn_compact isCompact_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hfi
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hpos))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hf : IntervalIntegrable (fun _ : ℝ => c) volume a b :=
    continuous_const.intervalIntegrable a b
  have hg : IntervalIntegrable (fun x : ℝ => m * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hmul : (∫ x in a..b, m * x) = m * ∫ x in a..b, x :=
    intervalIntegral.integral_const_mul m (fun x : ℝ => x)
  apply congrArg ENNReal.ofReal
  calc
    (∫ x in a..b, c + m * x) = (∫ _ in a..b, c) + (∫ x in a..b, m * x) :=
      intervalIntegral.integral_add hf hg
    _ = _ := by
      rw [hmul, integral_id, intervalIntegral.integral_const] <;> rfl

private theorem volume_triangle : volume triangle = ENNReal.ofReal (1 / 2) := by
  change ((volume : Measure ℝ).prod volume) triangle = _
  rw [Measure.prod_apply triangle_closed.measurableSet]
  calc
    (∫⁻ x, volume (Prod.mk x ⁻¹' triangle)) =
        ∫⁻ x, (Icc (0 : ℝ) 1).indicator (fun y => ENNReal.ofReal (1 + (-1) * y)) x := by
      apply lintegral_congr
      intro x
      change volume (fiber triangle x) = _
      rw [triangle_fiber]
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · simp [hx, Real.volume_Icc, sub_eq_add_neg]
      · simp [hx]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Icc, affine_lintegral 0 1 (-1) 1 (by norm_num)]
      · norm_num
      · intro x hx
        have := hx.2
        linarith

private theorem volume_hexagon : volume hexagon = ENNReal.ofReal 3 := by
  change ((volume : Measure ℝ).prod volume) hexagon = _
  rw [Measure.prod_apply hexagon_compact.isClosed.measurableSet]
  let f : ℝ → ℝ≥0∞ := (Icc (-1 : ℝ) 0).indicator (fun x => ENNReal.ofReal (2 + x))
  let g : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (2 - x))
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp (measurable_const.add measurable_id)).indicator
    measurableSet_Icc
  have heq (x : ℝ) : volume (fiber hexagon x) = f x + g x := by
    rw [hexagon_fiber]
    by_cases h : x ∈ Icc (-1 : ℝ) 0
    · have hn : x ∉ Ioc (0 : ℝ) 1 := fun h' => h'.1.not_ge h.2
      simp [h, hn, f, g, Real.volume_Icc]
      congr 1
      ring
    · by_cases k : x ∈ Ioc (0 : ℝ) 1
      · simp [h, k, f, g, Real.volume_Icc]
        congr 1
        ring
      · simp [h, k, f, g]
  change (∫⁻ x, volume (fiber hexagon x)) = _
  rw [lintegral_congr heq, lintegral_add_left hf g]
  have h₁ : (∫⁻ x, f x) = ENNReal.ofReal (3 / 2) := by
    unfold f
    rw [lintegral_indicator measurableSet_Icc]
    have hh := affine_lintegral (-1) 0 1 2 (by norm_num) (by
      intro x hx
      have := hx.1
      linarith)
    norm_num at hh
    simpa using hh
  have h₂ : (∫⁻ x, g x) = ENNReal.ofReal (3 / 2) := by
    unfold g
    rw [lintegral_indicator measurableSet_Ioc]
    have hEq : (volume : Measure ℝ).restrict (Ioc 0 1) = volume.restrict (Icc 0 1) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc
    rw [hEq]
    have hh := affine_lintegral 0 1 (-1) 2 (by norm_num) (by
      intro x hx
      have := hx.2
      linarith)
    norm_num at hh
    simpa [sub_eq_add_neg] using hh
  rw [h₁, h₂, ← ENNReal.ofReal_add] <;> norm_num

private theorem volume_difference : volume hexagon = 6 * volume triangle := by
  have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
  rw [volume_hexagon, volume_triangle, h6, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (6 : ℝ))]
  norm_num

private theorem mul_interval (t a b : ℝ) (hab : a ≤ b) :
    ∃ l u : ℝ, l ≤ u ∧ (fun x => t * x) '' Icc a b = Icc l u ∧
      u - l = |t| * (b - a) := by
  let L : ℝ →ₗ[ℝ] ℝ := t • LinearMap.id
  have hv : Convex ℝ ((fun x => t * x) '' Icc a b) :=
    (convex_Icc a b).linear_image L
  rcases le_total 0 t with ht | ht
  · have hl : t * a ∈ (fun x => t * x) '' Icc a b := ⟨a, ⟨le_rfl, hab⟩, rfl⟩
    have hu : t * b ∈ (fun x => t * x) '' Icc a b := ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    refine ⟨t * a, t * b, mul_le_mul_of_nonneg_left hab ht, ?_, ?_⟩
    · exact Subset.antisymm
        (by rintro _ ⟨x, hx, rfl⟩
            exact ⟨mul_le_mul_of_nonneg_left hx.1 ht, mul_le_mul_of_nonneg_left hx.2 ht⟩)
        (hv.ordConnected.out hl hu)
    · rw [abs_of_nonneg ht]
      ring
  · have hl : t * b ∈ (fun x => t * x) '' Icc a b := ⟨b, ⟨hab, le_rfl⟩, rfl⟩
    have hu : t * a ∈ (fun x => t * x) '' Icc a b := ⟨a, ⟨le_rfl, hab⟩, rfl⟩
    refine ⟨t * b, t * a, mul_le_mul_of_nonpos_left hab ht, ?_, ?_⟩
    · exact Subset.antisymm
        (by rintro _ ⟨x, hx, rfl⟩
            exact ⟨mul_le_mul_of_nonpos_left hx.2 ht, mul_le_mul_of_nonpos_left hx.1 ht⟩)
        (hv.ordConnected.out hl hu)
    · rw [abs_of_nonpos ht]
      ring

private theorem measure_linear_sum {A B : Set ℝ} (hAc : IsCompact A) (hAv : Convex ℝ A)
    (hAn : A.Nonempty) (hBc : IsCompact B) (hBv : Convex ℝ B) (hBn : B.Nonempty) (r t : ℝ) :
    volume ((fun x => r * x) '' A + (fun x => t * x) '' B) =
      ENNReal.ofReal |r| * volume A + ENNReal.ofReal |t| * volume B := by
  obtain ⟨a, b, hab, rfl⟩ := compact_convex_interval hAc hAv hAn
  obtain ⟨c, d, hcd, rfl⟩ := compact_convex_interval hBc hBv hBn
  obtain ⟨l, u, hlu, hr, hrl⟩ := mul_interval r a b hab
  obtain ⟨v, w, hvw, ht, htl⟩ := mul_interval t c d hcd
  rw [hr, ht, Icc_add_Icc hlu hvw, Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (abs_nonneg r), ← ENNReal.ofReal_mul (abs_nonneg t),
    ← hrl, ← htl, ← ENNReal.ofReal_add (sub_nonneg.mpr hlu) (sub_nonneg.mpr hvw)]
  congr 1
  ring

private def shadow (a b : ℝ) : W →ₗ[ℝ] S where
  toFun x := ((x.1.1, x.2.1), b * x.1.2 + (-a) * x.2.2)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change b * (x.1.2 + y.1.2) + (-a) * (x.2.2 + y.2.2) =
        (b * x.1.2 + (-a) * x.2.2) + (b * y.1.2 + (-a) * y.2.2)
      ring
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · change b * (c * x.1.2) + (-a) * (c * x.2.2) = c * (b * x.1.2 + (-a) * x.2.2)
      ring

private theorem shadow_fiber (A B : Set P) (a b : ℝ) (z : P) :
    Prod.mk z ⁻¹' (shadow a b '' (A ×ˢ B)) =
      (fun x => b * x) '' fiber A z.1 + (fun x => (-a) * x) '' fiber B z.2 := by
  ext t
  constructor
  · rintro ⟨⟨⟨x, y⟩, ⟨u, v⟩⟩, hxy, he⟩
    have h₁ : x = z.1 := congrArg (fun p : S => p.1.1) he
    have h₂ : u = z.2 := congrArg (fun p : S => p.1.2) he
    have h₃ : b * y + (-a) * v = t := congrArg Prod.snd he
    subst x
    subst u
    exact ⟨_, ⟨y, hxy.1, rfl⟩, _, ⟨v, hxy.2, rfl⟩, h₃⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨((z.1,y), (z.2,v)), ⟨hy, hv⟩, rfl⟩

private theorem fiber_nonempty {A : Set P} {x : ℝ} :
    (fiber A x).Nonempty ↔ x ∈ Prod.fst '' A := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(x,y), hy, rfl⟩
  · rintro ⟨⟨_, y⟩, hy, rfl⟩
    exact ⟨y, hy⟩

private theorem fiber_compact {A : Set P} (hA : IsCompact A) (x : ℝ) :
    IsCompact (fiber A x) := by
  have hclose : IsClosed (Prod.fst ⁻¹' ({x} : Set ℝ)) :=
    isClosed_singleton.preimage (continuous_fst : Continuous (Prod.fst : P → ℝ))
  have heq : fiber A x = Prod.snd '' (A ∩ Prod.fst ⁻¹' ({x} : Set ℝ)) := by
    ext y
    constructor
    · intro hy
      exact ⟨(x,y), ⟨hy, rfl⟩, rfl⟩
    · rintro ⟨⟨w, t⟩, ⟨ht, hw⟩, rfl⟩
      change w = x at hw
      simpa [fiber, ← hw] using ht
  rw [heq]
  exact (hA.inter_right hclose).image continuous_snd

private theorem fiber_convex {A : Set P} (hA : Convex ℝ A) (x : ℝ) :
    Convex ℝ (fiber A x) := by
  intro y hy z hz s t hs ht hst
  have hxy := hA hy hz hs ht hst
  change (s * x + t * x, s * y + t * z) ∈ A at hxy
  have he : s * x + t * x = x := by rw [← add_mul, hst, one_mul]
  rw [he] at hxy
  exact hxy

private theorem integral_separable {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z : P, f z.1 * g z.2) = (∫⁻ x, f x) * (∫⁻ x, g x) := by
  change (∫⁻ z : P, f z.1 * g z.2 ∂(volume : Measure ℝ).prod volume) = _
  have h : Measurable (fun z : P => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [lintegral_prod _ h.aemeasurable]
  simp_rw [lintegral_const_mul _ hg]
  rw [lintegral_mul_const _ hf]

/-- Integrate the lengths of the projected vertical intervals over the two transverse axes. -/
private theorem volume_shadow {A B : Set P} (hA : IsCompact A) (hB : IsCompact B)
    (hvA : Convex ℝ A) (hvB : Convex ℝ B) (a b : ℝ) :
    volume (shadow a b '' (A ×ˢ B)) =
      ENNReal.ofReal |b| * volume A * volume (Prod.fst '' B) +
        ENNReal.ofReal |a| * volume B * volume (Prod.fst '' A) := by
  let f : ℝ → ℝ≥0∞ := fun x => volume (fiber A x)
  let g : ℝ → ℝ≥0∞ := fun y => volume (fiber B y)
  let f' : ℝ → ℝ≥0∞ := (Prod.fst '' A).indicator (fun _ => 1)
  let g' : ℝ → ℝ≥0∞ := (Prod.fst '' B).indicator (fun _ => 1)
  have hf : Measurable f := measurable_measure_prodMk_left hA.isClosed.measurableSet
  have hg : Measurable g := measurable_measure_prodMk_left hB.isClosed.measurableSet
  have hmf := (hA.image continuous_fst).isClosed.measurableSet
  have hmg := (hB.image continuous_fst).isClosed.measurableSet
  have hf' : Measurable f' := measurable_const.indicator hmf
  have hg' : Measurable g' := measurable_const.indicator hmg
  have hm : MeasurableSet (shadow a b '' (A ×ˢ B)) :=
    ((hA.prod hB).image (shadow a b).toContinuousLinearMap.continuous).isClosed.measurableSet
  change ((volume : Measure P).prod volume) (shadow a b '' (A ×ˢ B)) = _
  rw [Measure.prod_apply hm]
  have hslice (z : P) : volume (Prod.mk z ⁻¹' (shadow a b '' (A ×ˢ B))) =
      (ENNReal.ofReal |b| * f z.1) * g' z.2 +
        f' z.1 * (ENNReal.ofReal |a| * g z.2) := by
    rw [shadow_fiber]
    by_cases hx : z.1 ∈ Prod.fst '' A
    · by_cases hy : z.2 ∈ Prod.fst '' B
      · rw [measure_linear_sum (fiber_compact hA _) (fiber_convex hvA _)
          (fiber_nonempty.mpr hx) (fiber_compact hB _) (fiber_convex hvB _)
          (fiber_nonempty.mpr hy), abs_neg]
        simp [f, f', g, g', hx, hy]
      · have hem : fiber B z.2 = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp (fun hn => hy (fiber_nonempty.mp hn))
        simp [f, f', g, g', hx, hy, hem]
    · have hem : fiber A z.1 = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp (fun hn => hx (fiber_nonempty.mp hn))
      simp [f, f', g, g', hx, hem]
  have hmgf : Measurable (fun z : P => (ENNReal.ofReal |b| * f z.1) * g' z.2) :=
    (measurable_const.mul (hf.comp measurable_fst)).mul (hg'.comp measurable_snd)
  have hfb : Measurable (fun x => ENNReal.ofReal |b| * f x) := measurable_const.mul hf
  have hga : Measurable (fun x => ENNReal.ofReal |a| * g x) := measurable_const.mul hg
  rw [lintegral_congr hslice, lintegral_add_left hmgf,
    integral_separable hfb hg', integral_separable hf' hga,
    lintegral_const_mul _ hf, lintegral_const_mul _ hg,
    lintegral_indicator_const hmf, lintegral_indicator_const hmg, one_mul, one_mul]
  change _ * (∫⁻ x, volume (Prod.mk x ⁻¹' A)) * _ +
      _ * (_ * (∫⁻ y, volume (Prod.mk y ⁻¹' B))) = _
  rw [← Measure.prod_apply hA.isClosed.measurableSet, ← Measure.prod_apply hB.isClosed.measurableSet]
  ac_rfl

/-- A linear chart rescales Haar measure by a single positive factor. -/
private theorem haar_change_coordinates {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (e : E ≃L[ℝ] F) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ A : Set E, IsCompact A → ν (e '' A) = (c : ℝ≥0∞) * μ A := by
  let ν' := Measure.map e.symm ν
  haveI : ν'.IsAddHaarMeasure :=
    ν.isAddHaarMeasure_map e.symm.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.symm.continuous e.symm.surjective
      (isProperMap_iff_tendsto_cocompact.mp e.symm.toHomeomorph.isProperMap).2
  let c := ν'.addHaarScalarFactor μ
  have hν : ν' = c • μ := ν'.isAddLeftInvariant_eq_smul μ
  have hc : c ≠ 0 := by
    intro hc
    have hz : ν' = 0 := by simp [hν, hc]
    have hp := isOpen_univ.measure_pos ν' (univ_nonempty : (univ : Set E).Nonempty)
    rw [hz] at hp
    simpa using hp
  refine ⟨c, hc, fun A hA => ?_⟩
  have himg : e.symm ⁻¹' A = e '' A := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e.symm (e y) ∈ A
      simpa only [e.symm_apply_apply]
  have heval : ν' A = ν (e '' A) := by
    rw [Measure.map_apply e.symm.continuous.measurable hA.isClosed.measurableSet, himg]
  rw [← heval, hν, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

private theorem triangle_interior : (interior triangle).Nonempty := by
  refine ⟨(1/4,1/4), interior_maximal triangle_open_box (isOpen_Ioo.prod isOpen_Ioo) ?_⟩
  norm_num

private theorem volume_width (L : P ≃L[ℝ] P) :
    volume (Prod.fst '' (L '' hexagon)) = 2 * volume (Prod.fst '' (L '' triangle)) := by
  let C := Prod.fst '' (L '' triangle)
  have hC : IsCompact C := (triangle_compact.image L.continuous).image continuous_fst
  have hCv : Convex ℝ C := (triangle_convex.linear_image L.toLinearEquiv.toLinearMap).linear_image
    (LinearMap.fst ℝ ℝ ℝ)
  have hCn : C.Nonempty := ((triangle_interior.mono interior_subset).image _).image _
  have hD : Prod.fst '' (L '' hexagon) = C - C := by
    unfold hexagon
    rw [Set.image_sub L]
    exact Set.image_sub (LinearMap.fst ℝ ℝ ℝ)
  have he : (fun x : ℝ => (1 : ℝ) * x) '' C + (fun x : ℝ => (-1 : ℝ) * x) '' C = C - C := by
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨p, hp, q, hq, by ring⟩
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨1 * p, ⟨p,hp,rfl⟩, (-1) * q, ⟨q,hq,rfl⟩, by ring⟩
  rw [hD, ← he, measure_linear_sum hC hCv hCn hC hCv hCn]
  simp [two_mul, C]

private theorem volume_transformed_difference (L : P ≃L[ℝ] P) :
    volume (L '' hexagon) = 6 * volume (L '' triangle) := by
  obtain ⟨c, _, h⟩ := haar_change_coordinates volume volume L
  rw [h _ hexagon_compact, h _ triangle_compact, volume_difference]
  ac_rfl

private theorem volume_width_pos (L : P ≃L[ℝ] P) :
    0 < volume (Prod.fst '' (L '' triangle)) := by
  have hO : IsOpen (Prod.fst '' (L '' interior triangle)) :=
    isOpenMap_fst _ (L.isOpenMap _ isOpen_interior)
  exact (hO.measure_pos volume ((triangle_interior.image _).image _)).trans_le
    (measure_mono (image_mono (image_mono interior_subset)))

private theorem volume_area_pos (L : P ≃L[ℝ] P) : 0 < volume (L '' triangle) := by
  exact ((L.isOpenMap _ isOpen_interior).measure_pos volume (triangle_interior.image _)).trans_le
    (measure_mono (image_mono interior_subset))

private theorem shadow_ratio (L M : P ≃L[ℝ] P) (a b : ℝ) :
    volume (shadow a b '' ((L '' hexagon) ×ˢ (M '' hexagon))) =
      12 * volume (shadow a b '' ((L '' triangle) ×ˢ (M '' triangle))) := by
  rw [volume_shadow (hexagon_compact.image L.continuous) (hexagon_compact.image M.continuous)
      (hexagon_convex.linear_image L.toLinearEquiv.toLinearMap)
      (hexagon_convex.linear_image M.toLinearEquiv.toLinearMap),
    volume_shadow (triangle_compact.image L.continuous) (triangle_compact.image M.continuous)
      (triangle_convex.linear_image L.toLinearEquiv.toLinearMap)
      (triangle_convex.linear_image M.toLinearEquiv.toLinearMap),
    volume_width, volume_width, volume_transformed_difference, volume_transformed_difference,
    mul_add, show (12 : ℝ≥0∞) = 6 * 2 by norm_num]
  ac_rfl

private theorem shadow_positive (L M : P ≃L[ℝ] P) (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) :
    0 < volume (shadow a b '' ((L '' triangle) ×ˢ (M '' triangle))) := by
  rw [volume_shadow (triangle_compact.image L.continuous) (triangle_compact.image M.continuous)
    (triangle_convex.linear_image L.toLinearEquiv.toLinearMap)
    (triangle_convex.linear_image M.toLinearEquiv.toLinearMap)]
  rcases h with ha | hb
  · have hp : 0 < ENNReal.ofReal |a| := ENNReal.ofReal_pos.mpr (abs_pos.mpr ha)
    exact (ENNReal.mul_pos (ENNReal.mul_pos hp.ne' (volume_area_pos M).ne').ne'
      (volume_width_pos L).ne').trans_le le_add_self
  · have hp : 0 < ENNReal.ofReal |b| := ENNReal.ofReal_pos.mpr (abs_pos.mpr hb)
    exact (ENNReal.mul_pos (ENNReal.mul_pos hp.ne' (volume_area_pos L).ne').ne'
      (volume_width_pos M).ne').trans_le le_self_add

private def horizontalShear (t : ℝ) : P ≃ₗ[ℝ] P where
  toFun p := (p.1 - t * p.2, p.2)
  invFun p := (p.1 + t * p.2, p.2)
  left_inv p := by
    apply Prod.ext
    · change p.1 - t * p.2 + t * p.2 = p.1
      ring
    · rfl
  right_inv p := by
    apply Prod.ext
    · change p.1 + t * p.2 - t * p.2 = p.1
      ring
    · rfl
  map_add' x y := by
    apply Prod.ext
    · change (x.1 + y.1) - t * (x.2 + y.2) = (x.1 - t * x.2) + (y.1 - t * y.2)
      ring
    · rfl
  map_smul' c x := by
    apply Prod.ext
    · change c * x.1 - t * (c * x.2) = c * (x.1 - t * x.2)
      ring
    · rfl

private theorem planar_coordinates (p : P) :
    ∃ (L : P ≃L[ℝ] P) (a : ℝ), L p = (0,a) := by
  by_cases h : p.2 = 0
  · refine ⟨(LinearEquiv.prodComm ℝ ℝ ℝ).toContinuousLinearEquiv, p.1, ?_⟩
    exact Prod.ext h rfl
  · refine ⟨(horizontalShear (p.1 / p.2)).toContinuousLinearEquiv, p.2, ?_⟩
    apply Prod.ext
    · change p.1 - (p.1 / p.2) * p.2 = 0
      rw [div_mul_cancel₀ _ h, sub_self]
    · rfl

private theorem shadow_surjective {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    Function.Surjective (shadow a b) := by
  intro z
  rcases h with ha | hb
  · refine ⟨((z.1.1,0),(z.1.2,z.2 / (-a))), Prod.ext rfl ?_⟩
    change b * 0 + (-a) * (z.2 / (-a)) = z.2
    rw [mul_zero, zero_add, mul_div_cancel₀ _ (neg_ne_zero.mpr ha)]
  · refine ⟨((z.1.1,z.2 / b),(z.1.2,0)), Prod.ext rfl ?_⟩
    change b * (z.2 / b) + (-a) * 0 = z.2
    rw [mul_zero, add_zero, mul_div_cancel₀ _ hb]

private theorem shadow_zero {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (x : W)
    (hx : shadow a b x = 0) :
    ∃ t : ℝ, x = t • (((0,a),(0,b)) : W) := by
  have h₁ : x.1.1 = 0 := congrArg (fun z : S => z.1.1) hx
  have h₂ : x.2.1 = 0 := congrArg (fun z : S => z.1.2) hx
  have h₃ : b * x.1.2 + (-a) * x.2.2 = 0 := congrArg (fun z : S => z.2) hx
  rcases hab with ha | hb
  · refine ⟨x.1.2 / a, Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
    · simpa using h₁
    · exact (div_mul_cancel₀ _ ha).symm
    · simpa using h₂
    · change x.2.2 = (x.1.2 / a) * b
      rw [mul_comm (x.1.2 / a), ← mul_div_assoc, eq_div_iff ha]
      linarith only [h₃]
  · refine ⟨x.2.2 / b, Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)⟩
    · simpa using h₁
    · change x.1.2 = (x.2.2 / b) * a
      rw [mul_comm (x.2.2 / b), ← mul_div_assoc, eq_div_iff hb]
      linarith only [h₃]
    · simpa using h₂
    · exact (div_mul_cancel₀ _ hb).symm

private abbrev E := EuclideanSpace ℝ (Fin 4)

private noncomputable def coordinateEquiv : E ≃L[ℝ] W :=
  let f : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) :=
    (LinearEquiv.piCongrLeft ℝ (fun _ : Fin 4 => ℝ) finSumFinEquiv).symm
  let g := LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin 2) ℝ ℝ
  let j := LinearEquiv.piFinTwo ℝ (fun _ : Fin 2 => ℝ)
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toLinearEquiv.trans
    (f.trans (g.trans (j.prodCongr j)))).toContinuousLinearEquiv

private noncomputable def body : Set E := coordinateEquiv.symm '' (triangle ×ˢ triangle)

private theorem body_compact : IsCompact body :=
  (triangle_compact.prod triangle_compact).image coordinateEquiv.symm.continuous

private theorem body_convex : Convex ℝ body :=
  (triangle_convex.prod triangle_convex).linear_image coordinateEquiv.symm.toLinearEquiv.toLinearMap

private theorem body_interior : (interior body).Nonempty := by
  have hn : (interior (triangle ×ˢ triangle)).Nonempty := by
    rw [interior_prod_eq]
    obtain ⟨x, hx⟩ := triangle_interior
    exact ⟨(x,x), ⟨hx,hx⟩⟩
  exact (hn.image coordinateEquiv.symm).mono
    (coordinateEquiv.symm.isOpenMap.image_interior_subset _)

private theorem body_difference :
    body - body = coordinateEquiv.symm '' (hexagon ×ˢ hexagon) := by
  unfold body
  rw [← Set.image_sub coordinateEquiv.symm]
  congr 1
  ext x
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨⟨u.1, hu.1, v.1, hv.1, rfl⟩, ⟨u.2, hu.2, v.2, hv.2, rfl⟩⟩
  · rintro ⟨⟨p₁, hp₁, q₁, hq₁, hx₁⟩, ⟨p₂, hp₂, q₂, hq₂, hx₂⟩⟩
    exact ⟨(p₁,p₂), ⟨hp₁,hp₂⟩, (q₁,q₂), ⟨hq₁,hq₂⟩, Prod.ext hx₁ hx₂⟩

private theorem body_not_symmetric :
    ¬ ∃ c : E, ∀ x, x ∈ body ↔ c + (c - x) ∈ body := by
  rintro ⟨c, h⟩
  let p := coordinateEquiv c
  have hmem (w : W) (hw : w ∈ triangle ×ˢ triangle) :
      p + (p - w) ∈ triangle ×ˢ triangle := by
    obtain ⟨u, hu, he⟩ := (h (coordinateEquiv.symm w)).mp ⟨w, hw, rfl⟩
    have hf := congrArg coordinateEquiv he
    simp only [coordinateEquiv.apply_symm_apply, map_add, map_sub] at hf
    change u = p + (p - w) at hf
    rwa [← hf]
  have h0 := (hmem (0 : W) ⟨zero_triangle,zero_triangle⟩).1
  have h1 := (hmem (((1,0),0) : W) ⟨by norm_num [triangle],zero_triangle⟩).1
  have h2 := (hmem (((0,1),0) : W) ⟨by norm_num [triangle],zero_triangle⟩).1
  change 0 ≤ p.1.1 + (p.1.1 - 0) ∧ 0 ≤ p.1.2 + (p.1.2 - 0) ∧
    p.1.1 + (p.1.1 - 0) + (p.1.2 + (p.1.2 - 0)) ≤ 1 at h0
  change 0 ≤ p.1.1 + (p.1.1 - 1) ∧ 0 ≤ p.1.2 + (p.1.2 - 0) ∧ _ at h1
  change 0 ≤ p.1.1 + (p.1.1 - 0) ∧ 0 ≤ p.1.2 + (p.1.2 - 1) ∧ _ at h2
  linarith only [h0.2.2, h1.1, h2.2.1]

set_option maxHeartbeats 1000000 in
/-- The shadow map and the orthogonal projection have the same kernel. -/
private theorem measure_projection (H : Submodule ℝ E) (hH : Module.finrank ℝ H = 3) :
    let μ : Measure E := Measure.hausdorffMeasure 3
    let A := H.starProjection '' body
    μ (A - A) = 12 * μ A ∧ 0 < μ A ∧ μ A < ∞ := by
  dsimp only
  have horth := H.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin, hH] at horth
  have hdim : Module.finrank ℝ Hᗮ = 1 := by omega
  obtain ⟨B⟩ := (finrank_eq_one_iff (K := ℝ) (V := Hᗮ) Unit).mp hdim
  let v : E := B ()
  have hvne : v ≠ 0 := fun h => B.ne_zero () (Subtype.ext h)
  have hvmem : v ∈ Hᗮ := (B ()).property
  have hspan (x : E) (hx : x ∈ Hᗮ) : ∃ t : ℝ, x = t • v := by
    refine ⟨B.repr ⟨x,hx⟩ (), ?_⟩
    have hh := B.sum_repr ⟨x,hx⟩
    simpa [v, Fintype.sum_unique] using congrArg (fun y : Hᗮ => (y : E)) hh.symm
  obtain ⟨L, a, hL⟩ := planar_coordinates (coordinateEquiv v).1
  obtain ⟨M, b, hM⟩ := planar_coordinates (coordinateEquiv v).2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    have hL₀ : L (coordinateEquiv v).1 = L 0 := by
      rw [hL, h.1, map_zero] <;> rfl
    have hM₀ : M (coordinateEquiv v).2 = M 0 := by
      rw [hM, h.2, map_zero] <;> rfl
    apply hvne
    apply coordinateEquiv.injective
    rw [map_zero]
    exact Prod.ext (L.injective hL₀) (M.injective hM₀)
  let Q := coordinateEquiv.toLinearEquiv.trans (L.toLinearEquiv.prodCongr M.toLinearEquiv)
  have hQv : Q v = ((0,a),(0,b)) := Prod.ext hL hM
  let J : E →ₗ[ℝ] S := (shadow a b).comp Q.toLinearMap
  have hJv : J v = 0 := by
    change shadow a b (Q v) = 0
    rw [hQv]
    change (((0,0), b * a + (-a) * b) : S) = ((0,0),0)
    exact Prod.ext rfl (by ring)
  have hJzero (x : E) (hx : J x = 0) : ∃ t : ℝ, x = t • v := by
    obtain ⟨t, ht⟩ := shadow_zero hab (Q x) hx
    refine ⟨t, Q.injective ?_⟩
    rwa [map_smul, hQv]
  have hJorth (x : E) (hx : x ∈ Hᗮ) : J x = 0 := by
    obtain ⟨t, rfl⟩ := hspan x hx
    rw [map_smul, hJv, smul_zero]
  have hJproj (x : E) : J (H.starProjection x) = J x := by
    have hh := hJorth _ (Submodule.sub_starProjection_mem_orthogonal (K := H) x)
    exact (sub_eq_zero.mp (by simpa only [map_sub] using hh)).symm
  let JH := J.comp H.subtype
  have hInj : Function.Injective JH := by
    intro x y h
    have hz : JH (x - y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨t, ht⟩ := hJzero (↑(x-y) : E) hz
    have hxorth : (↑(x-y) : E) ∈ Hᗮ := by
      rw [ht]
      exact Hᗮ.smul_mem t hvmem
    have him := (Submodule.mem_orthogonal _ _).mp hxorth _ (x-y).property
    exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp him))
  have hSurj : Function.Surjective JH := by
    intro y
    obtain ⟨z, hz⟩ := shadow_surjective hab y
    let x := Q.symm z
    have hx : J x = y := by
      change shadow a b (Q (Q.symm z)) = y
      rwa [Q.apply_symm_apply]
    refine ⟨H.orthogonalProjectionOnto x, ?_⟩
    change J (H.starProjection x) = y
    rwa [hJproj]
  let hChart : H ≃L[ℝ] S := (LinearEquiv.ofBijective JH ⟨hInj,hSurj⟩).toContinuousLinearEquiv
  have hLift (x : E) : ((hChart.symm (J x) : H) : E) = H.starProjection x := by
    have hh : hChart (H.orthogonalProjectionOnto x) = J x := hJproj x
    rw [← hh, hChart.symm_apply_apply]
    rfl
  let μH : Measure H := Measure.hausdorffMeasure 3
  haveI : μH.IsAddHaarMeasure := by
    have hh := isAddHaarMeasure_hausdorffMeasure (E := H)
    rwa [hH, show ((3 : ℕ) : ℝ) = 3 by norm_num] at hh
  haveI : (volume : Measure S).IsAddHaarMeasure := by
    change ((volume : Measure P).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  obtain ⟨c, hc, hChange⟩ := haar_change_coordinates (volume : Measure S) μH hChart.symm
  have hμ (A : Set E) (hA : IsCompact A) :
      (Measure.hausdorffMeasure 3 : Measure E) (H.starProjection '' A) =
        (c : ℝ≥0∞) * volume (J '' A) := by
    have himg : H.starProjection '' A = Subtype.val '' (hChart.symm '' (J '' A)) := by
      rw [Set.image_image, Set.image_image]
      exact Set.image_congr (fun x _ => (hLift x).symm)
    rw [himg]
    have hi : Isometry (Subtype.val : H → E) := isometry_subtype_coe
    have hm : (Measure.hausdorffMeasure 3 : Measure E)
        (Subtype.val '' (hChart.symm '' (J '' A))) = μH (hChart.symm '' (J '' A)) :=
      hi.hausdorffMeasure_image (d := 3) (.inl (by norm_num)) (hChart.symm '' (J '' A))
    exact hm.trans (hChange _ (hA.image J.toContinuousLinearMap.continuous))
  have hShadow (U : Set P) :
      J '' (coordinateEquiv.symm '' (U ×ˢ U)) = shadow a b '' ((L '' U) ×ˢ (M '' U)) := by
    have hcomp (w : W) : J (coordinateEquiv.symm w) = shadow a b (L w.1,M w.2) := by
      have hw := coordinateEquiv.apply_symm_apply w
      change shadow a b (L (coordinateEquiv (coordinateEquiv.symm w)).1,
        M (coordinateEquiv (coordinateEquiv.symm w)).2) = shadow a b (L w.1,M w.2)
      rw [hw]
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, he⟩
      exact ⟨(L w.1,M w.2), ⟨⟨w.1,hw.1,rfl⟩, ⟨w.2,hw.2,rfl⟩⟩, (hcomp w).symm.trans he⟩
    · rintro ⟨⟨_,_⟩, ⟨⟨x,hx,rfl⟩, ⟨y,hy,rfl⟩⟩, he⟩
      exact ⟨coordinateEquiv.symm (x,y), ⟨(x,y),⟨hx,hy⟩,rfl⟩, (hcomp (x,y)).trans he⟩
  have hK : J '' body = shadow a b '' ((L '' triangle) ×ˢ (M '' triangle)) := hShadow triangle
  have hD : J '' (body - body) = shadow a b '' ((L '' hexagon) ×ˢ (M '' hexagon)) := by
    rw [body_difference, hShadow]
  have hDc : IsCompact (body - body) := by
    rw [body_difference]
    exact (hexagon_compact.prod hexagon_compact).image coordinateEquiv.symm.continuous
  have hPdiff : H.starProjection '' body - H.starProjection '' body =
      H.starProjection '' (body - body) := (Set.image_sub H.starProjection).symm
  rw [hPdiff, hμ _ hDc, hμ _ body_compact, hD, shadow_ratio, ← hK]
  have hcpos : 0 < (c : ℝ≥0∞) := by exact_mod_cast (pos_iff_ne_zero.mpr hc)
  have hVpos : 0 < volume (J '' body) := by rw [hK]; exact shadow_positive L M a b hab
  have hVfin : volume (J '' body) < ∞ :=
    (body_compact.image J.toContinuousLinearMap.continuous).measure_lt_top
  exact ⟨by ac_rfl, ENNReal.mul_pos hcpos.ne' hVpos.ne',
    ENNReal.mul_lt_top ENNReal.coe_lt_top hVfin⟩

end ProjectionCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390499.main) := by
  intro h
  let K := ProjectionCounterexample.body
  have heq (H : Submodule ℝ ProjectionCounterexample.E) (hH : Module.finrank ℝ H = 3) :
      OMA.S_mo_390499.projectionAsymmetry K H = 3 / 2 := by
    have hm := ProjectionCounterexample.measure_projection H hH
    dsimp only at hm
    rcases hm with ⟨hmul, hpos, hfin⟩
    have hne : ((Measure.hausdorffMeasure 3 : Measure ProjectionCounterexample.E)
        (H.starProjection '' K)).toReal ≠ 0 :=
      (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'
    unfold OMA.S_mo_390499.projectionAsymmetry
    dsimp only
    norm_num
    rw [hmul, ENNReal.toReal_mul]
    norm_num
    field_simp [hne] <;> ring
  apply ProjectionCounterexample.body_not_symmetric
  refine h 4 (by omega) K ProjectionCounterexample.body_compact ProjectionCounterexample.body_convex
    ProjectionCounterexample.body_interior ?_
  intro U V hU hV
  rw [heq U hU, heq V hV]
