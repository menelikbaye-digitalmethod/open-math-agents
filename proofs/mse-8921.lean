import OMAStatements.S_mse_8921

namespace Proof_S_mse_8921

open Set MeasureTheory Filter Topology
open scoped Interval ENNReal

/-- Invert the cumulative integral on its mass interval and extend it by constants. -/
private theorem quantile {a c : ℝ} {f : ℝ → ℝ} (ha : 0 < a)
    (hf : Integrable f) (hfc : ContinuousOn f (Ioo 0 a))
    (hp : ∀ x ∈ Ioo 0 a, 0 < f x) (hc : (∫ x in (0 : ℝ)..a, f x) = c) :
    ∃ X : ℝ → ℝ, Continuous X ∧ X 0 = 0 ∧ X c = a ∧
      ∀ t ∈ Ioo 0 c, X t ∈ Ioo 0 a ∧ HasDerivAt X (f (X t))⁻¹ t := by
  let F := fun u : ℝ => ∫ x in (0 : ℝ)..u, f x
  have hF₀ : F 0 = 0 := intervalIntegral.integral_same
  have hFa : F a = c := hc
  have hFd : ∀ x ∈ Ioo 0 a, HasDerivAt F (f x) x := by
    intro x hx
    exact intervalIntegral.integral_hasDerivAt_right hf.intervalIntegrable
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter
      (hfc.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hFc : Continuous F := intervalIntegral.continuous_primitive
    (fun _ _ => hf.intervalIntegrable) _
  have hFm : StrictMonoOn F (Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hFc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hFd x hx).deriv]
    exact hp x hx
  have hcpos : 0 < c := by
    simpa only [hF₀, hFa] using hFm (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha
  have himage : F '' Icc 0 a = Icc 0 c := by
    rw [hFc.continuousOn.image_Icc_of_monotoneOn ha.le hFm.monotoneOn, hF₀, hFa]
  let F' : Icc (0 : ℝ) a → Icc (0 : ℝ) c := fun x =>
    ⟨F x, himage ▸ mem_image_of_mem F x.property⟩
  have hFm' : StrictMono F' := fun x y hxy => hFm x.property y.property hxy
  have hFs' : Function.Surjective F' := by
    intro y
    have hy : (y : ℝ) ∈ F '' Icc 0 a := by rw [himage]; exact y.property
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e : Icc (0 : ℝ) a ≃o Icc (0 : ℝ) c :=
    { toEquiv := Equiv.ofBijective F' ⟨hFm'.injective, hFs'⟩
      map_rel_iff' := hFm'.le_iff_le }
  let X := fun t : ℝ => (e.symm (projIcc 0 c hcpos.le t) : ℝ)
  have hXc : Continuous X :=
    continuous_subtype_val.comp (e.symm.continuous.comp continuous_projIcc)
  have hXmem (t : ℝ) : X t ∈ Icc 0 a := (e.symm (projIcc 0 c hcpos.le t)).property
  have hFX (t : ℝ) (ht : t ∈ Icc 0 c) : F (X t) = t := by
    have h := congrArg Subtype.val (e.apply_symm_apply (projIcc 0 c hcpos.le t))
    change F (X t) = _ at h
    simpa only [projIcc_of_mem hcpos.le ht] using h
  have hX₀ : X 0 = 0 := hFm.injOn (hXmem _) (left_mem_Icc.mpr ha.le)
    ((hFX _ (left_mem_Icc.mpr hcpos.le)).trans hF₀.symm)
  have hXa : X c = a := hFm.injOn (hXmem _) (right_mem_Icc.mpr ha.le)
    ((hFX _ (right_mem_Icc.mpr hcpos.le)).trans hFa.symm)
  refine ⟨X, hXc, hX₀, hXa, ?_⟩
  intro t ht
  have hFxt := hFX t (Ioo_subset_Icc_self ht)
  have hxi : X t ∈ Ioo 0 a := by
    refine ⟨lt_of_le_of_ne (hXmem t).1 ?_, lt_of_le_of_ne (hXmem t).2 ?_⟩
    · intro he
      rw [← he, hF₀] at hFxt
      exact ht.1.ne hFxt
    · intro he
      rw [he, hFa] at hFxt
      exact ht.2.ne hFxt.symm
  refine ⟨hxi, (hFd _ hxi).of_local_left_inverse hXc.continuousAt (hp _ hxi).ne' ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  exact hFX y (Ioo_subset_Icc_self hy)

private theorem quarter_disk_integral {D : ℝ} (hD : 0 < D) :
    (∫ x in (0 : ℝ)..Real.sqrt D, Real.sqrt (D - x ^ 2)) = Real.pi * D / 4 := by
  have hsym : (∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2)) =
      ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by
    calc
      _ = ∫ x in (-1 : ℝ)..0, Real.sqrt (1 - (-x) ^ 2) := by
        apply intervalIntegral.integral_congr
        intro x _
        change Real.sqrt (1 - x ^ 2) = Real.sqrt (1 - (-x) ^ 2)
        rw [show (-x) ^ 2 = x ^ 2 by ring]
      _ = _ := by
        simpa only [neg_zero, neg_neg] using
          (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 0)
            (fun x : ℝ => Real.sqrt (1 - x ^ 2)))
  have hcont : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) := by fun_prop
  have hu : (∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2)) = Real.pi / 4 := by
    have h := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
      (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)
    rw [hsym, integral_sqrt_one_sub_sq] at h
    linarith
  let r := Real.sqrt D
  have hr : 0 < r := Real.sqrt_pos.2 hD
  have hr2 : r ^ 2 = D := Real.sq_sqrt hD.le
  have hsub := intervalIntegral.integral_comp_mul_left
    (a := (0 : ℝ)) (b := 1) (fun x : ℝ => Real.sqrt (D - x ^ 2)) hr.ne'
  have heq (x : ℝ) : Real.sqrt (D - (r * x) ^ 2) = r * Real.sqrt (1 - x ^ 2) := by
    rw [show D - (r * x) ^ 2 = D * (1 - x ^ 2) by rw [mul_pow, hr2]; ring,
      Real.sqrt_mul hD.le]
  simp only [mul_zero, mul_one, heq, intervalIntegral.integral_const_mul, hu, smul_eq_mul] at hsub
  change (∫ x in (0 : ℝ)..r, Real.sqrt (D - x ^ 2)) = _
  calc
    _ = r * (r * (Real.pi / 4)) := by
      calc
        _ = r * (r⁻¹ * (∫ x in (0 : ℝ)..r, Real.sqrt (D - x ^ 2))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
        _ = _ := by rw [← hsub]
    _ = Real.pi * D / 4 := by rw [← hr2]; ring

/-- Pair equal cumulative masses in two slice profiles. The geometric mean of the
slice coordinates maps each interior mass into the quarter disk, whose cumulative
area along that map grows at least as fast as the original mass. -/
private theorem transport_bound {a b c D : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hc : 0 < c)
    (hfi : Integrable f) (hgi : Integrable g)
    (hfc : ContinuousOn f (Ioo 0 a)) (hgc : ContinuousOn g (Ioo 0 b))
    (hfp : ∀ x ∈ Ioo 0 a, 0 < f x) (hgp : ∀ y ∈ Ioo 0 b, 0 < g y)
    (hf : (∫ x in (0 : ℝ)..a, f x) = c) (hg : (∫ y in (0 : ℝ)..b, g y) = c)
    (hab : a * b ≤ D)
    (hfg : ∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 b, x * y + f x * g y ≤ D) :
    c ≤ Real.pi * D / 4 := by
  obtain ⟨X, hX, hX₀, hXa, hXd⟩ := quantile ha hfi hfc hfp hf
  obtain ⟨Y, hY, hY₀, hYb, hYd⟩ := quantile hb hgi hgc hgp hg
  let w := fun t => Real.sqrt (X t * Y t)
  let k := fun r : ℝ => Real.sqrt (D - r ^ 2)
  let H := fun v : ℝ => ∫ r in (0 : ℝ)..v, k r
  let L := fun t : ℝ => H (w t) - t
  have hk : Continuous k := by dsimp [k]; fun_prop
  have hH : Continuous H := intervalIntegral.continuous_primitive hk.intervalIntegrable _
  have hw : Continuous w := Real.continuous_sqrt.comp (hX.mul hY)
  have hL : Continuous L := (hH.comp hw).sub continuous_id
  have hLd (t : ℝ) (ht : t ∈ Ioo 0 c) : ∃ l ≥ 0, HasDerivAt L l t := by
    obtain ⟨hx, hdx⟩ := hXd t ht
    obtain ⟨hy, hdy⟩ := hYd t ht
    have hxy : 0 < X t * Y t := mul_pos hx.1 hy.1
    have hF := hfp _ hx
    have hG := hgp _ hy
    have hwt : 0 < w t := Real.sqrt_pos.2 hxy
    have hws : (w t) ^ 2 = X t * Y t := Real.sq_sqrt hxy.le
    have hdk : HasDerivAt H (k (w t)) (w t) :=
      intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable _ _)
        hk.stronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
    let U := (f (X t))⁻¹ * Y t
    let V := X t * (g (Y t))⁻¹
    have hU : 0 ≤ U := mul_nonneg (inv_nonneg.mpr hF.le) hy.1.le
    have hV : 0 ≤ V := mul_nonneg hx.1.le (inv_nonneg.mpr hG.le)
    have hdw : HasDerivAt w ((U + V) / (2 * w t)) t := (hdx.mul hdy).sqrt hxy.ne'
    refine ⟨k (w t) * ((U + V) / (2 * w t)) - 1, ?_, (hdk.comp t hdw).sub (hasDerivAt_id t)⟩
    have hkge : Real.sqrt (f (X t) * g (Y t)) ≤ k (w t) := by
      apply Real.sqrt_le_sqrt
      rw [hws]
      linarith [hfg _ hx _ hy]
    let s := Real.sqrt (f (X t) * g (Y t))
    have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hF hG)
    have hprod : U * V = (X t * Y t) / (f (X t) * g (Y t)) := by
      dsimp [U, V]
      rw [div_eq_mul_inv, mul_inv]
      ring
    have ham : 2 * Real.sqrt (U * V) ≤ U + V := by
      rw [Real.sqrt_mul hU]
      nlinarith [sq_nonneg (Real.sqrt U - Real.sqrt V), Real.sq_sqrt hU, Real.sq_sqrt hV]
    rw [hprod, Real.sqrt_div hxy.le] at ham
    change 2 * (w t / s) ≤ U + V at ham
    have hsum : 0 ≤ U + V := add_nonneg hU hV
    have hm := mul_le_mul_of_nonneg_right hkge hsum
    change s * (U + V) ≤ k (w t) * (U + V) at hm
    have hm' : 2 * w t ≤ (U + V) * s := (div_le_iff₀ hs).mp (by simpa [mul_div_assoc] using ham)
    have hfin : 2 * w t ≤ k (w t) * (U + V) := by linarith
    apply sub_nonneg.mpr
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using hfin)
  have hm : MonotoneOn L (Icc 0 c) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hL.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hLd t ht).choose_spec.2.differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨l, hl, hd⟩ := hLd t ht
      simpa only [hd.deriv] using hl
  have hle : L 0 ≤ L c := hm (left_mem_Icc.mpr hc.le) (right_mem_Icc.mpr hc.le) hc.le
  have hle' : c ≤ H (Real.sqrt (a * b)) := by
    simpa [L, H, w, hX₀, hY₀, hXa, hYb, sub_nonneg] using hle
  refine hle'.trans ?_
  rw [← quarter_disk_integral hD]
  exact intervalIntegral.integral_mono_interval le_rfl (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt hab) (ae_of_all _ fun x => Real.sqrt_nonneg _)
    (hk.intervalIntegrable _ _)

private abbrev Plane := ℝ × ℝ

private def det (p q : Plane) : ℝ := p.1 * q.2 - p.2 * q.1

private def slice (Q : Set Plane) (x : ℝ) : Set ℝ := Prod.mk x ⁻¹' Q

private theorem compact_slice {Q : Set Plane} (hQ : IsCompact Q) (x : ℝ) :
    IsCompact (slice Q x) := by
  have heq : slice Q x = Prod.snd '' (Q ∩ {p : Plane | p.1 = x}) := by
    ext t
    constructor
    · intro ht
      exact ⟨(x, t), ⟨ht, rfl⟩, rfl⟩
    · rintro ⟨⟨y, u⟩, ⟨hu, rfl⟩, rfl⟩
      exact hu
  rw [heq]
  exact (hQ.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd

private theorem convex_slice {Q : Set Plane} (hQ : Convex ℝ Q) (x : ℝ) :
    Convex ℝ (slice Q x) := by
  intro u hu v hv a b ha hb hab
  have h := hQ (x := (x, u)) (y := (x, v)) hu hv ha hb hab
  have heq : a • (x, u) + b • (x, v) = (x, a • u + b • v) := by
    apply Prod.ext
    · change a * x + b * x = x
      rw [← add_mul, hab, one_mul]
    · rfl
  change (x, a • u + b • v) ∈ Q
  exact heq ▸ h

private theorem compact_convex_interval {s : Set ℝ} (hc : IsCompact s) (hv : Convex ℝ s)
    (hn : s.Nonempty) : ∃ l u : ℝ, l ≤ u ∧ s = Icc l u := by
  obtain ⟨l, hl, hlmin⟩ := hc.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨u, hu, humax⟩ := hc.exists_isMaxOn hn continuous_id.continuousOn
  exact ⟨l, u, hlmin hu, subset_antisymm (fun t ht => ⟨hlmin ht, humax ht⟩)
    (hv.ordConnected.out hl hu)⟩

/-- The first-quadrant part of the body obtained by centering the vertical slices. -/
private def centeredQuadrant (Q : Set Plane) : Set Plane :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∃ u v : ℝ, (p.1, u) ∈ Q ∧ (p.1, v) ∈ Q ∧
    p.2 = (u - v) / 2}

private theorem compact_centeredQuadrant {Q : Set Plane} (hQ : IsCompact Q) :
    IsCompact (centeredQuadrant Q) := by
  let E := {p : Plane × Plane | p.1.1 = p.2.1}
  let F := fun p : Plane × Plane => (p.1.1, (p.1.2 - p.2.2) / 2)
  have hE : IsClosed E := isClosed_eq (by fun_prop) (by fun_prop)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have heq : centeredQuadrant Q = (F '' ((Q ×ˢ Q) ∩ E)) ∩ (Ici 0 ×ˢ Ici 0) := by
    ext p
    rcases p with ⟨x, y⟩
    constructor
    · rintro ⟨hx, hy, u, v, hu, hv, h⟩
      exact ⟨⟨((x,u), (x,v)), ⟨⟨hu,hv⟩, rfl⟩, Prod.ext rfl h.symm⟩, hx, hy⟩
    · rintro ⟨⟨⟨⟨x', u⟩, ⟨x'', v⟩⟩, ⟨⟨hu, hv⟩, he⟩, hF'⟩, hx, hy⟩
      change x' = x'' at he
      change (x', (u - v) / 2) = (x, y) at hF'
      have h1 := congrArg Prod.fst hF'
      have h2 := congrArg Prod.snd hF'
      dsimp at h1 h2
      subst x'
      subst x''
      exact ⟨hx, hy, u, v, hu, hv, h2.symm⟩
  rw [heq]
  exact (((hQ.prod hQ).inter_right hE).image hF).inter_right (isClosed_Ici.prod isClosed_Ici)

private theorem convex_centeredQuadrant {Q : Set Plane} (hQ : Convex ℝ Q) :
    Convex ℝ (centeredQuadrant Q) := by
  rintro ⟨x,y⟩ ⟨hx, hy, u, v, hu, hv, hy'⟩ ⟨w,z⟩ ⟨hw, hz, s, t, hs, ht, hz'⟩
    a b ha hb hab
  change 0 ≤ a*x+b*w ∧ 0 ≤ a*y+b*z ∧ ∃ U V : ℝ,
    (a*x+b*w,U) ∈ Q ∧ (a*x+b*w,V) ∈ Q ∧ a*y+b*z = (U-V)/2
  refine ⟨add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hw),
    add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz),
    a*u+b*s, a*v+b*t, hQ hu hs ha hb hab, hQ hv ht ha hb hab, ?_⟩
  change y = (u-v)/2 at hy'
  change z = (s-t)/2 at hz'
  rw [hy', hz']
  ring

private theorem centeredQuadrant_axes {Q : Set Plane} (hQ : Convex ℝ Q)
    (hn : ∀ x ∈ Q, -x ∈ Q) {p : Plane} (hp : p ∈ centeredQuadrant Q) :
    (p.1, 0) ∈ centeredQuadrant Q ∧ (0, p.2) ∈ centeredQuadrant Q := by
  rcases hp with ⟨hx, hy, u, v, hu, hv, hp⟩
  refine ⟨⟨hx, le_rfl, u, u, hu, hu, by simp⟩, ?_⟩
  have hmid (s t : ℝ) (hs : (p.1,s) ∈ Q) (ht : (p.1,t) ∈ Q) :
      (0, (s-t)/2) ∈ Q := by
    have h := hQ hs (hn _ ht) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) + 1/2 = 1)
    convert h using 1
    apply Prod.ext
    · change 0 = 1/2*p.1 + 1/2*(-p.1)
      ring
    · change (s-t)/2 = 1/2*s + 1/2*(-t)
      ring
  exact ⟨le_rfl, hy, (u-v)/2, (v-u)/2, hmid u v hu hv, hmid v u hv hu, by rw [hp]; ring⟩

/-- The determinant bound controls the cross sum of any two centered-quadrant points. -/
private theorem centeredQuadrant_det {Q : Set Plane} {D : ℝ}
    (hD : ∀ p ∈ Q, ∀ q ∈ Q, |det p q| ≤ D)
    {p q : Plane} (hp : p ∈ centeredQuadrant Q) (hq : q ∈ centeredQuadrant Q) :
    p.1 * q.2 + p.2 * q.1 ≤ D := by
  rcases hp with ⟨_, _, u, v, hu, hv, hp⟩
  rcases hq with ⟨_, _, s, t, hs, ht, hq⟩
  have h1 := (abs_le.mp (hD _ hv _ hs)).2
  have h2 := (abs_le.mp (hD _ hu _ ht)).1
  simp only [det] at h1 h2
  rw [hp, hq]
  linarith

private noncomputable def sliceLength (Q : Set Plane) (x : ℝ) : ℝ :=
  (volume (slice Q x)).toReal

private theorem area_slice {Q : Set Plane} (hQ : IsCompact Q) :
    Integrable (sliceLength Q) ∧ (∫ x, sliceLength Q x) = (volume Q).toReal := by
  let μ : Measure ℝ := volume
  have hfin : (μ.prod μ) Q ≠ ∞ := hQ.measure_ne_top (μ := volume)
  have hmeas := hQ.isClosed.measurableSet
  refine ⟨Measure.integrable_measure_prodMk_left hmeas hfin, ?_⟩
  change (∫ x, (μ (Prod.mk x ⁻¹' Q)).toReal ∂μ) = ((μ.prod μ) Q).toReal
  rw [Measure.prod_apply hmeas, integral_toReal]
  · exact (measurable_measure_prodMk_left hmeas).aemeasurable
  · exact Measure.ae_measure_lt_top hmeas hfin

private theorem slice_centeredQuadrant {Q : Set Plane} {x l u : ℝ} (hx : 0 ≤ x)
    (hs : slice Q x = Icc l u) :
    slice (centeredQuadrant Q) x = Icc 0 ((u-l)/2) := by
  ext y
  constructor
  · rintro ⟨_, hy, v, w, hv, hw, he⟩
    change v ∈ slice Q x at hv
    change w ∈ slice Q x at hw
    rw [hs] at hv hw
    exact ⟨hy, by change y = (v-w)/2 at he; rw [he]; linarith [hv.2, hw.1]⟩
  · intro hy
    have hv : l + 2*y ∈ slice Q x := by rw [hs]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hw : l ∈ slice Q x := by rw [hs]; exact ⟨le_rfl, by linarith [hy.1, hy.2]⟩
    exact ⟨hx, hy.1, l + 2*y, l, hv, hw, by change y = (l+2*y-l)/2; ring⟩

private theorem area_centeredQuadrant {Q : Set Plane} (hc : Convex ℝ Q) (hk : IsCompact Q)
    (hn : ∀ x ∈ Q, -x ∈ Q) :
    (volume Q).toReal = 4 * (volume (centeredQuadrant Q)).toReal := by
  let A := centeredQuadrant Q
  have hl (x : ℝ) (hx : 0 ≤ x) : sliceLength Q x = 2 * sliceLength A x := by
    by_cases hne : (slice Q x).Nonempty
    · obtain ⟨l,u,hlu,hs⟩ := compact_convex_interval (compact_slice hk x) (convex_slice hc x) hne
      have hA := slice_centeredQuadrant hx hs
      rw [sliceLength, sliceLength, hs, hA, Real.volume_Icc, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlu),
        ENNReal.toReal_ofReal (by linarith : 0 ≤ (u-l)/2 - 0)]
      ring
    · have he : slice Q x = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hAe : slice A x = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨y, _, _, u, _, hu, _, _⟩
        exact hne ⟨u, hu⟩
      simp [sliceLength, he, hAe]
  have hz (x : ℝ) (hx : x < 0) : sliceLength A x = 0 := by
    have he : slice A x = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨y, hy, _⟩
      exact (not_le_of_gt hx) hy
    simp [sliceLength, he]
  have hn' (x : ℝ) : sliceLength Q (-x) = sliceLength Q x := by
    have he : slice Q (-x) = (fun t : ℝ => -t) ⁻¹' slice Q x := by
      ext y
      change (-x, y) ∈ Q ↔ (x, -y) ∈ Q
      exact ⟨fun h => by simpa using hn (-x, y) h, fun h => by simpa using hn (x, -y) h⟩
    unfold sliceLength
    rw [he, (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage]
    exact (compact_slice hk x).isClosed.measurableSet.nullMeasurableSet
  have heq : sliceLength Q =ᵐ[volume] fun x => 2 * (sliceLength A x + sliceLength A (-x)) := by
    filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [hz x h, zero_add, ← hl (-x) (neg_nonneg.mpr h.le), hn']
    · rw [hz (-x) (neg_neg_of_pos h), add_zero, hl x h.le]
  obtain ⟨hia, hea⟩ := area_slice (compact_centeredQuadrant hk)
  have hin : Integrable (fun x : ℝ => sliceLength A (-x)) :=
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hia
  have hneg : (∫ x : ℝ, sliceLength A (-x)) = ∫ x : ℝ, sliceLength A x :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding _
  calc
    _ = ∫ x, sliceLength Q x := (area_slice hk).2.symm
    _ = ∫ x, 2 * (sliceLength A x + sliceLength A (-x)) := integral_congr_ae heq
    _ = _ := by rw [integral_const_mul, integral_add hia hin, hneg, hea]; ring

/-- A convex quadrant with its slice bases on the axis has a concave height profile. -/
private theorem quadrant_profile {A : Set Plane} (hk : IsCompact A) (hc : Convex ℝ A)
    (hpos : ∀ p ∈ A, 0 ≤ p.1 ∧ 0 ≤ p.2) (hbase : ∀ p ∈ A, (p.1, 0) ∈ A)
    {r : ℝ} (hr : 0 < r) (hrx : (r,0) ∈ A) (hry : (0,r) ∈ A) :
    ∃ a : ℝ, 0 < a ∧ (a,0) ∈ A ∧
      (∀ x ∈ Icc 0 a, (x, sliceLength A x) ∈ A) ∧
      ContinuousOn (sliceLength A) (Ioo 0 a) ∧
      (∀ x ∈ Ioo 0 a, 0 < sliceLength A x) ∧
      (∫ x in (0 : ℝ)..a, sliceLength A x) = (volume A).toReal := by
  obtain ⟨p, hp, hmax⟩ := hk.exists_isMaxOn ⟨_, hrx⟩ continuous_fst.continuousOn
  let a : ℝ := p.1
  have ha : 0 < a := hr.trans_le (hmax hrx)
  have habase : (a,0) ∈ A := hbase p hp
  have hcomb (x : ℝ) (hx : x ∈ Icc 0 a) : (x, (1 - x/a)*r) ∈ A := by
    let t := x / a
    have ht : 0 ≤ t := div_nonneg hx.1 ha.le
    have ht' : t ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using hx.2)
    have ht'' : t * a = x := div_mul_cancel₀ _ ha.ne'
    have h := hc hry habase (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
    have he : (1-t) • (0,r) + t • (a,0) = (x, (1-t)*r) := by
      apply Prod.ext
      · change (1-t)*0 + t*a = x
        rw [mul_zero, zero_add, ht'']
      · change (1-t)*r + t*0 = (1-t)*r
        ring
    exact he ▸ h
  have htop (x : ℝ) (hx : x ∈ Icc 0 a) :
      (x, sliceLength A x) ∈ A ∧ ∀ y, (x,y) ∈ A → y ≤ sliceLength A x := by
    have hne : (slice A x).Nonempty := ⟨_, hcomb x hx⟩
    obtain ⟨l,u,hlu,hs⟩ := compact_convex_interval (compact_slice hk x) (convex_slice hc x) hne
    have hl : (x,l) ∈ A := by
      change l ∈ slice A x
      rw [hs]
      exact ⟨le_rfl, hlu⟩
    have hz : (0 : ℝ) ∈ slice A x := hbase (x,l) hl
    have hl₀ : l = 0 := le_antisymm ((hs ▸ hz : (0 : ℝ) ∈ Icc l u).1) (hpos _ hl).2
    subst l
    have hlen : sliceLength A x = u := by
      rw [sliceLength, hs, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hlu]
    rw [hlen]
    refine ⟨?_, ?_⟩
    · change u ∈ slice A x
      rw [hs]
      exact ⟨hlu, le_rfl⟩
    · intro y hy
      change y ∈ slice A x at hy
      rw [hs] at hy
      exact hy.2
  have hconc : ConcaveOn ℝ (Icc 0 a) (sliceLength A) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy u v hu hv huv
    exact (htop _ ((convex_Icc 0 a) hx hy hu hv huv)).2 _
      (hc (htop _ hx).1 (htop _ hy).1 hu hv huv)
  refine ⟨a, ha, habase, fun x hx => (htop x hx).1, ?_, ?_, ?_⟩
  · simpa only [interior_Icc] using hconc.continuousOn_interior
  · intro x hx
    have h : 0 < 1 - x / a := sub_pos.mpr
      ((div_lt_iff₀ ha).mpr (by simpa using hx.2))
    exact (mul_pos h hr).trans_le ((htop x (Ioo_subset_Icc_self hx)).2 _ (hcomb x (Ioo_subset_Icc_self hx)))
  · have heq : (Icc 0 a).indicator (sliceLength A) = sliceLength A := by
      funext x
      by_cases hx : x ∈ Icc 0 a
      · exact indicator_of_mem hx _
      · have he : slice A x = ∅ := by
          apply Set.not_nonempty_iff_eq_empty.mp
          rintro ⟨y, hy⟩
          exact hx ⟨(hpos (x,y) hy).1, hmax hy⟩
        simp [indicator_of_notMem hx, sliceLength, he]
    rw [intervalIntegral.integral_of_le ha.le, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc, heq, (area_slice hk).2]

private theorem centeredQuadrant_positive_axes {Q : Set Plane} (hc : Convex ℝ Q)
    (hn : ∀ x ∈ Q, -x ∈ Q) (hi : (interior Q).Nonempty) :
    ∃ r : ℝ, 0 < r ∧ (r,0) ∈ centeredQuadrant Q ∧ (0,r) ∈ centeredQuadrant Q := by
  obtain ⟨z, hz⟩ := hi
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let r := e / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ (d : Plane) (hd : ‖d‖ < e) : (1/2 : ℝ) • d ∈ Q := by
    have hz' : z + d ∈ Q := hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hd)
    have h := hc hz' (hn _ (interior_subset hz)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
    simpa only [smul_add, smul_neg, add_neg_cancel_comm] using h
  have hr₁ : (r, 0) ∈ Q := by
    convert hδ (e/2, 0) (by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos he]; linarith) using 1
    apply Prod.ext
    · change e / 4 = (1 / 2 : ℝ) * (e / 2)
      ring
    · change (0 : ℝ) = (1 / 2) * 0
      ring
  have hr₂ : (0, r) ∈ Q := by
    convert hδ (0, e/2) (by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos he]; linarith) using 1
    apply Prod.ext
    · change (0 : ℝ) = (1 / 2) * 0
      ring
    · change e / 4 = (1 / 2 : ℝ) * (e / 2)
      ring
  have hr₃ : (0, -r) ∈ Q := by simpa using hn _ hr₂
  exact ⟨r, hr, ⟨hr.le, le_rfl, 0, 0, hr₁, hr₁, by simp⟩,
    ⟨le_rfl, hr.le, r, -r, hr₂, hr₃, by change r = (r - -r)/2; ring⟩⟩


private theorem area_le_pi_det {Q : Set Plane} (hc : Convex ℝ Q) (hk : IsCompact Q)
    (hi : (interior Q).Nonempty) (hn : ∀ x ∈ Q, -x ∈ Q) {D : ℝ}
    (hD : ∀ p ∈ Q, ∀ q ∈ Q, |det p q| ≤ D) :
    (volume Q).toReal ≤ Real.pi * D := by
  let A := centeredQuadrant Q
  let B : Set Plane := Prod.swap ⁻¹' A
  have hAk : IsCompact A := compact_centeredQuadrant hk
  have hAc : Convex ℝ A := convex_centeredQuadrant hc
  have hBk : IsCompact B := by
    have he : B = Prod.swap '' A := by
      ext p
      constructor
      · intro hp
        exact ⟨p.swap, hp, p.swap_swap⟩
      · rintro ⟨q, hq, rfl⟩
        change q.swap.swap ∈ A
        simpa using hq
    rw [he]
    exact hAk.image continuous_swap
  have hBc : Convex ℝ B := hAc.linear_preimage (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap
  have hApos (p) (hp : p ∈ A) : 0 ≤ p.1 ∧ 0 ≤ p.2 := ⟨hp.1, hp.2.1⟩
  have hBpos (p) (hp : p ∈ B) : 0 ≤ p.1 ∧ 0 ≤ p.2 :=
    ⟨(hApos _ hp).2, (hApos _ hp).1⟩
  have hAbase (p) (hp : p ∈ A) : (p.1,0) ∈ A := (centeredQuadrant_axes hc hn hp).1
  have hBbase (p) (hp : p ∈ B) : (p.1,0) ∈ B :=
    (centeredQuadrant_axes hc hn (p := p.swap) hp).2
  have hvol : volume B = volume A :=
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage
      hAk.isClosed.measurableSet.nullMeasurableSet
  obtain ⟨r, hr, hrx, hry⟩ := centeredQuadrant_positive_axes hc hn hi
  obtain ⟨a, ha, haA, htopA, hcontA, hposA, hintA⟩ :=
    quadrant_profile hAk hAc hApos hAbase hr hrx hry
  obtain ⟨b, hb, hbB, htopB, hcontB, hposB, hintB⟩ :=
    quadrant_profile hBk hBc hBpos hBbase hr hry hrx
  have hab : a * b ≤ D := by
    have h := centeredQuadrant_det hD (p := (a,0)) (q := (0,b)) haA hbB
    simpa using h
  have hbound (x : ℝ) (hx : x ∈ Ioo 0 a) (y : ℝ) (hy : y ∈ Ioo 0 b) :
      x * y + sliceLength A x * sliceLength B y ≤ D :=
    centeredQuadrant_det hD (p := (x, sliceLength A x)) (q := (sliceLength B y, y))
      (htopA _ (Ioo_subset_Icc_self hx)) (htopB _ (Ioo_subset_Icc_self hy))
  have hcpos : 0 < (volume A).toReal := by
    rw [← hintA]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (area_slice hAk).1.intervalIntegrable hposA ha
  rw [hvol] at hintB
  have harea := transport_bound ha hb ((mul_pos ha hb).trans_le hab) hcpos
    (area_slice hAk).1 (area_slice hBk).1 hcontA hcontB hposA hposB hintA hintB hab hbound
  rw [area_centeredQuadrant hc hk hn]
  linarith

end Proof_S_mse_8921

open Proof_S_mse_8921 in
theorem OMA.solution : type_of% @OMA.S_mse_8921.main := by
  intro Q hc hk hi hn
  obtain ⟨z, hz⟩ := hi
  have hzQ : z ∈ Q := interior_subset hz
  let F : Plane × Plane → ℝ := fun p => |det p.1 p.2|
  have hF : Continuous F := by dsimp [F, det]; fun_prop
  obtain ⟨⟨x,y⟩, hxy, hmax⟩ := (hk.prod hk).exists_isMaxOn
    ⟨(z,z), hzQ, hzQ⟩ hF.continuousOn
  have hbound : ∀ p ∈ Q, ∀ q ∈ Q, |det p q| ≤ |det x y| :=
    fun p hp q hq => hmax (show (p,q) ∈ Q ×ˢ Q from ⟨hp, hq⟩)
  have harea := area_le_pi_det hc hk ⟨z, hz⟩ hn hbound
  let p := -x
  let u := y + x
  let v := x - y
  have h₁ : p + u = y := by dsimp [p,u]; abel
  have h₂ : p + u + v = x := by rw [h₁]; dsimp [v]; abel
  have h₃ : p + v = -y := by dsimp [p,v]; abel
  refine ⟨p, u, v, hn x hxy.1, ?_, ?_, ?_, ?_⟩
  · rw [h₁]
    exact hxy.2
  · rw [h₂]
    exact hxy.1
  · rw [h₃]
    exact hn y hxy.2
  · change 2 / Real.pi * _ ≤ |det u v|
    have hd : det u v = -2 * det x y := by
      change (y.1 + x.1) * (x.2 - y.2) - (y.2 + x.2) * (x.1 - y.1) =
        -2 * (x.1 * y.2 - x.2 * y.1)
      ring
    rw [hd, abs_mul, show |(-2 : ℝ)| = 2 by norm_num, div_mul_eq_mul_div]
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith only [harea]
