import OMAStatements.S_mo_372403
import Mathlib

/-!
Disproof of MathOverflow 372403. In oriented coordinates adapted to the common
derivative direction, the map is affine along every vertical chord. The
positive determinants make its horizontal projection strictly increasing.
Surjectivity then determines both endpoints of every chord and forces the
map to be the identity in these coordinates.
-/

namespace OMA.P372403

open Set Filter MeasureTheory Metric Matrix WithLp
open scoped NNReal Topology Interval

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Pair := ℝ × ℝ
private abbrev Disk := closedBall (0 : Plane) 1
private def pairDisk : Set Pair := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}
private def pairInterior : Set Pair := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

private def radius (s : ℝ) := Real.sqrt (1 - s ^ 2)

private theorem axis_mem (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    (s, 0) ∈ pairDisk := by
  change s ^ 2 + 0 ^ 2 ≤ 1
  nlinarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hs.2)]

private theorem first_mem {p : Pair} (hp : p ∈ pairDisk) :
    p.1 ∈ Icc (-1 : ℝ) 1 := by
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1 at hp
  exact ⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩

private theorem radius_sq (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) :
    radius s ^ 2 = 1 - s ^ 2 := by
  have h := axis_mem s hs
  change s ^ 2 + 0 ^ 2 ≤ 1 at h
  exact Real.sq_sqrt (by linarith)

private theorem slice_mem {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (s, t) ∈ pairDisk ↔ t ∈ Icc (-radius s) (radius s) := by
  have hsq := radius_sq s hs
  have hn : 0 ≤ radius s := Real.sqrt_nonneg _
  change s ^ 2 + t ^ 2 ≤ 1 ↔ -radius s ≤ t ∧ t ≤ radius s
  rw [← abs_le]
  constructor
  · intro ht
    by_contra! h
    have hh := mul_pos (sub_pos.mpr h) (show 0 < |t| + radius s by linarith)
    nlinarith [sq_abs t]
  · intro ht
    have hh := mul_nonneg (sub_nonneg.mpr ht) (add_nonneg (abs_nonneg t) hn)
    nlinarith [sq_abs t]

-- Surjectivity identifies the two endpoints on each image chord.
private theorem disk_rigid (v : Pair → Pair) (g h : ℝ → ℝ) (l : ℝ) (hl : 0 < l)
    (hv : v '' pairDisk = pairDisk)
    (form : ∀ p ∈ pairDisk, v p = (g p.1, h p.1 + l * p.2))
    (mono : StrictMonoOn g (Icc (-1 : ℝ) 1)) :
    ∀ p ∈ pairDisk, v p = p := by
  have gmem : ∀ s ∈ Icc (-1 : ℝ) 1, g s ∈ Icc (-1 : ℝ) 1 := by
    intro s hs
    have hm : v (s, 0) ∈ pairDisk := hv ▸ mem_image_of_mem v (axis_mem s hs)
    rw [form _ (axis_mem s hs)] at hm
    exact first_mem hm
  have widths : ∀ s ∈ Icc (-1 : ℝ) 1, h s = 0 ∧ l * radius s = radius (g s) := by
    intro s hs
    have hgs := gmem s hs
    have ends : ∀ t ∈ Icc (-radius s) (radius s),
        h s + l * t ∈ Icc (-radius (g s)) (radius (g s)) := by
      intro t ht
      have hp := (slice_mem hs).mpr ht
      have hm : v (s, t) ∈ pairDisk := hv ▸ mem_image_of_mem v hp
      rw [form _ hp] at hm
      exact (slice_mem hgs).mp hm
    have onto : ∀ y ∈ Icc (-radius (g s)) (radius (g s)),
        ∃ t ∈ Icc (-radius s) (radius s), h s + l * t = y := by
      intro y hy
      have hm : (g s, y) ∈ v '' pairDisk := hv.symm ▸ (slice_mem hgs).mpr hy
      obtain ⟨⟨x, t⟩, hxt, heq⟩ := hm
      rw [form _ hxt] at heq
      have hx := first_mem hxt
      have he : x = s := mono.injOn hx hs (congrArg Prod.fst heq)
      subst x
      exact ⟨t, (slice_mem hs).mp hxt, congrArg Prod.snd heq⟩
    have rnon : 0 ≤ radius s := Real.sqrt_nonneg _
    have rgnon : 0 ≤ radius (g s) := Real.sqrt_nonneg _
    have left := ends (-radius s) ⟨le_rfl, by linarith⟩
    have right := ends (radius s) ⟨by linarith, le_rfl⟩
    obtain ⟨t, ht, he⟩ := onto (-radius (g s)) ⟨le_rfl, by linarith⟩
    obtain ⟨u, hu, he'⟩ := onto (radius (g s)) ⟨by linarith, le_rfl⟩
    have hleft := mul_le_mul_of_nonneg_left ht.1 hl.le
    have hright := mul_le_mul_of_nonneg_left hu.2 hl.le
    constructor <;> linarith [left.1, right.2]
  have zero_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have rzero : radius 0 = 1 := by simp [radius]
  have rle (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 1) : radius s ≤ 1 := by
    have hrs := radius_sq s hs
    nlinarith [sq_nonneg s]
  have l_le : l ≤ 1 := by
    have he := (widths 0 zero_mem).2
    rw [rzero, mul_one] at he
    exact he.le.trans (rle _ (gmem 0 zero_mem))
  have hzero : ((0, 0) : Pair) ∈ v '' pairDisk := hv.symm ▸ axis_mem 0 zero_mem
  obtain ⟨⟨s, t⟩, hp, hvs⟩ := hzero
  have hs := first_mem hp
  have hgs : g s = 0 := congrArg Prod.fst ((form _ hp).symm.trans hvs)
  have hr := (widths s hs).2
  rw [hgs, rzero] at hr
  have l_eq : l = 1 := by
    have hh := mul_le_mul_of_nonneg_left (rle s hs) hl.le
    linarith
  have s_eq : s = 0 := by
    simp [l_eq] at hr
    have hsq := radius_sq s hs
    rw [hr] at hsq
    nlinarith
  have gzero : g 0 = 0 := s_eq ▸ hgs
  intro p hp
  have hx := first_mem hp
  obtain ⟨hz, hw⟩ := widths p.1 hx
  simp only [l_eq, one_mul] at hw
  have hsq := radius_sq p.1 hx
  have hsq' := radius_sq (g p.1) (gmem _ hx)
  rw [hw] at hsq
  have hprod : (g p.1 - p.1) * (g p.1 + p.1) = 0 := by nlinarith
  have heq : g p.1 = p.1 := by
    rcases mul_eq_zero.mp hprod with h1 | h2
    · linarith
    · rcases lt_trichotomy p.1 0 with hneg | he | hpos
      · have := mono hx zero_mem hneg
        linarith
      · simp [he, gzero]
      · have := mono zero_mem hx hpos
        linarith
  rw [form _ hp, heq, hz, l_eq, one_mul, zero_add]

private theorem ae_interval {a b : ℝ} {P : ℝ → Prop}
    (h : ∀ᵐ x ∂volume, x ∈ Ioo a b → P x) :
    ∀ᵐ x ∂volume.restrict (Icc a b), P x := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [h, (volume : Measure ℝ).ae_ne a, (volume : Measure ℝ).ae_ne b]
    with x hx hxa hxb hmem
  exact hx ⟨lt_of_le_of_ne hmem.1 (Ne.symm hxa), lt_of_le_of_ne hmem.2 hxb⟩

private theorem increment {f : ℝ → ℝ} {a b c : ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f (uIcc a b))
    (hd : ∀ᵐ x ∂volume, x ∈ uIcc a b → HasDerivAt f c x) :
    f b = f a + c * (b - a) := by
  have he : ∫ x in a..b, deriv f x = ∫ _ in a..b, c := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with x hx hmem
    exact (hx (uIoc_subset_uIcc hmem)).deriv
  rw [hf.absolutelyContinuousOnInterval.integral_deriv_eq_sub,
      intervalIntegral.integral_const, smul_eq_mul] at he
  linarith [mul_comm c (b - a)]

private theorem strict_mono {g : ℝ → ℝ} {c : ℝ} {K : ℝ≥0}
    (hc : 0 < c) (hg : LipschitzOnWith K g (Icc (-1 : ℝ) 1))
    (hd : ∀ᵐ s ∂volume, s ∈ Ioo (-1 : ℝ) 1 → c ≤ deriv g s) :
    StrictMonoOn g (Icc (-1 : ℝ) 1) := by
  intro a ha b hb hab
  have hAC : AbsolutelyContinuousOnInterval g a b :=
    (hg.mono (uIcc_subset_Icc ha hb)).absolutelyContinuousOnInterval
  have hle : ∀ᵐ s ∂volume.restrict (Icc a b), c ≤ deriv g s := by
    apply ae_interval
    filter_upwards [hd] with s hs hsab
    exact hs ⟨ha.1.trans_lt hsab.1, hsab.2.trans_le hb.2⟩
  have hi := intervalIntegral.integral_mono_ae_restrict hab.le
    (intervalIntegrable_const (c := c) (μ := volume)) hAC.intervalIntegrable_deriv hle
  rw [hAC.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith [mul_pos (sub_pos.mpr hab) hc]

private theorem open_pairInterior : IsOpen pairInterior := by
  unfold pairInterior
  exact isOpen_lt (by fun_prop) continuous_const

private theorem interior_sub : pairInterior ⊆ pairDisk := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 ≤ 1
  exact le_of_lt (show p.1 ^ 2 + p.2 ^ 2 < 1 from hp)

private theorem horizontal_lip (t : ℝ) : LipschitzWith 1 (fun s : ℝ => (s, t)) := by
  apply Isometry.lipschitz
  apply Isometry.of_dist_eq
  intro x y
  simp [Prod.dist_eq]

private theorem vertical_lip (s : ℝ) : LipschitzWith 1 (fun t : ℝ => (s, t)) := by
  apply Isometry.lipschitz
  apply Isometry.of_dist_eq
  intro x y
  simp [Prod.dist_eq]

private theorem vertical_deriv {v : Pair → Pair} {L : Pair →L[ℝ] Pair}
    {s t l : ℝ} (hv : HasFDerivAt v L (s,t)) (hL : L (0,1) = (0,l)) :
    HasDerivAt (fun x => (v (s,x)).1) 0 t ∧
    HasDerivAt (fun x => (v (s,x)).2) l t := by
  have hd := hv.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  rw [hL] at hd
  exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd,
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hd⟩

private theorem horizontal_deriv {v : Pair → Pair} {L : Pair →L[ℝ] Pair}
    {s t : ℝ} (hv : HasFDerivAt v L (s,t)) :
    HasDerivAt (fun x => (v (x,t)).1) (L (1,0)).1 s := by
  have hd := hv.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd

-- Integrate on almost every vertical chord and extend by continuity.
private theorem vertical_form {v : Pair → Pair} {A B : Pair →L[ℝ] Pair}
    {l : ℝ} {K : ℝ≥0} (hv : LipschitzOnWith K v pairDisk)
    (hA : A (0,1) = (0,l)) (hB : B (0,1) = (0,l))
    (hclose : pairDisk ⊆ closure pairInterior)
    (h : ∀ᵐ s : ℝ ∂volume, ∀ᵐ t : ℝ ∂volume, (s,t) ∈ pairInterior →
      HasFDerivAt v A (s,t) ∨ HasFDerivAt v B (s,t)) :
    ∀ p ∈ pairDisk, v p = ((v (p.1,0)).1, (v (p.1,0)).2 + l * p.2) := by
  let F (p : Pair) : Pair := ((v (p.1,0)).1, (v (p.1,0)).2 + l * p.2)
  have haxis : MapsTo (fun p : Pair => (p.1, (0 : ℝ))) pairDisk pairDisk :=
    fun p hp => axis_mem _ (first_mem hp)
  have hvaxis : ContinuousOn (fun p : Pair => v (p.1,0)) pairDisk :=
    hv.continuousOn.comp (by fun_prop) haxis
  have hF : ContinuousOn F pairDisk :=
    hvaxis.fst.prodMk (hvaxis.snd.add (continuous_const.mul continuous_snd).continuousOn)
  have hgood : ∀ᵐ s : ℝ ∂volume, ∀ t : ℝ, (s,t) ∈ pairInterior → v (s,t) = F (s,t) := by
    filter_upwards [h] with s hs t ht
    have hseg : MapsTo (fun x : ℝ => (s,x)) (uIcc 0 t) pairInterior := by
      intro x hx
      rw [uIcc] at hx
      change s ^ 2 + t ^ 2 < 1 at ht
      change s ^ 2 + x ^ 2 < 1
      rcases le_total 0 t with ht0 | ht0
      · rw [min_eq_left ht0, max_eq_right ht0] at hx
        have hm := mul_nonneg (sub_nonneg.mpr hx.2) (add_nonneg hx.1 ht0)
        nlinarith
      · rw [min_eq_right ht0, max_eq_left ht0] at hx
        have hm := mul_nonneg (sub_nonneg.mpr hx.1) (neg_nonneg.mpr (add_nonpos ht0 hx.2))
        nlinarith
    have hv' := hv.comp (vertical_lip s).lipschitzOnWith
      (fun x hx => interior_sub (hseg hx))
    have hfirst := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp_lipschitzOnWith hv'
    have hsecond := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp_lipschitzOnWith hv'
    have hder : ∀ᵐ x : ℝ ∂volume, x ∈ uIcc 0 t →
        HasDerivAt (fun z => (v (s,z)).1) 0 x ∧
        HasDerivAt (fun z => (v (s,z)).2) l x := by
      filter_upwards [hs] with x hx hxt
      rcases hx (hseg hxt) with ha | hb
      · exact vertical_deriv ha hA
      · exact vertical_deriv hb hB
    have hh₁ := increment hfirst (hder.mono fun _ hh hx => (hh hx).1)
    have hh₂ := increment hsecond (hder.mono fun _ hh hx => (hh hx).2)
    exact Prod.ext (by simpa using hh₁) (by simpa using hh₂)
  have heq : EqOn v F pairInterior := by
    intro ⟨s,t⟩ hp
    let U : Set ℝ := (fun x : ℝ => (x,t)) ⁻¹' pairInterior
    have ho : IsOpen U := open_pairInterior.preimage (horizontal_lip t).continuous
    have hmap : MapsTo (fun x : ℝ => (x,t)) U pairDisk := fun _ hx => interior_sub hx
    have ha : (fun x => v (x,t)) =ᵐ[volume.restrict U] (fun x => F (x,t)) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' ho.measurableSet]
      exact hgood.mono (fun x hx hmem => hx t hmem)
    exact Measure.eqOn_open_of_ae_eq ha ho
      (hv.continuousOn.comp (horizontal_lip t).continuous.continuousOn hmap)
      (hF.comp (horizontal_lip t).continuous.continuousOn hmap) hp
  exact heq.of_subset_closure hv.continuousOn hF interior_sub hclose

private theorem monotone_projection {v : Pair → Pair} {A B : Pair →L[ℝ] Pair}
    {l : ℝ} {K : ℝ≥0} (hv : LipschitzOnWith K v pairDisk)
    (hA : 0 < (A (1,0)).1) (hB : 0 < (B (1,0)).1)
    (form : ∀ p ∈ pairDisk, v p = ((v (p.1,0)).1, (v (p.1,0)).2 + l * p.2))
    (h : ∀ᵐ s : ℝ ∂volume, ∀ᵐ t : ℝ ∂volume, (s,t) ∈ pairInterior →
      HasFDerivAt v A (s,t) ∨ HasFDerivAt v B (s,t)) :
    StrictMonoOn (fun s => (v (s,0)).1) (Icc (-1 : ℝ) 1) := by
  let g (s : ℝ) : ℝ := (v (s,0)).1
  let c := min (A (1,0)).1 (B (1,0)).1
  have haxis := hv.comp (horizontal_lip 0).lipschitzOnWith (fun s hs => axis_mem s hs)
  have hg := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp_lipschitzOnWith haxis
  refine strict_mono (lt_min hA hB : 0 < c) hg ?_
  filter_upwards [h] with s hs hm
  let U : Set ℝ := (fun t : ℝ => (s,t)) ⁻¹' pairInterior
  have ho : IsOpen U := open_pairInterior.preimage (vertical_lip s).continuous
  have hU : (0 : ℝ) ∈ U := by
    have hh := mul_pos (sub_pos.mpr hm.1) (sub_pos.mpr hm.2)
    change s ^ 2 + 0 ^ 2 < 1
    nlinarith
  obtain ⟨t, ht, htd⟩ := (Measure.dense_of_ae hs).inter_open_nonempty U ho ⟨0,hU⟩
  have hloc : g =ᶠ[𝓝 s] fun x => (v (x,t)).1 := by
    have ho' := open_pairInterior.preimage (horizontal_lip t).continuous
    filter_upwards [ho'.mem_nhds ht] with x hx
    exact (congrArg Prod.fst (form (x,t) (interior_sub hx))).symm
  rcases htd ht with ha | hb
  · rw [((horizontal_deriv ha).congr_of_eventuallyEq hloc).deriv]
    exact min_le_left _ _
  · rw [((horizontal_deriv hb).congr_of_eventuallyEq hloc).deriv]
    exact min_le_right _ _


private abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
private abbrev lin (M : Mat) : Plane →L[ℝ] Plane :=
  M.toEuclideanLin.toContinuousLinearMap

private theorem plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem lin_det (M : Mat) : (lin M).toLinearMap.det = M.det := by
  change (M.toEuclideanLin).det = M.det
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

private def rotMatrix (e : Plane) : Mat := !![e 1, e 0; -(e 0), e 1]

private theorem rot_norm (e : Plane) (he : ‖e‖ = 1) (x : Plane) :
    ‖lin (rotMatrix e) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hu := plane_norm_sq e
  rw [he, one_pow] at hu
  rw [plane_norm_sq, plane_norm_sq]
  change ((rotMatrix e *ᵥ ofLp x) 0) ^ 2 + ((rotMatrix e *ᵥ ofLp x) 1) ^ 2 = _
  simp [rotMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination -(x 0 ^ 2 + x 1 ^ 2) * hu

private def rotate (e : Plane) (he : ‖e‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane := by
  let r : Plane →ₗᵢ[ℝ] Plane := ⟨(lin (rotMatrix e)).toLinearMap, rot_norm e he⟩
  exact LinearIsometryEquiv.ofSurjective r (LinearMap.injective_iff_surjective.mp r.injective)

private theorem rotate_apply (e : Plane) (he : ‖e‖ = 1) (x : Plane) :
    rotate e he x = lin (rotMatrix e) x := by
  unfold rotate
  rw [LinearIsometryEquiv.coe_ofSurjective]
  rfl

private theorem rotate_det (e : Plane) (he : ‖e‖ = 1) :
    (rotate e he).toLinearEquiv.toLinearMap.det = 1 := by
  have h : (rotate e he).toLinearEquiv.toLinearMap = (lin (rotMatrix e)).toLinearMap :=
    LinearMap.ext (rotate_apply e he)
  rw [h, lin_det, rotMatrix, Matrix.det_fin_two_of]
  have hn := plane_norm_sq e
  rw [he] at hn
  nlinarith

private theorem rotate_inv_det (e : Plane) (he : ‖e‖ = 1) :
    (rotate e he).symm.toLinearEquiv.toLinearMap.det = 1 := by
  have h : (rotate e he).symm.toLinearEquiv.toLinearMap.comp
      (rotate e he).toLinearEquiv.toLinearMap = LinearMap.id := by
    ext x
    exact congrArg (fun p : Plane => p _) ((rotate e he).symm_apply_apply x)
  have hd := congrArg LinearMap.det h
  rw [LinearMap.det_comp, rotate_det, mul_one, LinearMap.det_id] at hd
  exact hd

private def base : Pair ≃L[ℝ] Plane :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

private theorem base_apply (p : Pair) : base p = toLp 2 ![p.1, p.2] := rfl

private theorem base_volume : MeasurePreserving base := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

private theorem frame_vertical (e : Plane) (he : ‖e‖ = 1) :
    rotate e he (base (0,1)) = e := by
  rw [rotate_apply, base_apply]
  ext i
  fin_cases i <;> simp [lin, Matrix.toLpLin_toLp, rotMatrix]

private theorem frame_mem (p : Pair) (e : Plane) (he : ‖e‖ = 1) :
    rotate e he (base p) ∈ Disk ↔ p ∈ pairDisk := by
  rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
  have h := plane_norm_sq (base p)
  rw [base_apply] at h
  change ‖toLp 2 ![p.1, p.2]‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 at h
  change ‖base p‖ ≤ 1 ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1
  rw [base_apply]
  constructor
  · intro hp
    nlinarith [norm_nonneg (toLp 2 ![p.1, p.2])]
  · intro hp
    nlinarith [norm_nonneg (toLp 2 ![p.1, p.2])]

private theorem frame_mem_open (p : Pair) (e : Plane) (he : ‖e‖ = 1) :
    rotate e he (base p) ∈ ball (0 : Plane) 1 ↔ p ∈ pairInterior := by
  rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
  have h := plane_norm_sq (base p)
  rw [base_apply] at h
  change ‖toLp 2 ![p.1, p.2]‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 at h
  change ‖base p‖ < 1 ↔ p.1 ^ 2 + p.2 ^ 2 < 1
  rw [base_apply]
  constructor
  · intro hp
    nlinarith [norm_nonneg (toLp 2 ![p.1, p.2])]
  · intro hp
    nlinarith [norm_nonneg (toLp 2 ![p.1, p.2])]

private def frame (e : Plane) (he : ‖e‖ = 1) : Pair ≃L[ℝ] Plane :=
  base.trans (rotate e he).toContinuousLinearEquiv

private theorem frame_close (e : Plane) (he : ‖e‖ = 1) :
    pairDisk ⊆ closure pairInterior := by
  have hclosed : (frame e he) ⁻¹' Disk = pairDisk :=
    Set.ext fun p => frame_mem p e he
  have hopen : (frame e he) ⁻¹' ball (0 : Plane) 1 = pairInterior :=
    Set.ext fun p => frame_mem_open p e he
  rw [← hclosed, ← hopen]
  change (frame e he).toHomeomorph ⁻¹' Disk ⊆
    closure ((frame e he).toHomeomorph ⁻¹' ball (0 : Plane) 1)
  rw [← (frame e he).toHomeomorph.preimage_closure,
    closure_ball _ (one_ne_zero : (1 : ℝ) ≠ 0)]

private def phase (e f : Plane) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (M : Mat) :
    Pair →L[ℝ] Pair :=
  (frame f hf).symm.toContinuousLinearMap.comp
    ((lin M).comp (frame e he).toContinuousLinearMap)

-- Both frame rotations have determinant one.
private theorem phase_det (e f : Plane) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (M : Mat) :
    (phase e f he hf M).toLinearMap.det = M.det := by
  let L := (rotate f hf).symm.toLinearEquiv.toLinearMap.comp
    ((lin M).toLinearMap.comp (rotate e he).toLinearEquiv.toLinearMap)
  have h : (phase e f he hf M).toLinearMap =
      base.symm.toLinearEquiv.toLinearMap.comp (L.comp base.toLinearEquiv.toLinearMap) := by
    rfl
  rw [h]
  calc
    _ = L.det := LinearMap.det_conj L base.toLinearEquiv.symm
    _ = M.det := by
      dsimp only [L]
      rw [LinearMap.det_comp, LinearMap.det_comp, rotate_inv_det, rotate_det, lin_det,
        one_mul, mul_one]

private theorem phase_positive {L : Pair →L[ℝ] Pair} {l : ℝ}
    (hl : 0 < l) (hv : L (0,1) = (0,l)) (hd : 0 < L.toLinearMap.det) :
    0 < (L (1,0)).1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at hd
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, hv] at hd
  exact pos_of_mul_pos_left hd hl.le

private theorem normalized (v : Plane) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hn := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']

private theorem common_direction (A B : Mat) (hr : (A - B).rank = 1) :
    ∃ e : Plane, ‖e‖ = 1 ∧ lin A e = lin B e := by
  have hd : (A - B).det = 0 := by
    by_contra h
    have h' := Matrix.rank_of_det_ne_zero h
    rw [hr] at h'
    norm_num at h'
  obtain ⟨z, hz, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let v : Plane := toLp 2 z
  have hv : v ≠ 0 := fun he => hz (congrArg ofLp he)
  have hl : lin (A - B) v = 0 := by
    change toLp 2 ((A - B) *ᵥ z) = 0
    simp [hker]
  have heq : lin A v = lin B v := by
    apply sub_eq_zero.mp
    simpa only [lin, map_sub, LinearMap.coe_toContinuousLinearMap, _root_.sub_apply] using hl
  refine ⟨‖v‖⁻¹ • v, normalized v hv, ?_⟩
  simp only [map_smul, heq]

private theorem phase_vertical (e f : Plane) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (M : Mat)
    (l : ℝ) (hM : lin M e = l • f) :
    phase e f he hf M (0,1) = (0,l) := by
  have h₁ : frame e he (0,1) = e := frame_vertical e he
  have h₂ : frame f hf (0,1) = f := frame_vertical f hf
  change (frame f hf).symm (lin M (frame e he (0,1))) = _
  have hm : (frame f hf).symm f = (0,1) :=
    (congrArg (frame f hf).symm h₂.symm).trans ((frame f hf).symm_apply_apply (0,1))
  rw [h₁, hM, map_smul, hm]
  simp

open OMA.S_mo_372403

private theorem rigidity (A B : Mat) (hA : 0 < A.det) (hB : 0 < B.det)
    (hr : (A - B).rank = 1) (u : Plane → Plane) (hu : IsValidDiskMap A B u) :
    ∃ L : Plane →L[ℝ] Plane, EqOn u L Disk := by
  obtain ⟨⟨K, hK⟩, honto, hdiff, _⟩ := hu
  obtain ⟨e, he, heq⟩ := common_direction A B hr
  let w := lin A e
  have he0 : e ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at he
    norm_num at he
  have hw : w ≠ 0 := by
    intro hz
    have hk : LinearMap.ker (lin A).toLinearMap ≠ ⊥ :=
      (LinearMap.ker (lin A).toLinearMap).ne_bot_iff.mpr ⟨e, hz, he0⟩
    exact hA.ne' ((lin_det A).symm.trans (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk))
  let l := ‖w‖
  have hl : 0 < l := norm_pos_iff.mpr hw
  let f := l⁻¹ • w
  have hf : ‖f‖ = 1 := normalized w hw
  have hwl : w = l • f := by
    change w = l • (l⁻¹ • w)
    rw [smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  let S := frame e he
  let T := frame f hf
  let v (p : Pair) := T.symm (u (S p))
  let C := phase e f he hf A
  let D := phase e f he hf B
  have hC : C (0,1) = (0,l) := phase_vertical e f he hf A l hwl
  have hD : D (0,1) = (0,l) := phase_vertical e f he hf B l (heq.symm.trans hwl)
  have hCl : 0 < (C (1,0)).1 :=
    phase_positive hl hC ((phase_det e f he hf A).symm ▸ hA)
  have hDl : 0 < (D (1,0)).1 :=
    phase_positive hl hD ((phase_det e f he hf B).symm ▸ hB)
  have hS : MapsTo S pairDisk Disk := fun p hp => (frame_mem p e he).2 hp
  have hvL := T.symm.toContinuousLinearMap.lipschitz.comp_lipschitzOnWith
    (hK.comp S.toContinuousLinearMap.lipschitz.lipschitzOnWith hS)
  have hvO : v '' pairDisk = pairDisk := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      apply (frame_mem (v q) f hf).1
      change T (T.symm (u (S q))) ∈ Disk
      rw [T.apply_symm_apply]
      change u (S q) ∈ closedBall (0 : Plane) 1
      rw [← honto]
      exact mem_image_of_mem u (hS hq)
    · intro hp
      have htp : T p ∈ u '' Disk := honto.symm ▸ (frame_mem p f hf).2 hp
      obtain ⟨x, hx, hxp⟩ := htp
      refine ⟨S.symm x, (frame_mem (S.symm x) e he).1 ?_, ?_⟩
      · change S (S.symm x) ∈ Disk
        simpa only [S.apply_symm_apply] using hx
      · change T.symm (u (S (S.symm x))) = p
        rw [S.apply_symm_apply, hxp, T.symm_apply_apply]
  have ha := ae_imp_of_ae_restrict hdiff
  have hmp : MeasurePreserving S := (rotate e he).measurePreserving.comp base_volume
  have hp : ∀ᵐ p : Pair ∂(volume.prod volume), p ∈ pairInterior →
      HasFDerivAt v C p ∨ HasFDerivAt v D p := by
    have hh := hmp.quasiMeasurePreserving.ae ha
    filter_upwards [hh] with p hd hp
    have hball : S p ∈ ball (0 : Plane) 1 := (frame_mem_open p e he).2 hp
    have hn : Disk ∈ 𝓝 (S p) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall
    rcases hd (ball_subset_closedBall hball) with hA' | hB'
    · left
      exact T.symm.toContinuousLinearMap.hasFDerivAt.comp p
        ((hA'.hasFDerivAt hn).comp p S.toContinuousLinearMap.hasFDerivAt)
    · right
      exact T.symm.toContinuousLinearMap.hasFDerivAt.comp p
        ((hB'.hasFDerivAt hn).comp p S.toContinuousLinearMap.hasFDerivAt)
  have hslices := Measure.ae_ae_of_ae_prod hp
  have hform := vertical_form (v := v) hvL hC hD (frame_close e he) hslices
  have hmono := monotone_projection (v := v) hvL hCl hDl hform hslices
  have hId := disk_rigid v (fun s => (v (s,0)).1) (fun s => (v (s,0)).2) l hl hvO hform hmono
  refine ⟨T.toContinuousLinearMap.comp S.symm.toContinuousLinearMap, ?_⟩
  intro x hx
  have hpx : S.symm x ∈ pairDisk := (frame_mem (S.symm x) e he).1
    (show S (S.symm x) ∈ Disk by simpa only [S.apply_symm_apply] using hx)
  have hfin := congrArg T (hId (S.symm x) hpx)
  change T (T.symm (u (S (S.symm x)))) = T (S.symm x) at hfin
  change u x = T (S.symm x)
  simpa only [T.apply_symm_apply, S.apply_symm_apply] using hfin

private theorem derivative_eq (M : Mat) {u : Plane → Plane} {L : Plane →L[ℝ] Plane}
    (hu : EqOn u L Disk)
    (hm : volume {x ∈ Disk | HasFDerivWithinAt u (lin M) Disk x} ≠ 0) :
    lin M = L := by
  have hnon : {x ∈ Disk | HasFDerivWithinAt u (lin M) Disk x}.Nonempty :=
    Set.nonempty_iff_ne_empty.mpr (fun h => hm (h.symm ▸ measure_empty))
  obtain ⟨x, hx, hd⟩ := hnon
  have huniq : UniqueDiffOn ℝ Disk := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    rw [interior_closedBall _ (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact ⟨0, by simp⟩
  exact huniq.eq hx hd (L.hasFDerivAt.hasFDerivWithinAt.congr' hu hx)

end

end OMA.P372403

open OMA.P372403 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372403.main) := by
  rintro ⟨A, B, hA, hB, hr, u, hu, ha, hb⟩
  obtain ⟨L, hL⟩ := rigidity A B hA hB hr u hu
  have hAB := (derivative_eq A hL ha).trans (derivative_eq B hL hb).symm
  have heq : A = B := Matrix.toEuclideanLin.injective
    (congrArg ContinuousLinearMap.toLinearMap hAB)
  subst B
  simp at hr
