import OMAStatements.S_mo_65279
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Perfect
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Module

/-!
The punctured plane has the Euclidean length metric. Deleting the origin preserves the
volume of each distance sphere's tube, and completeness distinguishes the two spaces.
-/

open Set Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace OMA.S_mo_65279

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Punctured := ({0}ᶜ : Set Plane)

private theorem punctured_open : IsOpen ({0}ᶜ : Set Plane) :=
  isClosed_singleton.isOpen_compl

private theorem punctured_dense : Dense ({0}ᶜ : Set Plane) :=
  (countable_singleton (0 : Plane)).dense_compl ℝ

private theorem punctured_isometry : Isometry (Subtype.val : Punctured → Plane) :=
  isometry_subtype_coe

private theorem line_map_variation (x y : Plane) (a b : ℝ) (hab : a ≤ b) :
    eVariationOn (AffineMap.lineMap x y : ℝ → Plane) (Icc a b) ≤
      ENNReal.ofReal ((b - a) * dist x y) := by
  calc
    _ ≤ (nndist x y : ℝ≥0∞) * eVariationOn (id : ℝ → ℝ) (Icc a b) :=
      (lipschitzWith_lineMap x y).lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
    _ = _ := by
      rw [eVariationOn_id_Icc, mul_comm, ← edist_nndist, edist_dist,
        ENNReal.ofReal_mul (sub_nonneg.mpr hab)]

private theorem plane_intrinsic : IsIntrinsic Plane := by
  intro x y ε hε
  refine ⟨1, AffineMap.lineMap x y, zero_lt_one, ?_, by simp, by simp, ?_⟩
  · exact (lipschitzWith_lineMap x y).continuous.continuousOn
  · exact (line_map_variation x y 0 1 zero_le_one).trans_lt (by simpa [edist_dist] using hε)

private theorem dense_outside_line (x : Plane) (hx : x ≠ 0) :
    Dense ((Submodule.span ℝ {x} : Set Plane)ᶜ) := by
  suffices he : interior (Submodule.span ℝ {x} : Set Plane) = ∅ by
    simp [dense_iff_closure_eq, closure_compl, he]
  rw [← not_nonempty_iff_eq_empty]
  intro h
  have : NeBot (𝓝[{t : ℝ | IsUnit t}] 0) := by
    have he : {t : ℝ | IsUnit t} = {0}ᶜ := by ext t; simp [isUnit_iff_ne_zero]
    rw [he]
    infer_instance
  have htop := (Submodule.span ℝ {x}).eq_top_of_nonempty_interior' h
  have hdim := finrank_span_singleton hx (K := ℝ)
  rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hdim
  omega

private theorem line_avoids_zero {x z : Plane} (hx : x ≠ 0)
    (hz : z ∉ Submodule.span ℝ {x}) (t : ℝ) :
    AffineMap.lineMap x z t ≠ 0 := by
  intro h
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  apply hz
  have he : t • z = (t - 1) • x := by
    rw [AffineMap.lineMap_apply_module] at h
    calc
      t • z = -((1 - t) • x) := by
        simpa using congrArg (fun v : Plane => v - (1 - t) • x) h
      _ = (t - 1) • x := by rw [← neg_smul, neg_sub]
  rw [← inv_smul_smul₀ ht0 z, he]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private theorem punctured_intrinsic : IsIntrinsic Punctured := by
  intro x y ε hε
  have hx : (x : Plane) ≠ 0 := mem_compl_singleton_iff.mp x.property
  have hy : (y : Plane) ≠ 0 := mem_compl_singleton_iff.mp y.property
  have hxy : edist (x : Plane) (y : Plane) < ε := hε
  obtain ⟨R, hR, hRε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hxy
  have hdist : dist (x : Plane) (y : Plane) < (R : ℝ) := by
    rw [edist_nndist] at hR
    exact ENNReal.coe_lt_coe.mp hR
  -- A detour through a point near the endpoint adds arbitrarily little length.
  let δ := ((R : ℝ) - dist (x : Plane) (y : Plane)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hOpen (u : Plane) : IsOpen ((Submodule.span ℝ {u} : Set Plane)ᶜ) :=
    (Submodule.span ℝ {u}).closed_of_finiteDimensional.isOpen_compl
  have hdense := (dense_outside_line (x : Plane) hx).inter_of_isOpen_right
    (dense_outside_line (y : Plane) hy) (hOpen (y : Plane))
  obtain ⟨z, hzball, hz⟩ := (dense_iff_inter_open.mp hdense)
    (ball (y : Plane) δ) isOpen_ball (nonempty_ball.mpr hδ)
  have hzdist : dist z (y : Plane) < δ := mem_ball.mp hzball
  let f : ℝ → Plane := AffineMap.lineMap (x : Plane) z
  let g : ℝ → Plane := fun t => AffineMap.lineMap (y : Plane) z (2 - t)
  let γ : ℝ → Plane := (Iic (1 : ℝ)).piecewise f g
  have hf : Continuous f := (lipschitzWith_lineMap (x : Plane) z).continuous
  have hg : Continuous g :=
    (lipschitzWith_lineMap (y : Plane) z).continuous.comp (continuous_const.sub continuous_id)
  have hγ : Continuous γ := by
    refine Continuous.piecewise ?_ hf hg
    intro t ht
    have he : t = 1 := by simpa using ht
    subst t
    norm_num [f, g]
  have hγ0 : γ 0 = (x : Plane) := by simp [γ, f]
  have hγ2 : γ 2 = (y : Plane) := by norm_num [γ, g, Set.piecewise]
  have hnonzero (t : ℝ) : γ t ≠ 0 := by
    by_cases h : t ≤ 1
    · simpa [γ, f, h] using line_avoids_zero hx hz.1 t
    · simpa [γ, g, h] using line_avoids_zero hy hz.2 (2 - t)
  let η (t : ℝ) : Punctured := ⟨γ t, mem_compl_singleton_iff.mpr (hnonzero t)⟩
  refine ⟨2, η, by norm_num, (hγ.subtype_mk (fun t => mem_compl_singleton_iff.mpr (hnonzero t))).continuousOn,
    Subtype.ext hγ0, Subtype.ext hγ2, ?_⟩
  change eVariationOn γ (Icc 0 2) < ε
  have hfirst : eVariationOn γ (Icc 0 1) ≤ edist (x : Plane) z := by
    rw [eVariationOn.congr (show EqOn γ f (Icc 0 1) from fun t ht => by simp [γ, ht.2])]
    simpa [edist_dist, f] using line_map_variation (x : Plane) z 0 1 zero_le_one
  have hsecond : eVariationOn γ (Icc 1 2) ≤ edist (y : Plane) z := by
    rw [eVariationOn.congr (show EqOn γ g (Icc 1 2) from ?_)]
    · refine (eVariationOn.comp_le_of_antitoneOn (AffineMap.lineMap (y : Plane) z)
        (s := Icc 0 1) (t := Icc 1 2) (fun t => 2 - t) (fun t _ u _ h => sub_le_sub_left h 2) ?_).trans ?_
      · intro t ht
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · simpa [edist_dist] using line_map_variation (y : Plane) z 0 1 zero_le_one
    · intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | h
      · norm_num [γ, f, g, Set.piecewise]
      · simp [γ, not_le.mpr h]
  have hadd : eVariationOn γ (Icc 0 1) + eVariationOn γ (Icc 1 2) =
      eVariationOn γ (Icc 0 2) := by
    simpa using eVariationOn.Icc_add_Icc γ (s := univ) zero_le_one one_le_two (mem_univ 1)
  rw [← hadd]
  apply (add_le_add hfirst hsecond).trans_lt
  apply lt_trans _ hRε
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_coe_nnreal]
  have hRpos : (0 : ℝ) < R := dist_nonneg.trans_lt hdist
  refine (ENNReal.ofReal_lt_ofReal_iff hRpos).2 ?_
  have htriangle := dist_triangle (x : Plane) (y : Plane) z
  rw [dist_comm (y : Plane) z] at htriangle ⊢
  dsimp [δ] at hzdist
  linarith

private theorem plane_sphere_nontrivial (x : Plane) {r : ℝ} (hr : 0 < r) :
    (sphere x r).Nontrivial := by
  let u : Plane := EuclideanSpace.single (0 : Fin 2) r
  have hu : ‖u‖ = r := by simp [u, abs_of_pos hr]
  refine ⟨x + u, ?_, x - u, ?_, ?_⟩
  · simp [hu]
  · have he : x - u - x = -u := by abel
    simp [he, hu]
  · intro h
    have he := congrArg (fun v : Plane => v 0) h
    simp [u] at he
    linarith

private theorem plane_sphere_preperfect (x : Plane) {r : ℝ} (hr : 0 < r) :
    Preperfect (sphere x r) := by
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hrank : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, hdim]
    norm_num
  exact (isConnected_sphere hrank x hr.le).isPreconnected.preperfect_of_nontrivial
    (plane_sphere_nontrivial x hr)

private theorem sphere_diff_closure (x : Plane) {r : ℝ} (hr : 0 < r) :
    closure (sphere x r \ {0}) = sphere x r := by
  refine (closure_minimal sdiff_subset isClosed_sphere).antisymm ?_
  intro z hz
  by_cases he : z = 0
  · subst z
    rw [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
    exact plane_sphere_preperfect x hr 0 hz
  · exact subset_closure ⟨hz, by simpa using he⟩

private theorem sphere_image (x : Punctured) (r : ℝ) :
    (Subtype.val : Punctured → Plane) '' sphere x r = sphere (x : Plane) r \ {0} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw, w.property⟩
  · rintro ⟨hz, hne⟩
    exact ⟨⟨z, hne⟩, hz, rfl⟩

private theorem nonDiscrete_of_preperfect {s : Set Plane} (hs : s.Nonempty) (hp : Preperfect s) :
    ¬ IsDiscrete s := by
  intro h
  obtain ⟨z, hz⟩ := hs
  exact (hp z hz).ne (isDiscrete_iff_nhdsNE.mp h z hz)

private theorem plane_sphere_nondiscrete (x : Plane) {r : ℝ} (hr : 0 < r) :
    ¬ IsDiscrete (sphere x r) :=
  nonDiscrete_of_preperfect (plane_sphere_nontrivial x hr).nonempty (plane_sphere_preperfect x hr)

private theorem punctured_sphere_nondiscrete (x : Punctured) {r : ℝ} (hr : 0 < r) :
    ¬ IsDiscrete (sphere x r) := by
  intro h
  have himg := h.image_of_isOpenMap punctured_open.isOpenEmbedding_subtypeVal.isOpenMap
    Subtype.val_injective
  rw [sphere_image] at himg
  apply nonDiscrete_of_preperfect _ _ himg
  · rw [← closure_nonempty_iff, sphere_diff_closure _ hr]
    exact (plane_sphere_nontrivial (x : Plane) hr).nonempty
  · rw [sdiff_eq, inter_comm]
    exact (plane_sphere_preperfect (x : Plane) hr).open_inter punctured_open

private theorem punctured_tube_volume (x : Punctured) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    metricVolume 2 Punctured (cthickening t (sphere x r)) =
      metricVolume 2 Plane (cthickening t (sphere (x : Plane) r)) := by
  -- The portion of the sphere that survives the puncture is dense in the full sphere.
  have he : cthickening t (sphere x r) =
      Subtype.val ⁻¹' cthickening t (sphere (x : Plane) r) := by
    ext z
    simp only [mem_cthickening_iff, mem_preimage]
    rw [← infEDist_image punctured_isometry, sphere_image, ← infEDist_closure, sphere_diff_closure _ hr]
  have := Measure.nullSingletonClass_hausdorff Plane (d := 2) (by norm_num)
  rw [he]
  simp only [metricVolume, Measure.smul_apply, Nat.cast_ofNat]
  rw [punctured_isometry.hausdorffMeasure_preimage (Or.inl (by norm_num)), Subtype.range_coe,
    ← Set.sdiff_eq]
  congr 1
  apply measure_sdiff_null'
  exact measure_mono_null inter_subset_right (measure_singleton 0)

private theorem plane_volume : metricVolume 2 Plane = volume := by
  let μ : Measure Plane := Measure.hausdorffMeasure 2
  let B : Set Plane := ball 0 1
  have : Measure.IsAddHaarMeasure μ := by
    simpa [μ, Plane, finrank_euclideanSpace] using
      (isAddHaarMeasure_hausdorffMeasure (E := Plane))
  have hpos : μ B ≠ 0 := (isOpen_ball.measure_pos (μ := μ) (nonempty_ball.mpr zero_lt_one)).ne'
  have hfin : μ B ≠ ∞ := measure_ball_ne_top
  let c := Measure.addHaarScalarFactor (volume : Measure Plane) μ
  have hc : (volume : Measure Plane) = c • μ :=
    Measure.isAddLeftInvariant_eq_smul_of_innerRegular volume μ
  change (volume B / μ B) • μ = volume
  have he : volume B / μ B = (c : ℝ≥0∞) := by
    rw [hc, Measure.smul_apply]
    exact ENNReal.mul_div_cancel_right hpos hfin
  rw [he, Measure.coe_nnreal_smul]
  exact hc.symm

private theorem dist_to_sphere (x y : Plane) {r : ℝ} (hr : 0 < r) :
    infDist y (sphere x r) = |dist y x - r| := by
  have hs := (plane_sphere_nontrivial x hr).nonempty
  refine le_antisymm ?_ ((le_infDist hs).2 ?_)
  · by_cases he : y = x
    · subst y
      obtain ⟨z, hz⟩ := hs
      have h := infDist_le_dist_of_mem (x := x) hz
      rw [dist_comm x z, mem_sphere.mp hz] at h
      simpa [abs_of_nonpos (neg_nonpos.mpr hr.le)] using h
    · let a : ℝ := r / ‖y - x‖
      let z : Plane := x + a • (y - x)
      have hyx : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      have ha : 0 ≤ a := div_nonneg hr.le hyx.le
      have haz : a * ‖y - x‖ = r := div_mul_cancel₀ _ hyx.ne'
      have hz : z ∈ sphere x r := by
        rw [mem_sphere, dist_eq_norm]
        have hz' : z - x = a • (y - x) := by dsimp [z]; abel
        rw [hz', norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, haz]
      apply (infDist_le_dist_of_mem hz).trans
      rw [dist_eq_norm y z, dist_eq_norm y x]
      have he' : y - z = (1 - a) • (y - x) := by dsimp [z]; module
      rw [he', norm_smul, Real.norm_eq_abs]
      calc
        |1 - a| * ‖y - x‖ = |(1 - a) * ‖y - x‖| := by rw [abs_mul, abs_of_pos hyx]
        _ ≤ _ := by rw [sub_mul, one_mul, haz]
  · intro z hz
    simpa [mem_sphere.mp hz, dist_comm y z] using abs_dist_sub_le y z x

private theorem sphere_tube_annulus (x : Plane) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    cthickening t (sphere x r) = closedBall x (r + t) \ ball x (r - t) := by
  ext y
  have he : ENNReal.ofReal (infDist y (sphere x r)) = infEDist y (sphere x r) :=
    ENNReal.ofReal_toReal (infEDist_ne_top (plane_sphere_nontrivial x hr).nonempty)
  rw [mem_cthickening_iff, ← he,
    ENNReal.ofReal_le_ofReal_iff ht, dist_to_sphere x y hr, abs_le, Set.mem_sdiff, mem_closedBall, mem_ball,
    not_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

private noncomputable def unitDiskArea : ℝ := volume.real (ball (0 : Plane) 1)

private theorem plane_profile (x : Plane) {r : ℝ} (hr : 0 < r) :
    HasSphereProfile 2 x r (4 * unitDiskArea * r) := by
  let V := fun t : ℝ => volume (cthickening t (sphere x r))
  unfold HasSphereProfile
  simp only [plane_volume]
  have hfin (t : ℝ) (ht : 0 ≤ t) : V t ≠ ∞ := by
    change volume (cthickening t (sphere x r)) ≠ ∞
    rw [sphere_tube_annulus x hr ht]
    exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono sdiff_subset)
  refine ⟨hfin 0 le_rfl, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht using hfin t ht
  · have hderiv : HasDerivWithinAt (fun t : ℝ => 4 * unitDiskArea * r * t)
        (4 * unitDiskArea * r) (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 * unitDiskArea * r)).hasDerivWithinAt
    have heq (t : ℝ) (ht : 0 ≤ t) (ht' : t < r) :
        (V t).toReal = 4 * unitDiskArea * r * t := by
      change volume.real (cthickening t (sphere x r)) = _
      rw [sphere_tube_annulus x hr ht]
      have hsub : ball x (r - t) ⊆ closedBall x (r + t) :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
      rw [measureReal_sdiff hsub measurableSet_ball measure_closedBall_lt_top.ne,
        measureReal_def, measureReal_def,
        Measure.addHaar_closedBall volume x (show 0 ≤ r + t by linarith),
        Measure.addHaar_ball volume x (show 0 ≤ r - t by linarith)]
      have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
      simp only [hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        unitDiskArea, measureReal_def]
      ring
    apply hderiv.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht ht'
      exact heq t ht ht'
    · exact heq 0 le_rfl hr

private theorem punctured_profile (x : Punctured) {r : ℝ} (hr : 0 < r) :
    HasSphereProfile 2 x r (4 * unitDiskArea * r) := by
  have h := plane_profile (x : Plane) hr
  unfold HasSphereProfile at h ⊢
  simp only [punctured_tube_volume x hr]
  exact h

private theorem punctured_not_isometric : ¬ Nonempty (Punctured ≃ᵢ Plane) := by
  rintro ⟨e⟩
  let : CompleteSpace Punctured := e.completeSpace
  have hclosed : IsClosed Punctured := by
    simpa only [Subtype.range_coe] using punctured_isometry.isClosedEmbedding.isClosed_range
  have hzero : (0 : Plane) ∈ closure Punctured := by
    rw [punctured_dense.closure_eq]
    exact mem_univ _
  rw [hclosed.closure_eq] at hzero
  exact hzero (mem_singleton _)

end OMA.S_mo_65279

open OMA.S_mo_65279 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65279.main) := by
  intro h
  let : ChartedSpace Plane Punctured := punctured_open.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : Nonempty Punctured := by
    obtain ⟨x, hx⟩ := punctured_dense.nonempty
    exact ⟨⟨x, hx⟩⟩
  apply punctured_not_isometric
  apply h 2 2 Punctured Plane punctured_intrinsic plane_intrinsic
  refine ⟨Subtype.val, fun x r hr => ⟨?_, ?_⟩⟩
  · exact ⟨4 * unitDiskArea * r, punctured_profile x hr, plane_profile (x : Plane) hr⟩
  · rintro (hd | hd)
    · exact (punctured_sphere_nondiscrete x hr hd).elim
    · exact (plane_sphere_nondiscrete (x : Plane) hr hd).elim
