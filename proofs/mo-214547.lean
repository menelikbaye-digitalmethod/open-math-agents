-- Credit: @zhibuzhibu
import OMAStatements.S_mo_214547

open Set MeasureTheory Filter Metric
open scoped Topology ENNReal ContDiff Pointwise

namespace OMA.Work

open OMA.S_mo_214547

noncomputable section

abbrev V := E 2

private def half (x v : V) (r : ℝ) : Set V :=
  {y | y ∈ ball x r ∧ 0 < inner ℝ (y - x) v}

private theorem half_scale (x v : V) {r : ℝ} (hr : 0 < r) :
    half x v r = (fun y : V => y + x) '' (r • half 0 v 1) := by
  ext y
  constructor
  · rintro ⟨hy, hv⟩
    refine ⟨y - x, ?_, by simp⟩
    refine ⟨r⁻¹ • (y - x), ?_, by simp [hr.ne']⟩
    constructor
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      rw [mem_ball, dist_eq_norm] at hy
      exact (inv_mul_lt_iff₀ hr).2 (by simpa using hy)
    · simpa [inner_smul_left, inv_pos.mpr hr] using mul_pos (inv_pos.mpr hr) hv
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    constructor
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_lt_iff_lt_one_right hr).2 (by simpa [mem_ball] using hz.1)
    · simpa [inner_smul_left] using mul_pos hr (by simpa using hz.2)

private theorem half_volume (x v : V) {r : ℝ} (hr : 0 < r) :
    volume.real (half x v r) = r ^ 2 * volume.real (half 0 v 1) := by
  rw [half_scale x v hr, image_add_right, measureReal_def,
    measure_preimage_add_right, Measure.addHaar_smul_of_nonneg volume hr.le,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  simp [V, E, measureReal_def]

private theorem half_pos (v : V) (hv : ‖v‖ = 1) :
    0 < volume.real (half 0 v 1) := by
  have ho : IsOpen (half 0 v 1) :=
    isOpen_ball.inter (isOpen_lt continuous_const (show Continuous (fun y : V => inner ℝ (y - 0) v) by fun_prop))
  have hn : (half 0 v 1).Nonempty := by
    refine ⟨(1 / 2 : ℝ) • v, ?_, ?_⟩
    · norm_num [mem_ball, norm_smul, hv]
    · simp [inner_smul_left, real_inner_self_eq_norm_sq, hv]
  exact ENNReal.toReal_pos (ho.measure_pos volume hn).ne'
    (ne_of_lt ((measure_mono (fun _ h => h.1)).trans_lt (measure_ball_lt_top)))

private theorem local_limit_value (u : V → ℝ) (x v : V) (a c : ℝ)
    (hv : ‖v‖ = 1) (hu : ∀ᶠ y in 𝓝 x, u y = c)
    (hl : Tendsto (fun r : ℝ => (r ^ 2)⁻¹ * ∫ y in half x v r, |u y - a|)
      (𝓝[>] 0) (𝓝 0)) : a = c := by
  obtain ⟨d, hd, hud⟩ := Metric.eventually_nhds_iff.mp hu
  have he : (fun r : ℝ => (r ^ 2)⁻¹ * ∫ y in half x v r, |u y - a|)
      =ᶠ[𝓝[>] 0] fun _ => |c - a| * volume.real (half 0 v 1) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hd)] with r hr hrd
    have hi : (∫ y in half x v r, |u y - a|) =
        volume.real (half x v r) * |c - a| := by
      rw [← smul_eq_mul, ← setIntegral_const]
      apply setIntegral_congr_fun
      · exact isOpen_ball.measurableSet.inter (isOpen_lt continuous_const (show Continuous (fun y : V => inner ℝ (y - x) v) by fun_prop)).measurableSet
      · intro y hy
        change |u y - a| = |c - a|
        rw [hud (hy.1.trans_le hrd.le)]
    rw [hi, half_volume x v hr]
    have hrn : r ≠ 0 := ne_of_gt hr
    simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hrn), one_mul]
    exact mul_comm _ _
  have hz : |c - a| * volume.real (half 0 v 1) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hl.congr' he)
  have : c - a = 0 := abs_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (half_pos v hv).ne')
  linarith

private theorem not_jump_locally_constant (u : V → ℝ) (x : V) (c : ℝ)
    (hu : ∀ᶠ y in 𝓝 x, u y = c) (v : V) (a b : ℝ) :
    ¬ IsApproxJump u x v a b := by
  rintro ⟨hv, hab, ha, hb⟩
  have hac := local_limit_value u x v a c hv hu ha
  have hbc : b = c := local_limit_value u x (-v) b c (by simpa using hv) hu (by
    simpa only [half, inner_neg_right, neg_pos] using hb)
  exact hab (hac.trans hbc.symm)

private theorem disk_smooth : SmoothBoundary (ball (0 : V) 2) := by
  intro x hx
  have hx2 : ‖x‖ = 2 := by
    simpa [frontier_ball (0 : V) (by norm_num : (2 : ℝ) ≠ 0), mem_sphere] using hx
  refine ⟨{y : V | y ≠ 0}, isOpen_ne,
    (by intro h; simp [h] at hx2), fun y => ‖y‖ ^ 2 - 4,
    (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · intro y hy he
    have hd := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 4).fderiv
    rw [hd] at he
    have hh := congrArg (fun L : V →L[ℝ] ℝ => L y) he
    simp [real_inner_self_eq_norm_sq] at hh
    exact hy hh
  · ext y
    simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_setOf_eq]
    constructor
    · rintro ⟨h, hn⟩
      exact ⟨hn, by nlinarith [norm_nonneg y]⟩
    · rintro ⟨hn, h⟩
      exact ⟨by nlinarith [norm_nonneg y], hn⟩

private theorem disk_boundary_finite :
    Measure.hausdorffMeasure (1 : ℝ) (frontier (ball (0 : V) 2)) < ⊤ := by
  let e := Complex.orthonormalBasisOneI.repr
  have himg : e '' sphere (0 : ℂ) 2 = sphere (0 : V) 2 := by
    simpa using e.toIsometryEquiv.image_sphere (0 : ℂ) 2
  rw [frontier_ball (0 : V) (by norm_num : (2 : ℝ) ≠ 0), ← himg,
    e.isometry.hausdorffMeasure_image (Or.inl (by norm_num))]
  have hi := (lipschitzWith_circleMap (0 : ℂ) 2).hausdorffMeasure_image_le
    (d := 1) (by norm_num) (Ioc 0 (2 * Real.pi))
  rw [image_circleMap_Ioc] at hi
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hi
  refine hi.trans_lt ?_
  rw [hausdorffMeasure_real]
  refine ENNReal.mul_lt_top ?_ ?_
  · simp only [ENNReal.rpow_one, ENNReal.coe_lt_top]
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top


private def vec (a b : ℝ) : V := WithLp.toLp 2 ![a, b]

private def box (r : ℝ) : Set V := {x | |x 0| ≤ r ∧ |x 1| ≤ r}

private def inside (r : ℝ) : Set V := {x | |x 0| < r ∧ |x 1| < r}

private def shell (r : ℝ) : Set V :=
  {x | x ∈ box r ∧ (|x 0| = r ∨ |x 1| = r)}

private def corners (r : ℝ) : Set V :=
  {vec r r, vec r (-r), vec (-r) r, vec (-r) (-r)}

private def face (r : ℝ) (i : Fin 2) (s : ℝ) : Set V :=
  {x | x i = s * r ∧ |x i.rev| < r}

private def edge (i : Fin 2) (q t : ℝ) : V :=
  if i = 0 then vec q t else vec t q

private def unit (i : Fin 2) (s : ℝ) : V := s • EuclideanSpace.single i 1

private def spike (r A : ℝ) : V → ℝ := (box r).indicator (fun _ => A)

private theorem coordinate_bound (x : V) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private theorem coordinate_dist (x y : V) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  simpa [dist_eq_norm] using coordinate_bound (x - y) i

private theorem box_closed (r : ℝ) : IsClosed (box r) := by
  exact (isClosed_le (show Continuous (fun x : V => |x 0|) by fun_prop) continuous_const).inter
    (isClosed_le (show Continuous (fun x : V => |x 1|) by fun_prop) continuous_const)

private theorem inside_open (r : ℝ) : IsOpen (inside r) := by
  exact (isOpen_lt (show Continuous (fun x : V => |x 0|) by fun_prop) continuous_const).inter
    (isOpen_lt (show Continuous (fun x : V => |x 1|) by fun_prop) continuous_const)

private theorem spike_locally_constant (r A : ℝ) (x : V) (hx : x ∉ shell r) :
    ∃ c : ℝ, ∀ᶠ y in 𝓝 x, spike r A y = c := by
  by_cases hbox : x ∈ box r
  · have hi : x ∈ inside r := by
      have hh : ¬ (|x 0| = r ∨ |x 1| = r) := fun h => hx ⟨hbox, h⟩
      exact ⟨lt_of_le_of_ne hbox.1 (fun h => hh (Or.inl h)),
        lt_of_le_of_ne hbox.2 (fun h => hh (Or.inr h))⟩
    refine ⟨A, (show ∀ᶠ y in 𝓝 x, y ∈ inside r from (inside_open r).mem_nhds hi).mono ?_⟩
    intro y hy
    exact indicator_of_mem (show y ∈ box r from ⟨hy.1.le, hy.2.le⟩) (fun _ : V => A)
  · refine ⟨0, (show ∀ᶠ y in 𝓝 x, y ∉ box r from (box_closed r).isOpen_compl.mem_nhds hbox).mono ?_⟩
    intro y hy
    exact indicator_of_notMem hy _

private theorem jump_subset_shell (r A : ℝ) :
    JumpSet (ball (0 : V) 2) (spike r A) ⊆ shell r := by
  intro x hx
  by_contra hn
  obtain ⟨c, hc⟩ := spike_locally_constant r A x hn
  obtain ⟨v, a, b, hab⟩ := hx.2
  exact not_jump_locally_constant _ _ c hc v a b hab

private theorem edge_isometry (i : Fin 2) (q : ℝ) : Isometry (edge i q) := by
  apply Isometry.of_dist_eq
  intro a b
  fin_cases i <;> simp [edge, vec, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private theorem edge_face (r : ℝ) (i : Fin 2) (s : ℝ) :
    edge i (s * r) '' Ioo (-r) r = face r i s := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    fin_cases i <;> simpa [face, edge, vec, abs_lt] using ht
  · intro hx
    refine ⟨x i.rev, ?_, ?_⟩
    · exact abs_lt.mp hx.2
    · fin_cases i <;> ext j <;> fin_cases j <;> simp_all [face, edge, vec]

private theorem face_measurable (r : ℝ) (i : Fin 2) (s : ℝ) : MeasurableSet (face r i s) := by
  rw [← edge_face]
  exact (edge_isometry i _).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
    measurableSet_Ioo

private theorem face_normal (r : ℝ) (i : Fin 2) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hr : 0 < r) (x : V) (hx : x ∈ face r i s) :
    ∃ d > 0, ∀ y ∈ ball x d,
      (0 < inner ℝ (y - x) (unit i s) → y ∉ box r) ∧
      (inner ℝ (y - x) (unit i s) < 0 → y ∈ box r) := by
  refine ⟨min r (r - |x i.rev|), lt_min hr (sub_pos.mpr hx.2), ?_⟩
  intro y hy
  have hd : |y i - x i| < r := (coordinate_dist y x i).trans_lt (hy.trans_le (min_le_left _ _))
  have hd' : |y i.rev - x i.rev| < r - |x i.rev| :=
    (coordinate_dist y x i.rev).trans_lt (hy.trans_le (min_le_right _ _))
  have ho : |y i.rev| < r := by
    have ha := abs_add_le (y i.rev - x i.rev) (x i.rev)
    rw [sub_add_cancel] at ha
    linarith
  have he : inner ℝ (y - x) (unit i s) = s * (y i - x i) := by
    simp [unit, inner_smul_right, EuclideanSpace.inner_single_right]
  have hc := hx.1
  constructor
  · intro hp hb
    have hi : |y i| ≤ r := by fin_cases i <;> [exact hb.1; exact hb.2]
    rw [he] at hp
    rcases abs_le.mp hi with ⟨hl, hu⟩
    rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hp hc <;> linarith
  · intro hm
    rw [he] at hm
    have hi : |y i| ≤ r := by
      rcases abs_lt.mp hd with ⟨hl, hu⟩
      rcases hs with rfl | rfl <;> simp only [one_mul, neg_one_mul] at hm hc <;>
        rw [abs_le] <;> constructor <;> linarith
    fin_cases i
    · exact ⟨hi, ho.le⟩
    · exact ⟨ho.le, hi⟩

private theorem face_jump (r A : ℝ) (hr : 0 < r) (hA : A ≠ 0)
    (i : Fin 2) (s : ℝ) (hs : s = 1 ∨ s = -1) (x : V) (hx : x ∈ face r i s) :
    IsApproxJump (spike r A) x (unit i s) 0 A := by
  obtain ⟨d, hd, hlocal⟩ := face_normal r i s hs hr x hx
  refine ⟨?_, Ne.symm hA, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> simp [unit, norm_smul]
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hd)] with ρ hρ
    have hz : (∫ y in {y | y ∈ ball x ρ ∧ 0 < inner ℝ (y - x) (unit i s)},
        |spike r A y - 0|) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      rw [show spike r A y = 0 from indicator_of_notMem
        ((hlocal y (ball_subset_ball (le_of_lt hρ) hy.1)).1 hy.2) _]
      simp
    simp only [hz, mul_zero]
  · apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hd)] with ρ hρ
    have hz : (∫ y in {y | y ∈ ball x ρ ∧ inner ℝ (y - x) (unit i s) < 0},
        |spike r A y - A|) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      rw [show spike r A y = A from indicator_of_mem
        ((hlocal y (ball_subset_ball (le_of_lt hρ) hy.1)).2 hy.2) _]
      simp
    simp only [hz, mul_zero]


private def axis (k : Fin 4) : Fin 2 := if k.val < 2 then 0 else 1

private def sign (k : Fin 4) : ℝ := if k.val % 2 = 0 then 1 else -1

private def faces (r : ℝ) (k : Fin 4) := face r (axis k) (sign k)
private def edges (r : ℝ) (k : Fin 4) := edge (axis k) (sign k * r)
private def normals (k : Fin 4) := unit (axis k) (sign k)
private def regular (r : ℝ) : Set V := ⋃ k : Fin 4, faces r k

private theorem signs (k : Fin 4) : sign k = 1 ∨ sign k = -1 := by
  fin_cases k <;> simp [sign]

private theorem faces_disjoint (r : ℝ) (hr : 0 < r) :
    Pairwise (fun i j : Fin 4 => Disjoint (faces r i) (faces r j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hx hy
  fin_cases i <;> fin_cases j <;>
    dsimp [faces, face, axis, sign] at hx hy <;>
    simp only [abs_lt] at hx hy <;> norm_num at hij <;>
    rcases hx with ⟨hx0, hx1, hx2⟩ <;> rcases hy with ⟨hy0, hy1, hy2⟩ <;> linarith

private theorem regular_measurable (r : ℝ) : MeasurableSet (regular r) :=
  MeasurableSet.iUnion (fun k => face_measurable r (axis k) (sign k))

private theorem abs_sides {a r : ℝ} (h : |a| = r) : a = r ∨ a = -r := by
  rcases le_total 0 a with ha | ha
  · left; simpa [abs_of_nonneg ha] using h
  · right; rw [abs_of_nonpos ha] at h; linarith

private theorem shell_covered (r : ℝ) : shell r ⊆ corners r ∪ regular r := by
  intro x hx
  have hbox := hx.1
  by_cases hc : |x 0| = r ∧ |x 1| = r
  · left
    rcases abs_sides hc.1 with h0 | h0 <;> rcases abs_sides hc.2 with h1 | h1
    all_goals
      have hv : x = vec (x 0) (x 1) := by ext i; fin_cases i <;> simp [vec]
      rw [hv]
      simp [corners, h0, h1]
  · right
    rcases hx.2 with h0 | h1
    · have ho : |x 1| < r := lt_of_le_of_ne hbox.2 (fun h1 => hc ⟨h0, h1⟩)
      rcases abs_sides h0 with h0 | h0
      · exact mem_iUnion.mpr ⟨0, by simpa [faces, face, axis, sign] using And.intro h0 ho⟩
      · exact mem_iUnion.mpr ⟨1, by simpa [faces, face, axis, sign] using And.intro h0 ho⟩
    · have ho : |x 0| < r := lt_of_le_of_ne hbox.1 (fun h0 => hc ⟨h0, h1⟩)
      rcases abs_sides h1 with h1 | h1
      · exact mem_iUnion.mpr ⟨2, by simpa [faces, face, axis, sign] using And.intro h1 ho⟩
      · exact mem_iUnion.mpr ⟨3, by simpa [faces, face, axis, sign] using And.intro h1 ho⟩

private theorem box_norm (r : ℝ) (hr : 0 < r) (x : V) (hx : x ∈ box r) : ‖x‖ ≤ 2 * r := by
  have h0 := (sq_le_sq₀ (abs_nonneg (x 0)) hr.le).2 hx.1
  have h1 := (sq_le_sq₀ (abs_nonneg (x 1)) hr.le).2 hx.2
  have hn := EuclideanSpace.real_norm_sq_eq x
  simp only [Fin.sum_univ_two] at hn
  rw [sq_abs] at h0 h1
  nlinarith [norm_nonneg x]

private theorem faces_box (r : ℝ) (hr : 0 < r) (k : Fin 4) : faces r k ⊆ box r := by
  intro x hx
  fin_cases k <;> simp_all [faces, face, axis, sign, box, abs_of_pos hr, abs_lt] <;>
    rw [abs_le] <;> constructor <;> linarith [hx.2.1, hx.2.2]

private theorem faces_jump (r A : ℝ) (hr : 0 < r) (hsmall : r ≤ 1 / 4) (hA : A ≠ 0)
    (k : Fin 4) : faces r k ⊆ JumpSet (ball (0 : V) 2) (spike r A) := by
  intro x hx
  refine ⟨?_, normals k, 0, A, face_jump r A hr hA (axis k) (sign k) (signs k) x hx⟩
  have hn := box_norm r hr x (faces_box r hr k hx)
  rw [mem_ball, dist_zero_right]
  linarith


private abbrev H : Measure V := Measure.hausdorffMeasure 1

private theorem map_edges (r : ℝ) (k : Fin 4) :
    (volume.restrict (Ioo (-r) r)).map (edges r k) = H.restrict (faces r k) := by
  have he : Isometry (edges r k) := edge_isometry (axis k) (sign k * r)
  have hm := he.isClosedEmbedding.measurableEmbedding
  have hi : edges r k '' Ioo (-r) r = faces r k := edge_face r (axis k) (sign k)
  calc
    _ = ((Measure.hausdorffMeasure 1 : Measure ℝ).restrict (Ioo (-r) r)).map (edges r k) := by
      rw [hausdorffMeasure_real]
    _ = ((Measure.hausdorffMeasure 1 : Measure ℝ).map (edges r k)).restrict
        (edges r k '' Ioo (-r) r) := by
      rw [hm.restrict_map, he.injective.preimage_image]
    _ = H.restrict (faces r k) := by
      rw [he.map_hausdorffMeasure (Or.inl (by norm_num)),
        Measure.restrict_restrict_of_subset (image_subset_range _ _), hi]

private theorem jump_measure (r A : ℝ) (hr : 0 < r) (hsmall : r ≤ 1 / 4) (hA : A ≠ 0) :
    H.restrict (JumpSet (ball (0 : V) 2) (spike r A)) =
      ∑ k : Fin 4, (volume.restrict (Ioo (-r) r)).map (edges r k) := by
  haveI := Measure.nullSingletonClass_hausdorff V (by norm_num : (0 : ℝ) < 1)
  have hf : (corners r).Finite := by simp [corners]
  have hc : H (corners r) = 0 := hf.measure_zero H
  have he : JumpSet (ball (0 : V) 2) (spike r A) =ᵐ[H] regular r := by
    filter_upwards [show ∀ᵐ x ∂H, x ∉ corners r from ae_iff.mpr (by simpa using hc)] with x hx
    apply propext
    constructor
    · intro hj
      exact (shell_covered r (jump_subset_shell r A hj)).resolve_left hx
    · intro hj
      obtain ⟨k, hk⟩ := mem_iUnion.mp hj
      exact faces_jump r A hr hsmall hA k hk
  rw [Measure.restrict_congr_set he, regular,
    Measure.restrict_iUnion (faces_disjoint r hr)
      (fun k => face_measurable r (axis k) (sign k)), Measure.sum_fintype]
  exact Finset.sum_congr rfl fun k _ => (map_edges r k).symm

private def chosen (u : V → ℝ) (x : V) : V × ℝ × ℝ := by
  classical
  exact if h : ∃ v a b, IsApproxJump u x v a b then
    (Classical.choose h, Classical.choose (Classical.choose_spec h),
      Classical.choose (Classical.choose_spec (Classical.choose_spec h))) else (0, 0, 0)

private theorem chosen_spec (u : V → ℝ) (x : V)
    (h : ∃ v a b, IsApproxJump u x v a b) :
    IsApproxJump u x (chosen u x).1 (chosen u x).2.1 (chosen u x).2.2 := by
  classical
  simp only [chosen, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))

private def data (r A : ℝ) (x : V) : V × ℝ × ℝ := by
  classical
  exact if h : ∃ k : Fin 4, x ∈ faces r k then (normals (Classical.choose h), 0, A)
    else chosen (spike r A) x

private theorem data_face (r A : ℝ) (hr : 0 < r) (k : Fin 4) (x : V)
    (hx : x ∈ faces r k) : data r A x = (normals k, 0, A) := by
  classical
  have h : ∃ j : Fin 4, x ∈ faces r j := ⟨k, hx⟩
  have hk : Classical.choose h = k := by
    by_contra hn
    exact disjoint_left.mp (faces_disjoint r hr hn) (Classical.choose_spec h) hx
  simp only [data, dif_pos h, hk]

private theorem data_spec (r A : ℝ) (hr : 0 < r) (hA : A ≠ 0) (x : V)
    (hx : x ∈ JumpSet (ball (0 : V) 2) (spike r A)) :
    IsApproxJump (spike r A) x (data r A x).1 (data r A x).2.1 (data r A x).2.2 := by
  classical
  by_cases h : ∃ k : Fin 4, x ∈ faces r k
  · obtain ⟨k, hk⟩ := h
    rw [data_face r A hr k x hk]
    exact face_jump r A hr hA (axis k) (sign k) (signs k) x hk
  · simp only [data, dif_neg h]
    exact chosen_spec _ _ hx.2

private theorem data_edge (r A : ℝ) (hr : 0 < r) (k : Fin 4) (t : ℝ)
    (ht : t ∈ Ioo (-r) r) : data r A (edges r k t) = (normals k, 0, A) := by
  apply data_face r A hr k
  change edge (axis k) (sign k * r) t ∈ face r (axis k) (sign k)
  rw [← edge_face r (axis k) (sign k)]
  exact ⟨t, ht, rfl⟩

private theorem jump_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r A : ℝ) (hr : 0 < r) (hsmall : r ≤ 1 / 4) (hA : A ≠ 0) (f : V → F)
    (hf : ∀ k : Fin 4, IntegrableOn (fun t => f (edges r k t)) (Ioo (-r) r)) :
    Integrable f (H.restrict (JumpSet (ball (0 : V) 2) (spike r A))) := by
  rw [jump_measure r A hr hsmall hA]
  apply integrable_finsetSum_measure.mpr
  intro k _
  exact (edge_isometry (axis k) (sign k * r)).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
    (hf k)

private theorem jump_integral (r A : ℝ) (hr : 0 < r) (hsmall : r ≤ 1 / 4) (hA : A ≠ 0)
    (f : V → ℝ)
    (hf : ∀ k : Fin 4, IntegrableOn (fun t => f (edges r k t)) (Ioo (-r) r)) :
    (∫ x in JumpSet (ball (0 : V) 2) (spike r A), f x ∂H) =
      ∑ k : Fin 4, ∫ t in Ioo (-r) r, f (edges r k t) := by
  rw [jump_measure r A hr hsmall hA]
  have hi : ∀ k : Fin 4, Integrable f ((volume.restrict (Ioo (-r) r)).map (edges r k)) := by
    intro k
    exact (edge_isometry (axis k) (sign k * r)).isClosedEmbedding.measurableEmbedding.integrable_map_iff.mpr
      (hf k)
  rw [integral_finsetSum_measure (fun k _ => hi k)]
  apply Finset.sum_congr rfl
  intro k _
  exact (edge_isometry (axis k) (sign k * r)).isClosedEmbedding.measurableEmbedding.integral_map f

private theorem data_integrable (r A : ℝ) (hr : 0 < r) (hsmall : r ≤ 1 / 4) (hA : A ≠ 0) :
    Integrable (data r A) (H.restrict (JumpSet (ball (0 : V) 2) (spike r A))) := by
  apply jump_integrable r A hr hsmall hA
  intro k
  apply (integrableOn_const (C := (normals k, (0 : ℝ), A)) (by simp)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (data_edge r A hr k t ht).symm


private def plane : (ℝ × ℝ) ≃L[ℝ] V :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

private theorem plane_volume : MeasurePreserving plane := by
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp
    ((volume_preserving_finTwoArrow ℝ).symm _)

private theorem continuous_div (φ : V → V) (hφ : ContDiff ℝ ∞ φ) : Continuous (div φ) := by
  have hd := hφ.continuous_fderiv (by simp)
  unfold div
  fun_prop

private theorem flux (r : ℝ) (hr : 0 < r) (φ : V → V) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x in box r, div φ x) =
      ∑ k : Fin 4, ∫ t in Ioo (-r) r, inner ℝ (normals k) (φ (edges r k t)) := by
  let p0 : V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let p1 : V →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  let F : (ℝ × ℝ) → V := fun x => φ (plane x)
  let D : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] V := fun x =>
    (fderiv ℝ φ (plane x)).comp plane.toContinuousLinearMap
  let f : ℝ × ℝ → ℝ := fun x => p0 (F x)
  let g : ℝ × ℝ → ℝ := fun x => p1 (F x)
  let f' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun x => p0.comp (D x)
  let g' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun x => p1.comp (D x)
  have hD (x : ℝ × ℝ) : HasFDerivAt F (D x) x :=
    ((hφ.differentiable (by simp) (plane x)).hasFDerivAt).comp x plane.hasFDerivAt
  have hdf (x : ℝ × ℝ) : HasFDerivAt f (f' x) x := p0.hasFDerivAt.comp x (hD x)
  have hdg (x : ℝ × ℝ) : HasFDerivAt g (g' x) x := p1.hasFDerivAt.comp x (hD x)
  have he (x : ℝ × ℝ) : f' x (1, 0) + g' x (0, 1) = div φ (plane x) := by
    rw [div, Fin.sum_univ_two]
    change (fderiv ℝ φ (plane x) (plane (1, 0))) 0 +
      (fderiv ℝ φ (plane x) (plane (0, 1))) 1 = _
    have h0 : plane (1, 0) = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i <;> rfl
    have h1 : plane (0, 1) = EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> rfl
    rw [h0, h1]
  have hic : Continuous (fun x : ℝ × ℝ => f' x (1, 0) + g' x (0, 1)) := by
    simpa only [he, Function.comp_def] using (continuous_div φ hφ).comp plane.continuous
  have hf : Continuous f := by
    exact p0.continuous.comp (hφ.continuous.comp plane.continuous)
  have hg : Continuous g := by
    exact p1.continuous.comp (hφ.continuous.comp plane.continuous)
  have hd := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g f' g'
    (-r, -r) (r, r) ⟨by linarith, by linarith⟩ hf.continuousOn hg.continuousOn
    (fun x _ => hdf x) (fun x _ => hdg x) hic.integrableOn_Icc
  have hp : plane ⁻¹' box r = Icc (-r, -r) (r, r) := by
    ext x
    simp [plane, box, mem_Icc, Prod.le_def, abs_le, vec]
    tauto
  rw [← plane_volume.setIntegral_preimage_emb plane.toHomeomorph.measurableEmbedding,
    hp]
  simp only [he] at hd
  rw [hd]
  simp [Fin.sum_univ_succ, normals, unit, edges, edge, axis, sign,
    f, g, F, p0, p1, plane, vec, inner_smul_left, EuclideanSpace.inner_single_left, integral_neg,
    intervalIntegral.integral_of_le (show -r ≤ r by linarith),
    setIntegral_congr_set ((Ioo_ae_eq_Ioc (μ := volume) (a := -r) (b := r)).symm)]
  ring


private theorem box_in_disk (r : ℝ) (hr : 0 < r) (hs : r ≤ 1 / 4) :
    box r ⊆ ball (0 : V) 2 := by
  intro x hx
  have hn := box_norm r hr x hx
  rw [mem_ball, dist_zero_right]
  linarith

private theorem spike_integrable (r A : ℝ) (hr : 0 < r) (hs : r ≤ 1 / 4) :
    IntegrableOn (spike r A) (ball (0 : V) 2) := by
  have hm : volume (box r) ≠ ⊤ := ne_of_lt
    ((measure_mono (box_in_disk r hr hs)).trans_lt measure_ball_lt_top)
  have hi : Integrable (spike r A) volume :=
    (integrable_indicator_iff (box_closed r).measurableSet).2 (integrableOn_const hm)
  exact hi.integrableOn

private theorem flux_integrable (r A : ℝ) (hr : 0 < r) (φ : V → V)
    (hφ : ContDiff ℝ ∞ φ) (k : Fin 4) :
    IntegrableOn (fun t => ((data r A (edges r k t)).2.1 - (data r A (edges r k t)).2.2) *
      inner ℝ (data r A (edges r k t)).1 (φ (edges r k t))) (Ioo (-r) r) := by
  have he : Continuous (edges r k) := (edge_isometry (axis k) (sign k * r)).continuous
  have hc : Continuous (fun t => -A * inner ℝ (normals k) (φ (edges r k t))) := by fun_prop
  apply (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [data_edge r A hr k t ht, Prod.fst, Prod.snd, zero_sub]

private theorem weak_identity (r A : ℝ) (hr : 0 < r) (hs : r ≤ 1 / 4) (hA : A ≠ 0)
    (φ : V → V) (hφ : ContDiff ℝ ∞ φ) :
    (∫ x in ball (0 : V) 2, spike r A x * div φ x) +
      (∫ x in JumpSet (ball (0 : V) 2) (spike r A),
        ((data r A x).2.1 - (data r A x).2.2) * inner ℝ (data r A x).1 (φ x) ∂H) = 0 := by
  have he : (fun x => spike r A x * div φ x) =
      (box r).indicator (fun x => A * div φ x) := by
    funext x
    by_cases hx : x ∈ box r <;> simp [spike, hx]
  rw [he, setIntegral_indicator (box_closed r).measurableSet,
    inter_eq_right.mpr (box_in_disk r hr hs), integral_const_mul, flux r hr φ hφ,
    jump_integral r A hr hs hA _ (flux_integrable r A hr φ hφ)]
  have hi : (∑ k : Fin 4, ∫ t in Ioo (-r) r,
      ((data r A (edges r k t)).2.1 - (data r A (edges r k t)).2.2) *
      inner ℝ (data r A (edges r k t)).1 (φ (edges r k t))) =
      -A * ∑ k : Fin 4, ∫ t in Ioo (-r) r, inner ℝ (normals k) (φ (edges r k t)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [data_edge r A hr k t ht, Prod.fst, Prod.snd, zero_sub]
  rw [hi]
  ring

set_option maxHeartbeats 600000 in
private theorem spike_sbv (r A : ℝ) (hr : 0 < r) (hs : r ≤ 1 / 4) (hA : A ≠ 0) :
    SBVDecomp (ball (0 : V) 2) (spike r A) (fun _ => 0)
      (fun x => (data r A x).1) (fun x => (data r A x).2.1) (fun x => (data r A x).2.2) := by
  have hi := data_integrable r A hr hs hA
  simp only [SBVDecomp, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num]
  refine ⟨spike_integrable r A hr hs, integrable_zero _ _ _ ,
    data_spec r A hr hA, hi.fst.aestronglyMeasurable, hi.snd.fst.sub hi.snd.snd, ?_⟩
  intro φ hφ _ _
  simpa only [inner_zero_left, integral_zero, neg_zero, zero_sub] using
    (eq_neg_iff_add_eq_zero.mpr (weak_identity r A hr hs hA φ hφ))

private theorem jump_cost (r A : ℝ) (hr : 0 < r) (hs : r ≤ 1 / 4) (hA : A ≠ 0) :
    (∫ x in JumpSet (ball (0 : V) 2) (spike r A),
      |(data r A x).2.1 - (data r A x).2.2| ∂H) = 8 * r * |A| := by
  have hi (k : Fin 4) : IntegrableOn
      (fun t => |(data r A (edges r k t)).2.1 - (data r A (edges r k t)).2.2|)
      (Ioo (-r) r) := by
    apply (integrableOn_const (C := |A|) (by simp)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [data_edge r A hr k t ht]
    simp
  rw [jump_integral r A hr hs hA _ hi]
  have he (k : Fin 4) : (∫ t in Ioo (-r) r,
      |(data r A (edges r k t)).2.1 - (data r A (edges r k t)).2.2|) =
      2 * r * |A| := by
    have heq : (∫ t in Ioo (-r) r,
        |(data r A (edges r k t)).2.1 - (data r A (edges r k t)).2.2|) =
        ∫ _t in Ioo (-r) r, |A| := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [data_edge r A hr k t ht, Prod.fst, Prod.snd, zero_sub, abs_neg]
    rw [heq, setIntegral_const]
    have hlen : volume.real (Ioo (-r) r) = 2 * r := by
      rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
      ring
    simp [hlen, smul_eq_mul]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem zero_trace (r A : ℝ) (hr : 0 < r) (hs : r ≤ 1 / 4) :
    ∀ᵐ x ∂H.restrict (frontier (ball (0 : V) 2)),
      Tendsto (fun ρ : ℝ => (ρ ^ 2)⁻¹ *
        ∫ y in ball (0 : V) 2 ∩ ball x ρ, |spike r A y - 0|) (𝓝[>] 0) (𝓝 0) := by
  apply ae_restrict_of_forall_mem isClosed_frontier.measurableSet
  intro x hx
  have hx2 : ‖x‖ = 2 := by
    simpa [frontier_ball (0 : V) (by norm_num : (2 : ℝ) ≠ 0), mem_sphere] using hx
  apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with ρ hρ
  have hi : (∫ y in ball (0 : V) 2 ∩ ball x ρ, |spike r A y - 0|) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    have hn : y ∉ box r := by
      intro hb
      have hny := box_norm r hr y hb
      have hdist : dist y x < 1 := hy.2.trans hρ
      have htri := norm_add_le (x - y) y
      rw [sub_add_cancel, ← dist_eq_norm, dist_comm] at htri
      linarith
    rw [show spike r A y = 0 from indicator_of_notMem hn _]
    simp
  simp only [hi, mul_zero]

private theorem spike_exceeds (r A M : ℝ) (hr : 0 < r) (hs : r ≤ 1 / 4) (hAM : M < A)
    (hA : 0 < A) : ¬ ∀ᵐ x ∂volume.restrict (ball (0 : V) 2), |spike r A x| ≤ M := by
  intro hb
  rw [ae_restrict_iff' isOpen_ball.measurableSet] at hb
  have hz : volume {x : V | ¬ (x ∈ ball (0 : V) 2 → |spike r A x| ≤ M)} = 0 := ae_iff.mp hb
  have hsub : inside r ⊆ {x : V | ¬ (x ∈ ball (0 : V) 2 → |spike r A x| ≤ M)} := by
    intro x hx h
    have hbox : x ∈ box r := ⟨hx.1.le, hx.2.le⟩
    have hh := h (box_in_disk r hr hs hbox)
    rw [show spike r A x = A from indicator_of_mem hbox _, abs_of_pos hA] at hh
    linarith
  have hp : 0 < volume (inside r) :=
    (inside_open r).measure_pos volume ⟨0, by simpa [inside] using And.intro hr hr⟩
  exact hp.ne' (measure_mono_null hsub hz)

end
end OMA.Work

open OMA.Work

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214547.main) := by
  classical
  intro h
  have h2 := h 2 (by decide)
  simp only [Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num] at h2
  obtain ⟨M, hM⟩ := h2 (ball (0 : V) 2) isOpen_ball isBounded_ball
    disk_smooth disk_boundary_finite 1 1 1
    (by norm_num) (by norm_num) (by norm_num)
  let A : ℝ := |M| + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hAM : M < A := by dsimp [A]; linarith [le_abs_self M]
  have hA1 : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg M]
  let r : ℝ := 1 / (16 * A)
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : r ≤ 1 / 4 := by
    dsimp [r]
    apply (div_le_iff₀ (by positivity : 0 < 16 * A)).mpr
    linarith
  have hb := hM (spike r A) (fun _ => 0) (fun x => (data r A x).1)
    (fun x => (data r A x).2.1) (fun x => (data r A x).2.2) (fun _ => 0)
    (spike_sbv r A hr hs hA.ne') (zero_trace r A hr hs)
    ⟨0, by norm_num, by simp⟩ ⟨0, by norm_num, by simp⟩ (by
      rw [jump_cost r A hr hs hA.ne', abs_of_pos hA]
      dsimp [r]
      field_simp
      linarith)
  exact spike_exceeds r A M hr hs hAM hA hb
