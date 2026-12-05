import OMAStatements.S_mo_55788

/-!
Three walls and a planar cut in four dimensions give a contractible two-convex
domain with a plane section whose component retracts onto a circle.
-/

open Set Filter Topology
open scoped unitInterval BigOperators

namespace OMA.S_mo_55788

noncomputable section

private abbrev E := Ambient 4
private abbrev X (p : E) : ℝ := p 0
private abbrev Y (p : E) : ℝ := p 1
private abbrev Z (p : E) : ℝ := p 2
private abbrev A (p : E) : ℝ := p 3

private def point (x y z a : ℝ) : E := WithLp.toLp 2 ![x, y, z, a]

@[simp] private lemma point_x (x y z a : ℝ) : X (point x y z a) = x := rfl
@[simp] private lemma point_y (x y z a : ℝ) : Y (point x y z a) = y := rfl
@[simp] private lemma point_z (x y z a : ℝ) : Z (point x y z a) = z := rfl
@[simp] private lemma point_a (x y z a : ℝ) : A (point x y z a) = a := rfl

private lemma point_eta (p : E) : point (X p) (Y p) (Z p) (A p) = p := by
  ext i
  fin_cases i <;> rfl

private lemma cont_point : Continuous (fun q : ℝ × ℝ × ℝ × ℝ =>
    point q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private lemma cont_coord (i : Fin 4) : Continuous (fun p : E => p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i

private def h (x : ℝ) : ℝ := 5/4 * |x| - 5

private def region : Set E := {p |
  (X p = 0 → A p < 3 - |Y p|) ∧
  (Y p = 0 → |X p| - 3 < A p) ∧
  (Z p = 0 → -h (Y p) < A p ∧ A p < h (X p)) ∧
  (X p = 0 → Y p = 0 → Z p < 0)}

private lemma region_open : IsOpen region := by
  have cx : Continuous X := cont_coord 0
  have cy : Continuous Y := cont_coord 1
  have cz : Continuous Z := cont_coord 2
  have ca : Continuous A := cont_coord 3
  have c1 : Continuous (fun p : E => 3 - |Y p|) := by fun_prop
  have c2 : Continuous (fun p : E => |X p| - 3) := by fun_prop
  have c3 : Continuous (fun p : E => -h (Y p)) := by unfold h; fun_prop
  have c4 : Continuous (fun p : E => h (X p)) := by unfold h; fun_prop
  unfold region
  simp only [imp_iff_not_or]
  exact ((isClosed_eq cx continuous_const).isOpen_compl.union (isOpen_lt ca c1)).inter
    (((isClosed_eq cy continuous_const).isOpen_compl.union (isOpen_lt c2 ca)).inter
    (((isClosed_eq cz continuous_const).isOpen_compl.union
      ((isOpen_lt c3 ca).inter (isOpen_lt ca c4))).inter
    ((isClosed_eq cx continuous_const).isOpen_compl.union
      ((isClosed_eq cy continuous_const).isOpen_compl.union (isOpen_lt cz continuous_const)))))

/-- A lift of the once-around loop ends at a different point of the covering fibre. -/
private lemma circle_not_sc : ¬ SimplyConnectedSpace Circle := by
  intro hs
  let p : Path (1 : Circle) 1 :=
    ⟨⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)), by fun_prop⟩, by simp, by simp⟩
  let θ : C(unitInterval, ℝ) := ⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩
  have hp : p 0 = Circle.exp 0 := by simp
  -- adapted from `angleChange_of_lift` in proofs/Arxiv.2607.27197.maxwell_conjecture.variants.three_charges.R1.H1.lean
  have ht : θ = Circle.isCoveringMap_exp.liftPath p.toContinuousMap 0 hp :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' hp).mpr ⟨rfl, by simp [θ]⟩
  have hr : (Path.refl (1 : Circle)) 0 = Circle.exp 0 := by simp
  have he := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    (SimplyConnectedSpace.paths_homotopic p (Path.refl 1)) 0 hp hr
  rw [← ht] at he
  have hright : Circle.isCoveringMap_exp.liftPath (Path.refl (1 : Circle)).toContinuousMap 0 hr =
      ContinuousMap.const _ 0 := by
    exact Circle.isCoveringMap_exp.liftPath_const (by simp : (1 : Circle) = Circle.exp 0)
  rw [hright] at he
  change 2 * Real.pi * ((1 : unitInterval) : ℝ) = 0 at he
  norm_num at he

private def planeCoords : E →ₗ[ℝ] ℝ × ℝ where
  toFun p := (Z p, A p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def plane : AffineSubspace ℝ E :=
  AffineSubspace.mk' (point 0 0 1 0) planeCoords.ker

private lemma mem_plane (p : E) : p ∈ plane ↔ Z p = 1 ∧ A p = 0 := by
  change planeCoords (p - point 0 0 1 0) = 0 ↔ _
  change (Z p - 1, A p - 0) = ((0 : ℝ), (0 : ℝ)) ↔ _
  simp [Prod.ext_iff, sub_eq_zero]

private lemma plane_dim : Module.finrank ℝ plane.direction = 2 := by
  rw [plane, AffineSubspace.direction_mk']
  have hsurj : Function.Surjective planeCoords := fun ⟨z,a⟩ => ⟨point 0 0 z a, rfl⟩
  have hh := planeCoords.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod,
    Module.finrank_self, finrank_euclideanSpace_fin] at hh
  omega

private def circlePoint (c : Circle) : E := point (c : ℂ).re (c : ℂ).im 1 0

private lemma circlePoint_mem (c : Circle) : circlePoint c ∈ region ∩ (plane : Set E) := by
  have hn := Circle.normSq_coe c
  rw [Complex.normSq_apply] at hn
  have hx : |(c : ℂ).re| < 3 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (c : ℂ).im]
  have hy : |(c : ℂ).im| < 3 := by
    rw [abs_lt]
    constructor <;> nlinarith [sq_nonneg (c : ℂ).re]
  refine ⟨?_, (mem_plane _).mpr ⟨rfl, rfl⟩⟩
  change (_ → (0 : ℝ) < 3 - |(c : ℂ).im|) ∧
    (_ → |(c : ℂ).re| - 3 < (0 : ℝ)) ∧
    ((1 : ℝ) = 0 → _) ∧
    ((c : ℂ).re = 0 → (c : ℂ).im = 0 → (1 : ℝ) < 0)
  refine ⟨fun _ => by linarith, fun _ => by linarith, by norm_num, ?_⟩
  intro hx hy
  simp [hx, hy] at hn

private lemma retract_sc {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [SimplyConnectedSpace V] [PathConnectedSpace U] (i : C(U, V)) (r : C(V, U))
    (hr : Function.LeftInverse r i) : SimplyConnectedSpace U := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨inferInstance, ?_⟩
  intro x y p q
  have hh := SimplyConnectedSpace.paths_homotopic (p.map i.continuous) (q.map i.continuous)
  have hc := (hh.map r).pathCast (hr x).symm (hr y).symm
  have he (s : Path x y) :
      ((s.map i.continuous).map r.continuous).cast (hr x).symm (hr y).symm = s := by
    ext t
    exact hr (s t)
  rwa [he p, he q] at hc

private def complexCoord (p : E) : ℂ := (X p : ℂ) + (Y p : ℂ) * Complex.I

private lemma complexCoord_ne {p : E} (hp : p ∈ region ∩ (plane : Set E)) :
    complexCoord p ≠ 0 := by
  intro he
  have hx : X p = 0 := by simpa [complexCoord] using congrArg Complex.re he
  have hy : Y p = 0 := by simpa [complexCoord] using congrArg Complex.im he
  have hz := hp.1.2.2.2 hx hy
  rw [(mem_plane p).mp hp.2 |>.1] at hz
  norm_num at hz

private lemma circle_in_section :
    ¬ SimplyConnectedSpace
      (connectedComponentIn (region ∩ (plane : Set E)) (circlePoint 1)) := by
  intro hs
  let S := connectedComponentIn (region ∩ (plane : Set E)) (circlePoint 1)
  let : SimplyConnectedSpace S := hs
  have cc : Continuous circlePoint := by
    unfold circlePoint
    have hf : Continuous (fun c : Circle => ((c : ℂ).re, (c : ℂ).im, (1 : ℝ), (0 : ℝ))) := by
      exact (Complex.continuous_re.comp continuous_subtype_val).prodMk
        ((Complex.continuous_im.comp continuous_subtype_val).prodMk continuous_const)
    exact cont_point.comp hf
  have hi : ∀ c, circlePoint c ∈ S := by
    have hr := (isPreconnected_range cc).subset_connectedComponentIn
      (mem_range_self (1 : Circle)) (range_subset_iff.mpr circlePoint_mem)
    exact fun c => hr (mem_range_self c)
  let i : C(Circle, S) := ⟨fun c => ⟨circlePoint c, hi c⟩, cc.subtype_mk hi⟩
  let g : S → ℂ := fun p => complexCoord p
  have cg : Continuous g := by
    unfold g complexCoord
    exact ((Complex.continuous_ofReal.comp (cont_coord 0)).add
      ((Complex.continuous_ofReal.comp (cont_coord 1)).mul continuous_const)).comp continuous_subtype_val
  have ng (p : S) : g p ≠ 0 :=
    complexCoord_ne (connectedComponentIn_subset _ _ p.2)
  have normg (p : S) : ‖‖g p‖⁻¹ • g p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ng p))]
  let r : C(S, Circle) :=
    ⟨fun p => ⟨‖g p‖⁻¹ • g p, mem_sphere_zero_iff_norm.mpr (normg p)⟩,
      ((cg.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (ng p))).smul cg).subtype_mk _⟩
  apply circle_not_sc (retract_sc i r ?_)
  intro c
  have he : g (i c) = (c : ℂ) := by
    change complexCoord (circlePoint c) = _
    apply Complex.ext <;> simp [complexCoord, circlePoint]
  apply Subtype.ext
  change ‖g (i c)‖⁻¹ • g (i c) = (c : ℂ)
  rw [he, Circle.norm_coe, inv_one, one_smul]

/-- The projection omits a closed diamond and the positive vertical axis. -/
private def baseOK (x y z : ℝ) : Prop :=
  (z = 0 → 8 < |x| + |y|) ∧ (x = 0 → y = 0 → z < 0)

private def base : Set (ℝ × ℝ × ℝ) := {q | baseOK q.1 q.2.1 q.2.2}

private lemma region_base {p : E} (hp : p ∈ region) : baseOK (X p) (Y p) (Z p) := by
  refine ⟨fun hz => ?_, hp.2.2.2⟩
  obtain ⟨hl, hu⟩ := hp.2.2.1 hz
  unfold h at hl hu
  linarith

private def f (s : ℝ) : ℝ := max (5*s/8) (9*s/8-4)

private def k (z : ℝ) : ℝ := |z| / (2*|z|+2)

private def height (x y z : ℝ) : ℝ := f |x| - f |y| + (|x| - |y|) * k z

private lemma f_axis {s z : ℝ} (hs : 0 ≤ s) (hz : z ≠ 0 ∨ 8 < s) :
    s - 3 < f s + s * k z := by
  have hk : 0 ≤ k z := by unfold k; positivity
  have hsk := mul_nonneg hs hk
  have h1 : 5*s/8 ≤ f s := le_max_left _ _
  have h2 : 9*s/8-4 ≤ f s := le_max_right _ _
  rcases lt_trichotomy s 8 with hlt | he | hgt
  · linarith
  · have hz' : z ≠ 0 := hz.resolve_right (by linarith)
    have hkp : 0 < k z := by
      unfold k
      exact div_pos (abs_pos.mpr hz') (by positivity)
    have hsp := mul_pos (show 0 < s by linarith) hkp
    linarith
  · linarith

private lemma f_wall {s t : ℝ} (ht : 0 ≤ t) (hst : 8 < s+t) :
    f s - f t < 5/4*s-5 := by
  have h1 : 5*t/8 ≤ f t := le_max_left _ _
  have h2 : 9*t/8-4 ≤ f t := le_max_right _ _
  change max (5*s/8) (9*s/8-4) - f t < _
  rw [sub_lt_iff_lt_add, max_lt_iff]
  constructor <;> linarith

private lemma graph_mem {x y z : ℝ} (hb : baseOK x y z) :
    point x y z (height x y z) ∈ region := by
  have axis (u v : ℝ) (hh : baseOK u v z) (hv : v = 0) :
      |u| - 3 < f |u| + |u| * k z := by
    apply f_axis (abs_nonneg _)
    by_cases hz : z = 0
    · right
      simpa [hv] using hh.1 hz
    · exact Or.inl hz
  have fzero : f 0 = 0 := by norm_num [f]
  change (x = 0 → height x y z < 3 - |y|) ∧
    (y = 0 → |x| - 3 < height x y z) ∧
    (z = 0 → -h y < height x y z ∧ height x y z < h x) ∧ _
  refine ⟨?_, ?_, ?_, hb.2⟩
  · intro hx
    have hb' : baseOK y x z := by
      exact ⟨fun hz => by simpa [add_comm] using hb.1 hz, fun hy hx => hb.2 hx hy⟩
    have hh := axis y x hb' hx
    simp [height, hx, fzero]
    linarith
  · intro hy
    simpa [height, hy, fzero] using axis x y hb hy
  · intro hz
    have hh := hb.1 hz
    have hu := f_wall (abs_nonneg y) hh
    have hl := f_wall (abs_nonneg x) (by linarith : 8 < |y| + |x|)
    simp [height, k, hz, h]
    constructor <;> linarith

private lemma height_cont : Continuous (fun q : ℝ × ℝ × ℝ => height q.1 q.2.1 q.2.2) := by
  unfold height f k
  have hn (q : ℝ × ℝ × ℝ) : 2 * |q.2.2| + 2 ≠ 0 := by positivity
  fun_prop

private def dilation (q : base) : ℝ := 1 + 8 / (|q.1.1| + |q.1.2.1| + max 0 (-q.1.2.2))

private lemma dilation_denom (q : base) :
    0 < |q.1.1| + |q.1.2.1| + max 0 (-q.1.2.2) := by
  have h := (show baseOK _ _ _ from q.2).2
  by_cases hx : q.1.1 = 0
  · by_cases hy : q.1.2.1 = 0
    · have hz := h hx hy
      rw [hx, hy, abs_zero, zero_add, zero_add, max_eq_right (by linarith)]
      linarith
    · have hpos := abs_pos.mpr hy
      have hh : 0 ≤ max 0 (-q.1.2.2) := le_max_left _ _
      linarith [abs_nonneg q.1.1]
  · have hpos := abs_pos.mpr hx
    have hh : 0 ≤ max 0 (-q.1.2.2) := le_max_left _ _
    linarith [abs_nonneg q.1.2.1]

private lemma dilation_cont : Continuous dilation := by
  unfold dilation
  have hn (q : base) : |q.1.1| + |q.1.2.1| + max 0 (-q.1.2.2) ≠ 0 :=
    (dilation_denom q).ne'
  fun_prop

private lemma dilation_one (q : base) : 1 ≤ dilation q := by
  unfold dilation
  have := div_pos (show (0:ℝ) < 8 by norm_num) (dilation_denom q)
  linarith

private lemma base_dilate (q : base) (s : ℝ) (hs : 1 ≤ s) :
    baseOK (s*q.1.1) (s*q.1.2.1) q.1.2.2 := by
  have hq : baseOK _ _ _ := q.2
  have hp : 0 < s := by linarith
  constructor
  · intro hz
    have hh := hq.1 hz
    rw [abs_mul, abs_mul, abs_of_pos hp, ← mul_add]
    nlinarith
  · intro hx hy
    exact hq.2 ((mul_eq_zero.mp hx).resolve_left hp.ne')
      ((mul_eq_zero.mp hy).resolve_left hp.ne')

private lemma base_lower (q : base) (t : unitInterval) :
    baseOK (dilation q*q.1.1) (dilation q*q.1.2.1)
      ((1-(t:ℝ))*q.1.2.2 - t) := by
  have hq : baseOK _ _ _ := q.2
  have hd := dilation_one q
  by_cases hz : q.1.2.2 < 0
  · have hz' : (1-(t:ℝ))*q.1.2.2 - t < 0 := by
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [← ht]; linarith
      · have hn := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-(t:ℝ) by linarith [t.2.2]) hz.le
        linarith
    exact ⟨fun he => absurd he hz'.ne, fun _ _ => hz'⟩
  · have hmax : max 0 (-q.1.2.2) = 0 := max_eq_left (by linarith)
    have hp := dilation_denom q
    rw [hmax, add_zero] at hp
    have hh : 8 < |dilation q*q.1.1| + |dilation q*q.1.2.1| := by
      rw [abs_mul, abs_mul, abs_of_pos (show 0 < dilation q by linarith), ← mul_add,
        dilation, hmax, add_zero, add_mul, one_mul, div_mul_cancel₀ _ hp.ne']
      linarith
    refine ⟨fun _ => hh, fun hx hy => ?_⟩
    rw [hx, hy, abs_zero, add_zero] at hh
    norm_num at hh

/-- Dilate the horizontal coordinates before moving down across the diamond,
then contract at a fixed negative vertical coordinate. -/
private lemma base_contractible : ContractibleSpace base := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  let south : base := ⟨(0,0,-1), by norm_num [base, baseOK]⟩
  refine ⟨south, ?_⟩
  let D : C(base, base) :=
    ⟨fun q => ⟨(dilation q*q.1.1,dilation q*q.1.2.1,q.1.2.2),
      base_dilate q (dilation q) (dilation_one q)⟩, by
      apply Continuous.subtype_mk
      have cd := dilation_cont
      fun_prop⟩
  let L : C(base, base) :=
    ⟨fun q => ⟨(dilation q*q.1.1,dilation q*q.1.2.1,-1), by
      simpa [base] using base_lower q 1⟩, by
      apply Continuous.subtype_mk
      have cd := dilation_cont
      fun_prop⟩
  have hd : (ContinuousMap.id base).Homotopic D := by
    let s (t : unitInterval) (q : base) := 1+(t:ℝ)*(dilation q-1)
    have hs (t : unitInterval) (q : base) : 1 ≤ s t q := by
      have := mul_nonneg t.2.1 (sub_nonneg.mpr (dilation_one q))
      unfold s
      linarith
    refine ⟨⟨fun u => ⟨(s u.1 u.2 * u.2.1.1, s u.1 u.2 * u.2.1.2.1, u.2.1.2.2),
      base_dilate u.2 (s u.1 u.2) (hs u.1 u.2)⟩, ?_⟩, ?_, ?_⟩
    · apply Continuous.subtype_mk
      unfold s
      have cd := dilation_cont
      fun_prop
    · intro q
      apply Subtype.ext
      simp [s]
    · intro q
      apply Subtype.ext
      simp [s, D]
  have hl : D.Homotopic L := by
    refine ⟨⟨fun u => ⟨(dilation u.2 * u.2.1.1, dilation u.2 * u.2.1.2.1,
      (1-(u.1:ℝ))*u.2.1.2.2-u.1), base_lower u.2 u.1⟩, ?_⟩, ?_, ?_⟩
    · apply Continuous.subtype_mk
      have cd := dilation_cont
      fun_prop
    · intro q
      apply Subtype.ext
      simp [D]
    · intro q
      apply Subtype.ext
      simp [L]
  have hc : L.Homotopic (ContinuousMap.const _ south) := by
    have hmem (t : unitInterval) (q : base) :
        baseOK ((1-(t:ℝ))*dilation q*q.1.1) ((1-(t:ℝ))*dilation q*q.1.2.1) (-1) := by
      norm_num [baseOK]
    refine ⟨⟨fun u => ⟨((1-(u.1:ℝ))*dilation u.2*u.2.1.1,
      (1-(u.1:ℝ))*dilation u.2*u.2.1.2.1, -1), hmem u.1 u.2⟩, ?_⟩, ?_, ?_⟩
    · apply Continuous.subtype_mk
      have cd := dilation_cont
      fun_prop
    · intro q
      apply Subtype.ext
      simp [L]
    · intro q
      apply Subtype.ext
      simp [south]
  exact hd.trans (hl.trans hc)

private lemma region_fiber (x y z a b t : ℝ) (ha : point x y z a ∈ region)
    (hb : point x y z b ∈ region) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    point x y z ((1-t)*a+t*b) ∈ region := by
  have mix (l a b : ℝ) (ha : l < a) (hb : l < b) : l < (1-t)*a+t*b := by
    rcases eq_or_lt_of_le ht with he | hh
    · rw [← he]; simpa
    · have h1 := mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr ha.le)
      have h2 := mul_pos hh (sub_pos.mpr hb)
      nlinarith
  have mix' (l a b : ℝ) (ha : a < l) (hb : b < l) : (1-t)*a+t*b < l := by
    have hh := mix (-l) (-a) (-b) (by linarith) (by linarith)
    linarith
  exact ⟨fun hx => mix' _ _ _ (ha.1 hx) (hb.1 hx),
    fun hy => mix _ _ _ (ha.2.1 hy) (hb.2.1 hy),
    fun hz => ⟨mix _ _ _ (ha.2.2.1 hz).1 (hb.2.2.1 hz).1,
      mix' _ _ _ (ha.2.2.1 hz).2 (hb.2.2.1 hz).2⟩, ha.2.2.2⟩

/-- Straight-line interpolation in each height fibre deforms the domain
onto a continuous graph over the contractible base. -/
private lemma region_sc : SimplyConnectedSpace region := by
  have : ContractibleSpace base := base_contractible
  have cx : Continuous X := cont_coord 0
  have cy : Continuous Y := cont_coord 1
  have cz : Continuous Z := cont_coord 2
  have ca : Continuous A := cont_coord 3
  let pr : C(region, base) :=
    ⟨fun p => ⟨(X p,Y p,Z p),region_base p.2⟩, by apply Continuous.subtype_mk; fun_prop⟩
  let lift : C(base, region) :=
    ⟨fun q => ⟨_, graph_mem (show baseOK _ _ _ from q.2)⟩, by
      apply Continuous.subtype_mk
      have hc : Continuous (fun q : base =>
          (q.1.1, q.1.2.1, q.1.2.2, height q.1.1 q.1.2.1 q.1.2.2)) :=
        continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.fst.prodMk
          (continuous_subtype_val.snd.snd.prodMk (height_cont.comp continuous_subtype_val)))
      exact cont_point.comp hc⟩
  have hfib (t : unitInterval) (p : region) :
      point (X p) (Y p) (Z p)
        ((1-(t:ℝ))*A p+t*height (X p) (Y p) (Z p)) ∈ region :=
    region_fiber _ _ _ _ _ _
      (point_eta p ▸ p.2) (graph_mem (region_base p.2)) t.2.1 t.2.2
  have hhom : (ContinuousMap.id region).Homotopic (lift.comp pr) := by
    refine ⟨⟨fun u => ⟨_, hfib u.1 u.2⟩, ?_⟩, ?_, ?_⟩
    · apply Continuous.subtype_mk
      have ch : Continuous (fun u : unitInterval × region => height (X u.2) (Y u.2) (Z u.2)) :=
        height_cont.comp (show Continuous (fun u : unitInterval × region =>
          (X u.2, Y u.2, Z u.2)) by fun_prop)
      have hc : Continuous (fun u : unitInterval × region =>
          (X u.2, Y u.2, Z u.2,
            (1-(u.1:ℝ))*A u.2+u.1*height (X u.2) (Y u.2) (Z u.2))) := by fun_prop
      exact cont_point.comp hc
    · intro p
      apply Subtype.ext
      simpa using point_eta (p : E)
    · intro p
      apply Subtype.ext
      simp [pr, lift]
  have hnull := ((id_nullhomotopic base).comp_left pr).comp_right lift
  obtain ⟨b, hb⟩ := hnull
  exact @SimplyConnectedSpace.ofContractible region _ ((contractible_iff_id_nullhomotopic _).mpr
    ⟨b, hhom.trans hb⟩)

private def coord (i : Fin 4) : E →ₗ[ℝ] ℝ :=
  ⟨⟨fun p => p i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def HasPatch (p : E) : Prop :=
  ∃ L : E →ₗ[ℝ] ℝ × ℝ, ∀ᶠ q in 𝓝 p, L q = L p → q ∉ region

private lemma patch_pair {p : E} (l m : E →ₗ[ℝ] ℝ)
    (hp : ∀ᶠ q in 𝓝 p, l q = l p → m q = m p → q ∉ region) : HasPatch p := by
  refine ⟨l.prod m, ?_⟩
  filter_upwards [hp] with q hq he
  exact hq (congrArg Prod.fst he) (congrArg Prod.snd he)

private lemma abs_support (u : ℝ) : ∃ s : ℝ, s*u = |u| ∧ ∀ v : ℝ, s*v ≤ |v| := by
  rcases le_or_gt 0 u with hu | hu
  · exact ⟨1, by simp [abs_of_nonneg hu], fun v => by simpa using le_abs_self v⟩
  · exact ⟨-1, by simp [abs_of_neg hu], fun v => by simpa using neg_le_abs v⟩

private lemma patch_x {p : E} (hx : X p = 0) (ha : 3 - |Y p| ≤ A p) :
    HasPatch p := by
  obtain ⟨s, hs, hbound⟩ := abs_support (Y p)
  apply patch_pair (coord 0) (coord 3 + s • coord 1)
  filter_upwards with q hq he hmem
  change X q = X p at hq
  change A q + s * Y q = A p + s * Y p at he
  have hlt := hmem.1 (hq.trans hx)
  linarith [hbound (Y q)]

private lemma patch_y {p : E} (hy : Y p = 0) (ha : A p ≤ |X p| - 3) :
    HasPatch p := by
  obtain ⟨s, hs, hbound⟩ := abs_support (X p)
  apply patch_pair (coord 1) (coord 3 - s • coord 0)
  filter_upwards with q hq he hmem
  change Y q = Y p at hq
  change A q - s * X q = A p - s * X p at he
  have hlt := hmem.2.1 (hq.trans hy)
  linarith [hbound (X q)]

private lemma abs_locally_linear {i : Fin 4} {p : E} (hp : p i ≠ 0) :
    ∃ s : ℝ, s * p i = |p i| ∧ ∀ᶠ q : E in 𝓝 p, s * q i = |q i| := by
  rcases lt_or_gt_of_ne hp with hn | hn
  · refine ⟨-1, by simp [abs_of_neg hn], ?_⟩
    have hev : ∀ᶠ q : E in 𝓝 p, q i < 0 :=
      (cont_coord i).continuousAt.eventually (gt_mem_nhds hn)
    filter_upwards [hev] with q hq using by simp [abs_of_neg hq]
  · refine ⟨1, by simp [abs_of_pos hn], ?_⟩
    have hev : ∀ᶠ q : E in 𝓝 p, 0 < q i :=
      (cont_coord i).continuousAt.eventually (lt_mem_nhds hn)
    filter_upwards [hev] with q hq using by simp [abs_of_pos hq]

/-- At a corner of a third-wall height bound, the opposing bound
or one of the other walls provides a flat patch. -/
private lemma patch_z {p : E} (hz : Z p = 0)
    (hp : A p ≤ -h (Y p) ∨ h (X p) ≤ A p) : HasPatch p := by
  have cx : Continuous X := cont_coord 0
  have cy : Continuous Y := cont_coord 1
  have ca : Continuous A := cont_coord 3
  have c1 : Continuous (fun q : E => -h (Y q)) := by unfold h; fun_prop
  have c2 : Continuous (fun q : E => h (X q)) := by unfold h; fun_prop
  by_cases hl : A p < -h (Y p)
  · apply patch_pair (coord 2) 0
    filter_upwards [ca.continuousAt.eventually_lt c1.continuousAt hl] with q hh hq _ hm
    exact (not_lt_of_gt hh) (hm.2.2.1 (hq.trans hz)).1
  by_cases hu : h (X p) < A p
  · apply patch_pair (coord 2) 0
    filter_upwards [c2.continuousAt.eventually_lt ca.continuousAt hu] with q hh hq _ hm
    exact (not_lt_of_gt hh) (hm.2.2.1 (hq.trans hz)).2
  rcases hp with hlow | hhigh
  · have he : A p = -h (Y p) := le_antisymm hlow (le_of_not_gt hl)
    by_cases hy : Y p = 0
    · apply patch_y hy
      have hn := le_of_not_gt hu
      simp [hy, h] at he
      unfold h at hn
      linarith
    · obtain ⟨s, hs, hev⟩ := abs_locally_linear (i := 1) (p := p) hy
      apply patch_pair (coord 2) (coord 3 + (5/4*s) • coord 1)
      filter_upwards [hev] with q hq hqz hqa hmem
      have hh := (hmem.2.2.1 (hqz.trans hz)).1
      change A q + (5/4*s)*Y q = A p + (5/4*s)*Y p at hqa
      change s * Y p = |Y p| at hs
      change s * Y q = |Y q| at hq
      unfold h at he hh
      have heq : A q + (5/4)*|Y q| = A p + (5/4)*|Y p| := by
        linear_combination hqa - (5/4)*hq + (5/4)*hs
      linarith
  · have he : A p = h (X p) := le_antisymm (le_of_not_gt hu) hhigh
    by_cases hx : X p = 0
    · apply patch_x hx
      have hn := le_of_not_gt hl
      simp [hx, h] at he
      unfold h at hn
      linarith
    · obtain ⟨s, hs, hev⟩ := abs_locally_linear (i := 0) (p := p) hx
      apply patch_pair (coord 2) (coord 3 - (5/4*s) • coord 0)
      filter_upwards [hev] with q hq hqz hqa hmem
      have hh := (hmem.2.2.1 (hqz.trans hz)).2
      change A q - (5/4*s)*X q = A p - (5/4*s)*X p at hqa
      change s * X p = |X p| at hs
      change s * X q = |X q| at hq
      unfold h at he hh
      have heq : A q - (5/4)*|X q| = A p - (5/4)*|X p| := by
        linear_combination hqa + (5/4)*hq - (5/4)*hs
      linarith

private lemma region_patch {p : E} (hp : p ∉ region) : HasPatch p := by
  by_cases hx : X p = 0 ∧ 3 - |Y p| ≤ A p
  · exact patch_x hx.1 hx.2
  by_cases hy : Y p = 0 ∧ A p ≤ |X p| - 3
  · exact patch_y hy.1 hy.2
  by_cases hz : Z p = 0 ∧ (A p ≤ -h (Y p) ∨ h (X p) ≤ A p)
  · exact patch_z hz.1 hz.2
  have hcut : X p = 0 ∧ Y p = 0 ∧ 0 ≤ Z p := by
    by_contra! hc
    exact hp ⟨fun he => lt_of_not_ge fun ha => hx ⟨he,ha⟩,
      fun he => lt_of_not_ge fun ha => hy ⟨he,ha⟩,
      fun he => ⟨lt_of_not_ge fun ha => hz ⟨he,Or.inl ha⟩,
        lt_of_not_ge fun ha => hz ⟨he,Or.inr ha⟩⟩, hc⟩
  have hpos : 0 < Z p := by
    refine lt_of_le_of_ne hcut.2.2 fun he => hz ⟨he.symm, ?_⟩
    simp only [hcut.1, hcut.2.1, h, abs_zero, mul_zero, zero_sub, neg_neg]
    by_cases h : A p ≤ 5
    · exact Or.inl h
    · exact Or.inr (by linarith)
  apply patch_pair (coord 0) (coord 1)
  have hev : ∀ᶠ q : E in 𝓝 p, 0 < Z q :=
    (cont_coord 2).continuousAt.eventually (lt_mem_nhds hpos)
  filter_upwards [hev] with q hq hqx hqy hm
  exact hq.not_gt (hm.2.2.2 (hqx.trans hcut.1) (hqy.trans hcut.2.1))

private abbrev Weights := Fin 4 → ℝ

private def bary (v : Fin 4 → E) : Weights →ₗ[ℝ] E where
  toFun w := ∑ i, w i • v i
  map_add' u w := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a w := by simp [Pi.smul_apply, mul_smul, Finset.smul_sum]

private def weightSum : Weights →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w i
  map_add' u w := by simp [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' a w := by simp [Pi.smul_apply, Finset.mul_sum]

private lemma simplex_image (v : Fin 4 → E) :
    bary v '' stdSimplex ℝ (Fin 4) = convexHull ℝ (range v) := by
  have he : (bary v : Weights → E) ∘ (fun i : Fin 4 => Pi.single i (1 : ℝ)) = v := by
    funext i
    change ∑ j, (Pi.single i 1 : Weights) j • v j = v i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← range_comp, he]

private lemma face_mem (v : Fin 4 → E) (w : Weights) (hw : w ∈ stdSimplex ℝ (Fin 4))
    {i o : Fin 4} (hi : i ≠ o) (hz : w i = 0) :
    bary v w ∈ convexHull ℝ (v '' {j | j ≠ i}) := by
  let u : Fin 4 → E := fun j => if j = i then v o else v j
  refine mem_convexHull_of_exists_fintype w u hw.1 hw.2 ?_ ?_
  · intro j
    by_cases hj : j = i
    · exact ⟨o, Ne.symm hi, by simp [u, hj]⟩
    · exact ⟨j, hj, by simp [u, hj]⟩
  · change ∑ j, w j • u j = ∑ j, w j • v j
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp [hz]
    · simp [u, hj]

private lemma direction_weights (F : Weights →ₗ[ℝ] ℝ × (ℝ × ℝ)) :
    ∃ d : Weights, F d = 0 ∧ d ≠ 0 := by
  have h1 := F.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (R := ℝ) F.range
  have hcard : Module.finrank ℝ Weights = 4 := by simp
  have h3 : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp [Module.finrank_prod]
  rw [hcard] at h1
  rw [h3] at h2
  have hker : F.ker ≠ ⊥ := by
    intro hz
    rw [Submodule.finrank_eq_zero.mpr hz] at h1
    omega
  obtain ⟨d, hd, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨d, hd, hn⟩

/-- In the closed set of forbidden barycentric points, first maximize the omitted
coordinate and then the sum of squares. A flat patch gives a nonconstant
barycentric line through the maximizer and contradicts one of the two maxima. -/
private lemma region_two_convex : IsTwoConvex region := by
  intro v o _ hfaces p hp
  by_contra hbad
  let K : Set Weights := stdSimplex ℝ (Fin 4) ∩ (bary v) ⁻¹' regionᶜ
  have cv : Continuous (bary v) := (bary v).continuous_of_finiteDimensional
  have hk : IsCompact K :=
    (isCompact_stdSimplex ℝ (Fin 4)).inter_right (region_open.isClosed_compl.preimage cv)
  have hkn : K.Nonempty := by
    rw [← simplex_image] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    exact ⟨w, hw, hbad⟩
  have co : Continuous (fun w : Weights => w o) := continuous_apply o
  obtain ⟨u, hu, hmax⟩ := hk.exists_isMaxOn hkn co.continuousOn
  let M := K ∩ {w | w o = u o}
  have hm : IsCompact M :=
    hk.inter_right (isClosed_eq co continuous_const)
  let Q (w : Weights) : ℝ := ∑ i, (w i)^2
  have cq : Continuous Q := by unfold Q; fun_prop
  obtain ⟨w, hw, hQ⟩ := hm.exists_isMaxOn ⟨u, hu, rfl⟩ cq.continuousOn
  have hwpos (i : Fin 4) (hi : i ≠ o) : 0 < w i := by
    refine lt_of_le_of_ne (hw.1.1.1 i) fun he => hw.1.2 ?_
    exact hfaces i hi (face_mem v w hw.1.1 hi he.symm)
  obtain ⟨L, hpatch⟩ := region_patch hw.1.2
  obtain ⟨d, hd, hdn⟩ := direction_weights (weightSum.prod (L.comp (bary v)))
  have hds : ∑ i, d i = 0 := congrArg Prod.fst hd
  have hdL : L (bary v d) = 0 := congrArg Prod.snd hd
  let line (t : ℝ) : Weights := w + t • d
  have line_coord (t : ℝ) (i : Fin 4) : line t i = w i + t * d i := rfl
  have line_sum (t : ℝ) : ∑ i, line t i = 1 := by
    simp only [line_coord, Finset.sum_add_distrib, ← Finset.mul_sum, hds, mul_zero, add_zero]
    exact hw.1.1.2
  have hlc : Continuous (fun t : ℝ => bary v (line t)) := by
    apply cv.comp
    unfold line
    fun_prop
  have hlineL (t : ℝ) : L (bary v (line t)) = L (bary v w) := by
    simp [line, hdL]
  have hline0 : bary v (line 0) = bary v w := by simp [line]
  have epatch : ∀ᶠ t in 𝓝 (0 : ℝ), bary v (line t) ∉ region := by
    have hca : Tendsto (fun t : ℝ => bary v (line t)) (𝓝 0) (𝓝 (bary v w)) := by
      rw [← hline0]
      exact hlc.continuousAt
    filter_upwards [hca.eventually hpatch] with t ht
    exact ht (hlineL t)
  have epos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, i ≠ o → 0 ≤ line t i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i = o
    · simp [hi]
    · have cc : Continuous (fun t : ℝ => w i + t*d i) := by fun_prop
      have hh : 0 < w i + (0 : ℝ)*d i := by simpa using hwpos i hi
      have hev := cc.continuousAt.eventually (lt_mem_nhds hh)
      filter_upwards [hev] with t ht _
      exact le_of_lt ht
  obtain ⟨lo, up, ⟨hlo, hup⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (epos.and epatch)
  let s := min (-lo) up / 2
  have hs : 0 < s := div_pos (lt_min (by linarith) hup) (by norm_num)
  have hslo : s ≤ -lo/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hsup : s ≤ up/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hp' := hsub (show s ∈ Ioo lo up from ⟨by linarith, by linarith⟩)
  have hn' := hsub (show -s ∈ Ioo lo up from ⟨by linarith, by linarith⟩)
  have enters (t : ℝ) (ht : (∀ i, i ≠ o → 0 ≤ line t i) ∧ bary v (line t) ∉ region)
      (ho : 0 ≤ line t o) : line t ∈ K := by
    refine ⟨⟨fun i => ?_, line_sum t⟩, ht.2⟩
    by_cases hi : i = o
    · simpa [hi] using ho
    · exact ht.1 i hi
  have wo : w o = u o := hw.2
  have hdo : d o = 0 := by
    rcases lt_trichotomy (d o) 0 with hh | hh | hh
    · have hz : 0 < (-s) * d o := mul_pos_of_neg_of_neg (by linarith) hh
      have hnn : 0 ≤ line (-s) o := by
        rw [line_coord]
        linarith [hw.1.1.1 o]
      have hle : line (-s) o ≤ u o := hmax (enters (-s) hn' hnn)
      rw [line_coord] at hle
      linarith
    · exact hh
    · have hz := mul_pos hs hh
      have hnn : 0 ≤ line s o := by
        rw [line_coord]
        linarith [hw.1.1.1 o]
      have hle : line s o ≤ u o := hmax (enters s hp' hnn)
      rw [line_coord] at hle
      linarith
  have both (t : ℝ) (ht : (∀ i, i ≠ o → 0 ≤ line t i) ∧ bary v (line t) ∉ region) :
      line t ∈ M := by
    have he : line t o = w o := by simp [line_coord, hdo]
    exact ⟨enters t ht (he.symm ▸ hw.1.1.1 o), he.trans wo⟩
  have hle₁ : Q (line s) ≤ Q w := hQ (both s hp')
  have hle₂ : Q (line (-s)) ≤ Q w := hQ (both (-s) hn')
  have heq : Q (line s) + Q (line (-s)) =
      2 * Q w + 2 * ∑ i, (s*d i)^2 := by
    simp only [Q, line_coord, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hpos : 0 < ∑ i, (s*d i)^2 := by
    have hex : ∃ i, d i ≠ 0 := by
      by_contra! he
      exact hdn (funext he)
    obtain ⟨i, hi⟩ := hex
    exact Finset.sum_pos' (fun j _ => sq_nonneg (s*d j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero (mul_ne_zero hs.ne' hi)⟩
  linarith

end

end OMA.S_mo_55788

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55788.main) := by
  intro H
  open OMA.S_mo_55788 in
  exact circle_in_section
    (H 4 region region_open region_sc region_two_convex plane
      ⟨circlePoint 1, (circlePoint_mem 1).2⟩ plane_dim (circlePoint 1) (circlePoint_mem 1))
