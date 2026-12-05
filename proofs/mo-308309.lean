import OMAStatements.S_mo_308309

open Set MeasureTheory Topology OMA.S_mo_308309
open scoped ENNReal

private noncomputable def center (n : ℕ) : ℝ := (Denumerable.ofNat ℚ n : ℚ)

private noncomputable def radius (n : ℕ) : ℝ := (1 / 8) * (1 / 2) ^ n

-- This relatively dense open set has measure at most one half.
private noncomputable def U : Set ℝ :=
  Ioo 0 1 ∩ ⋃ n : ℕ, Metric.ball (center n) (radius n)

private theorem U_open : IsOpen U := isOpen_Ioo.inter (isOpen_iUnion fun _ => Metric.isOpen_ball)

private theorem U_subset : U ⊆ Ioo 0 1 := inter_subset_left

private theorem U_meets {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    ∃ t ∈ U, a < t ∧ t < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn hab
  have hq : ∃ n, center n = (q : ℝ) :=
    ⟨@Encodable.encode ℚ Rat.instDenumerable.toEncodable q, congrArg (fun r : ℚ => (r : ℝ)) (Denumerable.ofNat_encode q)⟩
  obtain ⟨n, hn⟩ := hq
  refine ⟨q, ⟨⟨ha.trans_lt haq, hqb.trans_le hb⟩, mem_iUnion.2 ⟨n, ?_⟩⟩, haq, hqb⟩
  rw [← hn]
  exact Metric.mem_ball_self (by unfold radius; positivity)

private theorem volume_U : volume U ≤ ENNReal.ofReal (1 / 2) := by
  have hs : Summable (fun n => ((1 : ℝ) / 2) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have he (n : ℕ) : 2 * radius n = (1 / 4) * ((1 : ℝ) / 2) ^ n := by
    unfold radius
    ring
  calc
    volume U ≤ volume (⋃ n : ℕ, Metric.ball (center n) (radius n)) :=
      measure_mono inter_subset_right
    _ ≤ ∑' n, volume (Metric.ball (center n) (radius n)) := measure_iUnion_le _
    _ = ENNReal.ofReal (1 / 2) := by
      simp_rw [Real.volume_ball, he]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (hs.mul_left _),
        tsum_mul_left, tsum_geometric_two]
      norm_num

private abbrev component (c : ℝ) := connectedComponentIn U c

private noncomputable def componentMiddle (c : ℝ) : ℝ := (sInf (component c) + sSup (component c)) / 2

private noncomputable def low : Set ℝ := ⋃ c : U, component c ∩ Iio (componentMiddle c)

private noncomputable def high : Set ℝ := ⋃ c : U, component c ∩ Ioi (componentMiddle c)

private theorem low_open : IsOpen low :=
  isOpen_iUnion fun _ => U_open.connectedComponentIn.inter isOpen_Iio

private theorem high_open : IsOpen high :=
  isOpen_iUnion fun _ => U_open.connectedComponentIn.inter isOpen_Ioi

private theorem low_high_disjoint : Disjoint low high := by
  apply Set.disjoint_left.mpr
  intro z hl hh
  obtain ⟨c, hzc, hzl⟩ := mem_iUnion.mp hl
  obtain ⟨d, hzd, hzh⟩ := mem_iUnion.mp hh
  have he : component (c : ℝ) = component (d : ℝ) :=
    (connectedComponentIn_eq hzc).trans (connectedComponentIn_eq hzd).symm
  have hm : componentMiddle (c : ℝ) = componentMiddle (d : ℝ) := by unfold componentMiddle; rw [he]
  have hlt : z < componentMiddle (c : ℝ) := hzl
  have hgt : componentMiddle (d : ℝ) < z := hzh
  rw [hm] at hlt
  exact hlt.not_gt hgt

private theorem component_levels {c : ℝ} (hc : c ∈ U) :
    (∃ l ∈ component c, l ∈ low) ∧ (∃ r ∈ component c, r ∈ high) := by
  have hmem : c ∈ component c := mem_connectedComponentIn hc
  have ho : IsOpen (component c) := U_open.connectedComponentIn
  have hsub : component c ⊆ Ioo 0 1 := (connectedComponentIn_subset U c).trans U_subset
  have hbelow : BddBelow (component c) := ⟨0, fun x hx => (hsub hx).1.le⟩
  have habove : BddAbove (component c) := ⟨1, fun x hx => (hsub hx).2.le⟩
  obtain ⟨e, he, heb⟩ := Metric.isOpen_iff.mp ho c hmem
  have hright : c + e / 2 ∈ component c := heb (by
    rw [Metric.mem_ball, Real.dist_eq, show c + e / 2 - c = e / 2 by ring, abs_of_pos]
    · linarith
    · positivity)
  have hlt : sInf (component c) < sSup (component c) :=
    (csInf_le hbelow hmem).trans_lt
      ((show c < c + e / 2 by linarith).trans_le (le_csSup habove hright))
  obtain ⟨l, hl, hlm⟩ := exists_lt_of_csInf_lt ⟨c, hmem⟩
    (show sInf (component c) < componentMiddle c by unfold componentMiddle; linarith)
  obtain ⟨t, ht, htm⟩ := exists_lt_of_lt_csSup ⟨c, hmem⟩
    (show componentMiddle c < sSup (component c) by unfold componentMiddle; linarith)
  exact ⟨⟨l, hl, mem_iUnion.2 ⟨⟨c, hc⟩, hl, hlm⟩⟩,
    ⟨t, ht, mem_iUnion.2 ⟨⟨c, hc⟩, ht, htm⟩⟩⟩

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

@[simp] private theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] private theorem point_one (x y : ℝ) : point x y 1 = y := rfl

private theorem point_coords (z : Plane) : point (z 0) (z 1) = z := by
  ext i
  fin_cases i <;> rfl

private theorem continuous_coord (i : Fin 2) : Continuous (fun z : Plane => z i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

private theorem continuous_point (x : ℝ) : Continuous (point x) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_id

-- Each vertical fiber is an interval or a singleton, so the closed set is connected.
private noncomputable def K : Set Plane :=
  {z | z 0 ∈ Icc 0 1 ∧ z 1 ∈ Icc 0 1 ∧ (z 0 ∈ low → z 1 = 0) ∧ (z 0 ∈ high → z 1 = 1)}

private theorem K_closed : IsClosed K := by
  have c₀ : Continuous (fun z : Plane => z 0) := continuous_coord 0
  have c₁ : Continuous (fun z : Plane => z 1) := continuous_coord 1
  have hl : IsClosed {z : Plane | z 0 ∈ low → z 1 = 0} := by
    convert ((low_open.preimage c₀).isClosed_compl).union
      (isClosed_eq c₁ (continuous_const (y := (0 : ℝ)))) using 1
    ext z
    exact imp_iff_not_or
  have hh : IsClosed {z : Plane | z 0 ∈ high → z 1 = 1} := by
    convert ((high_open.preimage c₀).isClosed_compl).union
      (isClosed_eq c₁ (continuous_const (y := (1 : ℝ)))) using 1
    ext z
    exact imp_iff_not_or
  exact (isClosed_Icc.preimage c₀).inter
    ((isClosed_Icc.preimage c₁).inter (hl.inter hh))

private theorem K_compact : IsCompact K := by
  have hc : IsCompact (WithLp.toLp 2 '' (Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) 1))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ))
  refine hc.of_isClosed_subset K_closed ?_
  intro z hz
  refine ⟨z.ofLp, ?_, WithLp.toLp_ofLp 2 z⟩
  intro i _
  fin_cases i
  · exact hz.1
  · exact hz.2.1

private noncomputable def fiber (x : ℝ) : Set ℝ := by
  classical
  exact if x ∈ low then {0} else if x ∈ high then {1} else Icc 0 1

private theorem fiber_connected (x : ℝ) : IsConnected (fiber x) := by
  unfold fiber
  split_ifs
  · exact isConnected_singleton
  · exact isConnected_singleton
  · exact isConnected_Icc zero_le_one

private theorem point_mem_iff {x y : ℝ} (hx : x ∈ Icc 0 1) :
    point x y ∈ K ↔ y ∈ fiber x := by
  by_cases hl : x ∈ low
  · have hh : x ∉ high := fun h => Set.disjoint_left.mp low_high_disjoint hl h
    simp [K, fiber, hx.1, hx.2, hl, hh]
    rintro rfl
    norm_num
  · by_cases hh : x ∈ high
    · simp [K, fiber, hx.1, hx.2, hl, hh]
      rintro rfl
      norm_num
    · simp [K, fiber, hx.1, hx.2, hl, hh]

private theorem K_connected : IsConnected K := by
  let p : K → Icc (0 : ℝ) 1 := fun z => ⟨z.val 0, z.property.1⟩
  have hp : Continuous p :=
    ((continuous_coord 0).comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective p := by
    intro x
    obtain ⟨y, hy⟩ := (fiber_connected x).1
    exact ⟨⟨point x y, (point_mem_iff x.property).2 hy⟩, Subtype.ext rfl⟩
  have hfib (x : Icc (0 : ℝ) 1) : IsConnected (p ⁻¹' {x}) := by
    let f : fiber (x : ℝ) → K := fun y =>
      ⟨point (x : ℝ) (y : ℝ), (point_mem_iff x.property).2 y.property⟩
    have hf : Continuous f :=
      ((continuous_point x).comp continuous_subtype_val).subtype_mk _
    have hr : range f = p ⁻¹' {x} := by
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        exact Subtype.ext rfl
      · intro hz
        have h₀ : (z : Plane) 0 = (x : ℝ) :=
          congrArg Subtype.val (mem_singleton_iff.mp hz)
        have he : point (x : ℝ) ((z : Plane) 1) = (z : Plane) :=
          h₀ ▸ point_coords (z : Plane)
        have hy : (z : Plane) 1 ∈ fiber (x : ℝ) :=
          (point_mem_iff x.property).1 (he.symm ▸ z.property)
        exact ⟨⟨_, hy⟩, Subtype.ext he⟩
    rw [← hr]
    let := isConnected_iff_connectedSpace.mp (fiber_connected x)
    exact isConnected_range hf
  let : CompactSpace K := isCompact_iff_compactSpace.mp K_compact
  let : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc zero_le_one)
  have hc := (IsQuotientMap.of_surjective_continuous hsurj hp).isCoinducing
    |>.isConnected_preimage_of_isClosed hfib isClosed_univ isConnected_univ
  apply isConnected_iff_connectedSpace.mpr
  apply connectedSpace_iff_univ.mpr
  simpa only [preimage_univ] using hc

private noncomputable def outside : Measure ℝ := volume.restrict Uᶜ

private noncomputable def mass (x : ℝ) : ℝ := (outside (Ioc 0 x)).toReal

private theorem outside_apply (a b : ℝ) : outside (Ioc a b) = volume (Ioc a b \ U) := by
  rw [outside, Measure.restrict_apply measurableSet_Ioc]
  rfl

private theorem outside_finite (a b : ℝ) : outside (Ioc a b) ≠ ∞ := by
  rw [outside_apply]
  exact ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (measure_mono sdiff_subset)

private theorem mass_diff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    mass b - mass a = (outside (Ioc a b)).toReal := by
  have h : outside (Ioc 0 b) = outside (Ioc 0 a) + outside (Ioc a b) := by
    rw [← Ioc_union_Ioc_eq_Ioc ha hab,
      measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (outside_finite 0 a) (outside_finite a b)] at hr
  unfold mass
  linarith

private theorem mass_dist {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |mass b - mass a| ≤ dist b a := by
  suffices hor : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → |mass y - mass x| ≤ dist y x by
    rcases le_total a b with h | h
    · exact hor ha h
    · rw [abs_sub_comm, dist_comm]
      exact hor hb h
  intro x y hx hxy
  rw [mass_diff hx hxy, abs_of_nonneg ENNReal.toReal_nonneg, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr hxy)]
  have hm := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := y - x))
    (show outside (Ioc x y) ≤ ENNReal.ofReal (y - x) by
      rw [outside_apply, ← Real.volume_Ioc]
      exact measure_mono sdiff_subset)
  simpa [ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] using hm

private theorem mass_ends : mass 0 = 0 ∧ (1 / 2 : ℝ) ≤ mass 1 := by
  refine ⟨by simp [mass], ?_⟩
  have hu : volume (Ioc (0 : ℝ) 1 ∩ U) ≤ ENNReal.ofReal (1 / 2) :=
    (measure_mono inter_subset_right).trans volume_U
  have hf : volume (Ioc (0 : ℝ) 1 ∩ U) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hs := measure_inter_add_sdiff (μ := volume) (Ioc (0 : ℝ) 1) U_open.measurableSet
  have hr := congrArg ENNReal.toReal hs
  rw [← outside_apply, ENNReal.toReal_add hf (outside_finite 0 1), Real.volume_Ioc] at hr
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  norm_num at hr hb
  unfold mass
  linarith

private theorem component_between {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hn : outside (Ioc a b) ≠ 0) : ∃ c ∈ U, component c ⊆ Icc a b := by
  rw [outside_apply] at hn
  have hne : (Ioc a b \ U).Nonempty := by
    rcases eq_empty_or_nonempty (Ioc a b \ U) with he | he
    · exact (hn (by rw [he, measure_empty])).elim
    · exact he
  rcases hne.exists_eq_singleton_or_nontrivial with ⟨z, hz⟩ | hnt
  · exact (hn (by rw [hz, Real.volume_singleton])).elim
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  suffices hpair : ∀ {x y : ℝ}, x ∈ Ioc a b \ U → y ∈ Ioc a b \ U → x < y →
      ∃ c ∈ U, component c ⊆ Icc a b by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hpair hx hy h
    · exact hpair hy hx h
  intro x y hx hy hxy
  obtain ⟨c, hc, hxc, hcy⟩ := U_meets (ha.trans hx.1.1.le) (hy.1.2.trans hb) hxy
  have hcc : c ∈ component c := mem_connectedComponentIn hc
  have horder : OrdConnected (component c) :=
    isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn
  refine ⟨c, hc, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra! hta
    have hxx : x ∈ component c := horder.out ht hcc ⟨hta.le.trans hx.1.1.le, hxc.le⟩
    exact hx.2 (connectedComponentIn_subset U c hxx)
  · by_contra! hbt
    have hyy : y ∈ component c := horder.out hcc ht ⟨hcy.le, hy.1.2.trans hbt.le⟩
    exact hy.2 (connectedComponentIn_subset U c hyy)

-- Crossing any full component of U requires both heights 0 and 1.
private theorem mass_constant {C : Set Plane} (hC : C ⊆ K) (hcon : IsConnected C)
    (hd : Metric.diam C < (1 / 2 : ℝ)) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) :
    mass (x 0) = mass (y 0) := by
  suffices h : ∀ {u v : Plane}, u ∈ C → v ∈ C → u 0 ≤ v 0 → mass (u 0) = mass (v 0) by
    rcases le_total (x 0) (y 0) with hxy | hyx
    · exact h hx hy hxy
    · exact (h hy hx hyx).symm
  intro u v hu hv huv
  have h₀ := mass_diff (hC hu).1.1 huv
  by_contra hne
  have hn : outside (Ioc (u 0) (v 0)) ≠ 0 := by
    intro hz
    rw [hz, ENNReal.toReal_zero] at h₀
    exact hne (by linarith)
  obtain ⟨c, hc, hcomp⟩ := component_between (hC hu).1.1 (hC hv).1.2 hn
  obtain ⟨⟨l, hl, hlow⟩, r, hr, hhigh⟩ := component_levels hc
  let project : Plane → ℝ := fun z => z 0
  have hp : OrdConnected (project '' C) :=
    isPreconnected_iff_ordConnected.mp
      ((hcon.image project (continuous_coord 0).continuousOn).2)
  obtain ⟨zl, hzl, hzl'⟩ := hp.out (mem_image_of_mem project hu)
    (mem_image_of_mem project hv) (hcomp hl)
  obtain ⟨zr, hzr, hzr'⟩ := hp.out (mem_image_of_mem project hu)
    (mem_image_of_mem project hv) (hcomp hr)
  change zl 0 = l at hzl'
  change zr 0 = r at hzr'
  have hl₀ : zl 1 = 0 := (hC hzl).2.2.1 (by rwa [hzl'])
  have hr₁ : zr 1 = 1 := (hC hzr).2.2.2 (by rwa [hzr'])
  have hdist := PiLp.dist_apply_le zl zr (1 : Fin 2)
  have hle := Metric.dist_le_diam_of_mem (K_compact.isBounded.subset hC) hzl hzr
  rw [hl₀, hr₁, Real.dist_eq] at hdist
  norm_num at hdist
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_308309.main := by
  intro universal
  have hchain := universal 2 K K_connected K_compact
  obtain ⟨a, ha⟩ := (fiber_connected 0).1
  obtain ⟨b, hb⟩ := (fiber_connected 1).1
  have hx : point 0 a ∈ K := (point_mem_iff ⟨le_rfl, zero_le_one⟩).2 ha
  have hy : point 1 b ∈ K := (point_mem_iff ⟨zero_le_one, le_rfl⟩).2 hb
  obtain ⟨n, C, hC, hxC, hyC, hsum⟩ := hchain _ hx _ hy (1 / 2) (by norm_num)
  classical
  let p : ℕ → Plane := fun i => if hi : i ≤ n then (hC i hi).2.1.1.choose else point 0 a
  have hp (i : ℕ) (hi : i ≤ n) : p i ∈ C i := by
    simp only [p, dif_pos hi]
    exact (hC i hi).2.1.1.choose_spec
  let v : ℕ → ℝ := fun i => mass (p i 0)
  have hconst (i : ℕ) (hi : i ≤ n) {z : Plane} (hz : z ∈ C i) : mass (z 0) = v i :=
    mass_constant (hC i hi).1 (hC i hi).2.1 (hC i hi).2.2 hz (hp i hi)
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) : v (i + 1) - v i ≤ gap (C i) (C (i + 1)) := by
    have hlt := Finset.mem_range.mp hi
    have hi' : i + 1 ≤ n := hlt
    unfold gap
    apply le_csInf
    · exact ⟨_, p i, hp i hlt.le, p (i + 1), hp (i + 1) hi', rfl⟩
    · rintro d ⟨u, hu, w, hw, rfl⟩
      rw [← hconst i hlt.le hu, ← hconst (i + 1) hi' hw]
      calc
        mass (w 0) - mass (u 0) ≤ |mass (w 0) - mass (u 0)| := le_abs_self _
        _ ≤ dist (w 0) (u 0) := mass_dist ((hC i hlt.le).1 hu).1.1 ((hC (i + 1) hi').1 hw).1.1
        _ ≤ dist u w := by
          rw [dist_comm u w]
          exact PiLp.dist_apply_le w u 0
  have hbound := Finset.sum_le_sum hstep
  rw [Finset.sum_range_sub] at hbound
  have hstart : v 0 = 0 := by rw [← hconst 0 (Nat.zero_le _) hxC, point_zero, mass_ends.1]
  have hend : (1 / 2 : ℝ) ≤ v n := by rw [← hconst n le_rfl hyC, point_zero]; exact mass_ends.2
  linarith
