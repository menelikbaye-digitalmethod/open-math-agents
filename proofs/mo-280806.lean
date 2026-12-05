import OMAStatements.S_mo_280806

open Set Topology CategoryTheory AlgebraicTopology Limits
open scoped Simplicial

namespace ReebCounterexample

universe u

private def upMap {X : Type} [TopologicalSpace X] : C(X, ULift.{u} X) :=
  ⟨ULift.up, continuous_uliftUp⟩

private def downMap {X : Type} [TopologicalSpace X] : C(ULift.{u} X, X) :=
  ⟨ULift.down, continuous_uliftDown⟩

private abbrev liftTop := TopCat.uliftFunctor.{u, 0}

open OMA.S_mo_280806

abbrev T := AddCircle (1 : ℝ)
private abbrev cover : ℝ → T := (↑)

private def fold (t : ℝ) : ℝ := min t (1-t)

private noncomputable def height : C(T, ℝ) :=
  ⟨AddCircle.liftIco (1 : ℝ) 0 fold,
    AddCircle.liftIco_zero_continuous (by norm_num [fold])
      ((continuous_id.min (continuous_const.sub continuous_id)).continuousOn)⟩

private theorem height_coe {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    height (cover t) = fold t := by
  exact AddCircle.liftIco_zero_coe_apply (f := fold) ht

private theorem represent (z : T) : ∃ t ∈ Ico (0 : ℝ) 1, cover t = z := by
  let t := AddCircle.equivIco (1 : ℝ) 0 z
  exact ⟨t, by simpa using t.property, AddCircle.coe_equivIco⟩

private theorem height_nonneg (z : T) : 0 ≤ height z := by
  obtain ⟨t, ht, rfl⟩ := represent z
  rw [height_coe ht]
  exact le_min ht.1 (by linarith [ht.2])

private theorem height_zero_iff (z : T) : height z = 0 ↔ z = 0 := by
  obtain ⟨t, ht, rfl⟩ := represent z
  rw [height_coe ht, AddCircle.coe_eq_zero_iff_of_mem_Ico ht]
  rcases ht.1.eq_or_lt with rfl | h
  · norm_num [fold]
  · have hp : 0 < fold t := lt_min h (by linarith [ht.2])
    simp [hp.ne', h.ne']

private def Wset : Set (T × ℝ) :=
  {z | z.2 ∈ Icc (-1 : ℝ) 1 ∧ (z.1 ≠ 0 → z.2 = Real.sin (Real.pi / height z.1))}

private abbrev W := Wset

private noncomputable def q : C(W, T) := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩

private noncomputable def fW : C(W, ℝ) := height.comp q

private theorem Wset_closed : IsClosed Wset := by
  have hc : ContinuousOn (fun z : T × ℝ ↦ Real.sin (Real.pi / height z.1))
      {z | z.1 ≠ 0} :=
    Real.continuous_sin.comp_continuousOn
      (continuousOn_const.div ((height.continuous.comp continuous_fst).continuousOn)
        (fun z hz ↦ fun h ↦ hz ((height_zero_iff z.1).mp h)))
  have ho : IsOpen ({z | (z : T × ℝ).1 ≠ 0}) :=
    (isClosed_singleton.preimage continuous_fst).isOpen_compl
  have ho' : IsOpen {z | (z : T × ℝ).1 ≠ 0 ∧ z.2 ≠ Real.sin (Real.pi / height z.1)} := by
    have hdiff := (continuous_snd.continuousOn.sub hc).isOpen_inter_preimage ho
      (isClosed_singleton (x := (0 : ℝ))).isOpen_compl
    convert hdiff using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff,
      Pi.sub_apply, sub_eq_zero]
  have hstrip : IsClosed (Prod.snd ⁻¹' Icc (-1 : ℝ) 1 : Set (T × ℝ)) :=
    isClosed_Icc.preimage continuous_snd
  convert hstrip.inter ho'.isClosed_compl using 1
  ext z
  simp [Wset]

private theorem W_compact : CompactSpace W := by
  apply isCompact_iff_compactSpace.mp
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset Wset_closed
    (fun z hz ↦ ⟨mem_univ _, hz.1⟩)

private noncomputable def seam (t : Icc (-1 : ℝ) 1) : W :=
  ⟨(0, t), t.property, by simp⟩

private theorem continuous_seam : Continuous seam :=
  (continuous_const.prodMk continuous_subtype_val).subtype_mk _

private noncomputable def graphPoint (z : T) : W :=
  ⟨(z, Real.sin (Real.pi / height z)), ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, fun _ ↦ rfl⟩

private theorem q_surjective : Function.Surjective q :=
  fun z ↦ ⟨graphPoint z, rfl⟩

private theorem q_quotient : IsQuotientMap q := by
  let _ := W_compact
  exact (q.continuous.isClosedMap).isQuotientMap q.continuous q_surjective

private theorem level_finite (h : ℝ) : ({ z | height z = h }).Finite := by
  refine (Set.finite_singleton (cover h) |>.insert (cover (1-h))).subset ?_
  intro z hz
  obtain ⟨t, ht, rfl⟩ := represent z
  change height (cover t) = h at hz
  rw [height_coe ht] at hz
  rcases min_choice t (1-t) with he | he
  · rw [fold, he] at hz
    simp [hz]
  · rw [fold, he] at hz
    have : t = 1-h := by linarith
    simp [this]

private theorem q_fiber_preconnected (z : T) : IsPreconnected (q ⁻¹' {z}) := by
  by_cases hz : z = 0
  · subst z
    have he : q ⁻¹' ({0} : Set T) = seam '' univ := by
      ext x
      constructor
      · intro hx
        refine ⟨⟨x.val.2, x.property.1⟩, mem_univ _, ?_⟩
        apply Subtype.ext
        exact Prod.ext (show 0 = x.val.1 from hx.symm) rfl
      · rintro ⟨a, -, rfl⟩
        rfl
    rw [he]
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_univ.image _ continuous_seam.continuousOn
  · apply Set.Subsingleton.isPreconnected
    intro x hx y hy
    have ex : x.val.1 = z := hx
    have ey : y.val.1 = z := hy
    apply Subtype.ext
    exact Prod.ext (ex.trans ey.symm) (by
      rw [x.property.2 (ex ▸ hz), y.property.2 (ey ▸ hz), ex, ey])

private theorem contour_iff (x y : W) : (contour fW).r x y ↔ q x = q y := by
  change y ∈ connectedComponentIn (fW ⁻¹' {fW x}) x ↔ _
  constructor
  · intro hy
    let A := connectedComponentIn (fW ⁻¹' {fW x}) x
    have hpre : IsPreconnected (q '' A) :=
      isPreconnected_connectedComponentIn.image _ q.continuous.continuousOn
    have hf : (q '' A).Finite := (level_finite (fW x)).subset (by
      rintro _ ⟨w, hw, rfl⟩
      exact connectedComponentIn_subset (fW ⁻¹' {fW x}) x hw)
    by_contra hn
    exact (hpre.infinite_of_nontrivial
      ⟨q x, mem_image_of_mem _ (mem_connectedComponentIn rfl), q y, mem_image_of_mem _ hy, hn⟩) hf
  · intro h
    apply (q_fiber_preconnected (q x)).subset_connectedComponentIn (show x ∈ q ⁻¹' {q x} from rfl) ?_
    · exact h.symm
    · intro y hy
      exact congrArg height (show q y = q x from hy)

private noncomputable def fUp : C(ULift.{u} W, ℝ) := fW.comp downMap

private noncomputable def qUp : C(ULift.{u} W, ULift.{u} T) :=
  upMap.comp (q.comp downMap)

private theorem qUp_quotient : IsQuotientMap qUp.{u} :=
  (Homeomorph.ulift.symm.isQuotientMap.comp q_quotient).comp
    Homeomorph.ulift.isQuotientMap

private theorem contour_up (x y : ULift.{u} W) :
    (contour fUp).r x y ↔ (contour fW).r x.down y.down := by
  let e : ULift.{u} W ≃ₜ W := Homeomorph.ulift
  let U : Set (ULift.{u} W) := fUp ⁻¹' {fUp x}
  let V : Set W := fW ⁻¹' {fW x.down}
  have he : e '' U = V := by
    ext w
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hw
      exact ⟨⟨w⟩, hw, rfl⟩
  have hc := e.image_connectedComponentIn (show x ∈ U from rfl)
  rw [he] at hc
  change e '' connectedComponentIn U x = connectedComponentIn V x.down at hc
  change y ∈ connectedComponentIn U x ↔ y.down ∈ connectedComponentIn V x.down
  rw [← hc]
  constructor
  · exact fun hy ↦ ⟨y, hy, rfl⟩
  · rintro ⟨a, ha, hea⟩
    exact (e.injective hea) ▸ ha

private theorem contour_up_iff (x y : ULift.{u} W) :
    (contour fUp).r x y ↔ qUp x = qUp y :=
  (contour_up x y).trans ((contour_iff x.down y.down).trans ULift.up_inj.symm)

private noncomputable def reebCircle : Reeb fUp.{u} ≃ₜ ULift.{u} T := by
  let toCircle : Reeb fUp.{u} → ULift.{u} T :=
    Quotient.lift qUp fun x y h ↦ (contour_up_iff x y).mp h
  have hinj : Function.Injective toCircle := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro x y he
    exact Quotient.sound ((contour_up_iff x y).mpr he)
  have hsurj : Function.Surjective toCircle := by
    intro z
    obtain ⟨x, hx⟩ := qUp_quotient.surjective z
    exact ⟨@Quotient.mk' _ (contour fUp) x, hx⟩
  let e := Equiv.ofBijective toCircle ⟨hinj, hsurj⟩
  refine ⟨e, isQuotientMap_quotient_mk'.continuous_iff.mpr qUp.continuous, ?_⟩
  apply qUp_quotient.continuous_iff.mpr
  change Continuous (e.symm ∘ ⇑qUp)
  have he : e.symm ∘ ⇑qUp = @Quotient.mk' _ (contour fUp) := by
    funext x
    exact e.symm_apply_apply (@Quotient.mk' _ (contour fUp) x)
  rw [he]
  exact continuous_quot_mk

private theorem oscillation (d : ℝ) (hd : 0 < d) (neg : Bool) :
    ∃ t ∈ Ioo (0 : ℝ) d, Real.sin (Real.pi / t) = if neg then -1 else 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d : ℝ)
  have hnpos : 0 < (n : ℝ) := (by positivity : 0 < 1 / d).trans hn
  have hone : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by exact_mod_cast hnpos)
  let a : ℝ := if neg then -(1/2) else 1/2
  have ha : -(1/2 : ℝ) ≤ a := by cases neg <;> norm_num [a]
  let b : ℝ := 2*n + a
  have hb : 1/d < b := by dsimp [b]; linarith
  have hbpos : 0 < b := (by positivity : 0 < 1/d).trans hb
  refine ⟨1/b, ⟨by positivity, ?_⟩, ?_⟩
  · exact (div_lt_iff₀ hbpos).2 ((div_lt_iff₀ hd).1 hb |>.trans_eq (mul_comm _ _))
  have hs : Real.pi / (1 / b) = a * Real.pi + n * (2 * Real.pi) := by
    field_simp
    dsimp [b]
    ring
  rw [hs, Real.sin_add_nat_mul_two_pi]
  cases neg
  · change Real.sin ((1 / 2) * Real.pi) = 1
    rw [show (1 / 2) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · change Real.sin ((-(1 / 2)) * Real.pi) = -1
    rw [show (-(1 / 2)) * Real.pi = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two]

private theorem height_positive_of_ne (z : T) (hz : z ≠ 0) : 0 < height z :=
  (height_nonneg z).lt_of_ne (fun he ↦ hz ((height_zero_iff z).mp he.symm))

-- A locally connected domain cannot map across the seam. In a small
-- connected neighborhood the vertical coordinate misses one extreme,
-- but the intermediate value theorem for height forces that extreme.
private theorem no_crossing {A : Type} [TopologicalSpace A] [LocallyConnectedSpace A]
    [PreconnectedSpace A] (g : C(A, W)) :
    (∀ a, q (g a) = 0) ∨ (∀ a, q (g a) ≠ 0) := by
  let V : Set A := {a | q (g a) = 0}
  have cl : IsClosed V := isClosed_singleton.preimage (q.continuous.comp g.continuous)
  have op : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    let neg : Bool := if (g a).val.2 = 1 then true else false
    let s : ℝ := if neg then -1 else 1
    let U : Set A := {b | (g b).val.2 ≠ s}
    have hU : IsOpen U := (isClosed_singleton.preimage
      (continuous_snd.comp (continuous_subtype_val.comp g.continuous))).isOpen_compl
    have haU : a ∈ U := by
      change (g a).val.2 ≠ s
      by_cases he : (g a).val.2 = 1 <;> norm_num [s, neg, he]
    apply Filter.mem_of_superset (connectedComponentIn_mem_nhds (hU.mem_nhds haU))
    intro b hb
    by_contra hn
    have hn' : q (g b) ≠ 0 := hn
    let f := fW.comp g
    obtain ⟨t, ht, he⟩ := oscillation (f b) (height_positive_of_ne _ hn') neg
    let K := connectedComponentIn U a
    have pre : _root_.IsPreconnected (f '' K) :=
      isPreconnected_connectedComponentIn.image _ f.continuous.continuousOn
    have fa : f a = 0 := (height_zero_iff _).2 ha
    have hm : t ∈ f '' K := pre.ordConnected.out
      (mem_image_of_mem f (mem_connectedComponentIn haU)) (mem_image_of_mem f hb)
      (show t ∈ Icc (f a) (f b) from ⟨fa.symm ▸ ht.1.le, ht.2.le⟩)
    obtain ⟨c, hc, hct⟩ := hm
    have hn'' : q (g c) ≠ 0 := fun h0 ↦ ht.1.ne' ((height_zero_iff _).mpr h0 ▸ hct.symm)
    have hcs : (g c).val.2 = s := ((g c).property.2 hn'').trans (by
      change Real.sin (Real.pi / f c) = s
      rw [hct]
      exact he)
    exact (connectedComponentIn_subset U a hc : c ∈ U) hcs
  rcases isClopen_iff.mp ⟨cl, op⟩ with hv | hv
  · right
    intro a ha
    have : a ∈ V := ha
    simp [hv] at this
  · left
    intro a
    show a ∈ V
    rw [hv]
    trivial

private abbrev Vertical := Icc (-1 : ℝ) 1
private abbrev Interior := Ioo (0 : ℝ) 1
private abbrev Split := Vertical ⊕ Interior

private theorem not_period (t : Interior) : cover t.val ≠ 0 :=
  fun he ↦ t.property.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico
    (Ioo_subset_Ico_self t.property)).mp he)

private noncomputable def interiorPoint (t : Interior) : W := graphPoint (cover t.val)

private theorem interior_cont : Continuous interiorPoint := by
  refine ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val).prodMk ?_ |>.subtype_mk _
  refine Real.continuous_sin.comp (continuous_const.div ?_ ?_)
  · exact height.continuous.comp ((AddCircle.continuous_mk' _).comp continuous_subtype_val)
  · exact fun t ↦ fun he ↦ not_period t ((height_zero_iff _).mp he)

private noncomputable def splitMap : C(Split, W) :=
  ⟨Sum.elim seam interiorPoint, continuous_sumElim.mpr ⟨continuous_seam, interior_cont⟩⟩

private theorem split_injective : Function.Injective splitMap := by
  rintro (a | a) (b | b) hab
  · simp only [Sum.inl.injEq]
    exact Subtype.ext (congrArg (fun x : W ↦ x.val.2) hab)
  · exact (not_period b (congrArg q hab).symm).elim
  · exact (not_period a (congrArg q hab)).elim
  · simp only [Sum.inr.injEq]
    exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
      (by simpa using Ioo_subset_Ico_self a.property)
      (by simpa using Ioo_subset_Ico_self b.property)).mp (congrArg q hab))

private theorem split_factor {A : Type} [TopologicalSpace A] [LocallyConnectedSpace A]
    [PreconnectedSpace A] (g : C(A, W)) :
    ∃ k : C(A, Split), splitMap.comp k = g := by
  rcases no_crossing g with hz | hn
  · let h : A → Vertical := fun a ↦ ⟨(g a).val.2, (g a).property.1⟩
    refine ⟨⟨Sum.inl ∘ h, continuous_inl.comp
      ((continuous_snd.comp (continuous_subtype_val.comp g.continuous)).subtype_mk _)⟩, ?_⟩
    apply ContinuousMap.ext
    intro a
    change seam (h a) = g a
    exact Subtype.ext (Prod.ext (hz a).symm rfl)
  · let rep := AddCircle.equivIco (1 : ℝ) 0 ∘ q ∘ g
    have hp (a : A) : cover (rep a).val = q (g a) := AddCircle.coe_equivIco
    have hr (a : A) : (rep a).val ∈ Ico (0 : ℝ) 1 := by simpa using (rep a).property
    let h : A → Interior := fun a ↦ ⟨(rep a).val, ⟨(hr a).1.lt_of_ne (fun he ↦
      hn a (by rw [← hp a, ← he]; rfl)), (hr a).2⟩⟩
    have hc : Continuous rep := continuous_iff_continuousAt.2 (fun a ↦
      (AddCircle.continuousAt_equivIco _ _ (by simpa using hn a)).comp
      ((q.continuous.comp g.continuous).continuousAt))
    refine ⟨⟨Sum.inr ∘ h, continuous_inr.comp
      ((continuous_subtype_val.comp hc).subtype_mk _)⟩, ?_⟩
    apply ContinuousMap.ext
    intro a
    change interiorPoint (h a) = g a
    exact Subtype.ext (Prod.ext (hp a) (by
      change Real.sin (Real.pi / height (cover (rep a).val)) = (g a).val.2
      rw [hp a]
      exact ((g a).property.2 (hn a)).symm))

-- Separating the vertical interval and the interior graph changes the
-- topology but leaves the singular simplicial set unchanged.
private theorem split_singular_iso : IsIso
    (TopCat.toSSet.map (liftTop.{u}.map (TopCat.ofHom splitMap))) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro n
  rw [CategoryTheory.isIso_iff_bijective]
  let E := fun X : TopCat.{0} ↦ TopCat.toSSetObjEquiv (liftTop.{u}.obj X) n
  let _ : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n.unop.len + 1))) :=
    (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  refine ⟨?_, ?_⟩
  · intro x y he
    apply (E (TopCat.of Split)).injective
    ext z
    apply ULift.down_injective
    apply split_injective
    exact congrArg (fun w ↦ (E (TopCat.of W) w z).down) he
  · intro x
    obtain ⟨k, hk⟩ := split_factor (downMap.comp (E (TopCat.of W) x))
    refine ⟨(E (TopCat.of Split)).symm (upMap.comp k), ?_⟩
    apply (E (TopCat.of W)).injective
    let m : C(ULift.{u} Split, ULift.{u} W) := upMap.comp (splitMap.comp downMap)
    change m.comp (E (TopCat.of Split) ((E (TopCat.of Split)).symm (upMap.comp k))) = _
    calc
      _ = m.comp (upMap.comp k) := congrArg (fun g ↦ m.comp g)
        ((E (TopCat.of Split)).apply_symm_apply (upMap.comp k))
      _ = _ := by
        apply ContinuousMap.ext
        intro z
        apply ULift.down_injective
        exact congrArg (fun g : C(_, W) ↦ g z) hk

private abbrev Coeff : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)

private noncomputable abbrev HFunctor : TopCat.{u} ⥤ ModuleCat.{u} ℚ :=
  (singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj Coeff

-- Contract both components independently to factor the identity on
-- first homology through the homology of a discrete two-point space.
private theorem split_H1_zero : IsZero (H1 (liftTop.{u}.obj (TopCat.of Split))) := by
  let _ : ContractibleSpace Vertical := (convex_Icc _ _).contractibleSpace ⟨0, by norm_num⟩
  let _ : ContractibleSpace Interior := (convex_Ioo _ _).contractibleSpace ⟨1/2, by norm_num⟩
  obtain ⟨x, ⟨hx⟩⟩ := id_nullhomotopic Vertical
  obtain ⟨y, ⟨hy⟩⟩ := id_nullhomotopic Interior
  let labels : TopCat.of Split ⟶ TopCat.of Bool :=
    TopCat.ofHom ⟨Sum.elim (fun _ ↦ false) (fun _ ↦ true),
      continuous_sumElim.mpr ⟨continuous_const, continuous_const⟩⟩
  let choosePoint : TopCat.of Bool ⟶ TopCat.of Split :=
    TopCat.ofHom ⟨fun b ↦ if b then Sum.inr y else Sum.inl x, continuous_of_discreteTopology⟩
  let H : TopCat.Homotopy (𝟙 _) (labels ≫ choosePoint) := {
    toFun := Sum.elim (Sum.inl ∘ hx) (Sum.inr ∘ hy) ∘ Homeomorph.prodSumDistrib
    continuous_toFun := (continuous_sumElim.mpr
      ⟨continuous_inl.comp hx.continuous, continuous_inr.comp hy.continuous⟩).comp
        Homeomorph.prodSumDistrib.continuous
    map_zero_left := by
      rintro (a | a)
      · exact congrArg Sum.inl (hx.apply_zero a)
      · exact congrArg Sum.inr (hy.apply_zero a)
    map_one_left := by
      rintro (a | a)
      · exact congrArg Sum.inl (hx.apply_one a)
      · exact congrArg Sum.inr (hy.apply_one a) }
  let HH : TopCat.Homotopy (liftTop.{u}.map (𝟙 _)) (liftTop.{u}.map (labels ≫ choosePoint)) :=
    (ContinuousMap.Homotopy.refl upMap).comp (H.compContinuousMap downMap)
  have hH : HFunctor.map (liftTop.{u}.map (𝟙 _)) =
      HFunctor.map (liftTop.{u}.map (labels ≫ choosePoint)) :=
    HH.congr_homologyMap_singularChainComplexFunctor Coeff 1
  let _ : TotallyDisconnectedSpace (liftTop.{u}.obj (TopCat.of Bool)) :=
    inferInstanceAs (TotallyDisconnectedSpace (ULift.{u} Bool))
  have hBool : IsZero (HFunctor.obj (liftTop.{u}.obj (TopCat.of Bool))) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ (by decide)
  have hv : HFunctor.map (liftTop.{u}.map labels) = 0 := hBool.eq_of_tgt _ _
  rw [liftTop.map_id, liftTop.map_comp, HFunctor.map_id, HFunctor.map_comp, hv, zero_comp] at hH
  exact IsZero.iff_id_eq_zero _ |>.mpr hH

private theorem W_betti_zero : bettiOne (ULift.{u} W) = 0 := by
  let m := TopCat.toSSet.map (liftTop.{u}.map (TopCat.ofHom splitMap))
  let _ : IsIso m := split_singular_iso
  let F : SSet.{u} ⥤ ModuleCat.{u} ℚ := SSet.homologyFunctor Coeff 1
  have he := F.mapIso (asIso m)
  have hz : IsZero (H1 (liftTop.{u}.obj (TopCat.of W))) := split_H1_zero.of_iso he.symm
  exact rank_zero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mp hz)

-- On the quotient circle the difference of the endpoints of a lifted
-- edge is independent of its lift. These differences cancel on every
-- triangle and detect the cycle that goes once around the circle.
private abbrev Std (n : ℕ) := stdSimplex ℝ (Fin (n+1))

private noncomputable abbrev S := TopCat.toSSet.obj (liftTop.{u}.obj (TopCat.of T))

private noncomputable abbrev Chain : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  S.{u}.chainComplex Coeff.{u}

private noncomputable def fromSimplex {n : ℕ} (s : S.{u} _⦋n⦌) : C(Std n, T) :=
  downMap.comp (TopCat.toSSetObjEquiv (liftTop.{u}.obj (TopCat.of T)) _ s)

private noncomputable def toSimplex {n : ℕ} (s : C(Std n, T)) : S.{u} _⦋n⦌ :=
  (TopCat.toSSetObjEquiv (liftTop.{u}.obj (TopCat.of T)) _).symm (upMap.comp s)

private theorem face_apply {n : ℕ} (i : Fin (n+2)) (s : S.{u} _⦋n+1⦌) (x : Std n) :
    fromSimplex (S.δ i s) x = fromSimplex s (stdSimplex.map i.succAbove x) := rfl

private theorem from_to {n : ℕ} (s : C(Std n, T)) :
    fromSimplex (toSimplex.{u} s) = s := by
  unfold fromSimplex toSimplex
  let E := TopCat.toSSetObjEquiv (liftTop.{u}.obj (TopCat.of T)) (Opposite.op ⦋n⦌)
  calc
    _ = downMap.comp (upMap.comp s) :=
      congrArg (fun g ↦ downMap.comp g) (E.apply_symm_apply (upMap.comp s))
    _ = _ := rfl

private theorem hasLift {n : ℕ} (g : C(Std n, T)) :
    ∃ J : C(Std n, ℝ), cover ∘ J = g := by
  let v : Std n := stdSimplex.vertex 0
  let _ : ContractibleSpace (Std n) := (convex_stdSimplex ℝ _).contractibleSpace ⟨v, v.property⟩
  let _ : LocallyPathConnectedSpace (Std n) := (convex_stdSimplex ℝ _).locallyPathConnectedSpace
  obtain ⟨a, -, ha⟩ := represent (g v)
  obtain ⟨J, ⟨-, hJ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ))
    |>.existsUnique_continuousMap_lifts g v a ha
  exact ⟨J, hJ⟩

private noncomputable def unwrap {n : ℕ} (g : C(Std n, T)) : C(Std n, ℝ) :=
  (hasLift g).choose

private theorem unwrap_spec {n : ℕ} (g : C(Std n, T)) (x : Std n) :
    cover (unwrap g x) = g x :=
  congrFun (hasLift g).choose_spec x

private noncomputable def increment (g : C(Std 1, T)) : ℝ :=
  unwrap g (stdSimplex.vertex 1) - unwrap g (stdSimplex.vertex 0)

private theorem increment_spec (g : C(Std 1, T)) (L : C(Std 1, ℝ))
    (h : ∀ x, cover (L x) = g x) :
    increment g = L (stdSimplex.vertex 1) - L (stdSimplex.vertex 0) := by
  let v₀ : Std 1 := stdSimplex.vertex 0
  let v₁ : Std 1 := stdSimplex.vertex 1
  have hd (v : Std 1) : cover (unwrap g v - L v) = 0 := by
    change ((unwrap g v - L v : ℝ) : T) = 0
    rw [AddCircle.coe_sub]
    change cover (unwrap g v) - cover (L v) = 0
    rw [unwrap_spec, h, sub_self]
  have he := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
    ((unwrap g).continuous.sub L.continuous) (fun v w ↦ (hd v).trans (hd w).symm) v₁ v₀
  change unwrap g v₁ - L v₁ = unwrap g v₀ - L v₀ at he
  unfold increment
  linarith

private theorem increment_face (s : S.{u} _⦋2⦌) (i : Fin 3) :
    increment (fromSimplex (S.δ i s)) =
      unwrap (fromSimplex s) (stdSimplex.vertex (i.succAbove 1)) -
      unwrap (fromSimplex s) (stdSimplex.vertex (i.succAbove 0)) := by
  let a : C(Std 1, Std 2) := ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩
  rw [increment_spec _ ((unwrap (fromSimplex s)).comp a) (fun x ↦ by
    rw [face_apply]
    exact unwrap_spec _ _)]
  simp only [ContinuousMap.comp_apply]
  change unwrap _ (stdSimplex.map i.succAbove (stdSimplex.vertex 1)) -
    unwrap _ (stdSimplex.map i.succAbove (stdSimplex.vertex 0)) = _
  simp only [stdSimplex.map_vertex]

private theorem increments_cancel (s : S.{u} _⦋2⦌) :
    increment (fromSimplex (S.δ 0 s)) - increment (fromSimplex (S.δ 1 s)) +
      increment (fromSimplex (S.δ 2 s)) = 0 := by
  simp only [increment_face]
  change (unwrap _ (stdSimplex.vertex (2 : Fin 3)) - unwrap _ (stdSimplex.vertex 1)) -
    (unwrap _ (stdSimplex.vertex 2) - unwrap _ (stdSimplex.vertex 0)) +
    (unwrap _ (stdSimplex.vertex 1) - unwrap _ (stdSimplex.vertex 0)) = 0
  ring

private noncomputable abbrev RealModule : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℝ)

private noncomputable def scale (r : ℝ) : Coeff.{u} ⟶ RealModule.{u} :=
  ModuleCat.ofHom {
    toFun := fun q : ULift.{u} ℚ ↦ ULift.up (q.down • r)
    map_add' := fun _ _ ↦ congrArg ULift.up (add_smul _ _ _)
    map_smul' := fun _ _ ↦ congrArg ULift.up (mul_smul _ _ _) }

private noncomputable def winding : Chain.{u}.X 1 ⟶ RealModule.{u} :=
  Sigma.desc (fun (s : S.{u} _⦋1⦌) ↦ scale (increment (fromSimplex s)))

private theorem winding_on_simplex (s : S.{u} _⦋1⦌) :
    S.ιChainComplex s ≫ winding = scale (increment (fromSimplex s)) :=
  Sigma.ι_desc _ _

private noncomputable def scaleAdd : ℝ →+ (Coeff.{u} ⟶ RealModule.{u}) where
  toFun := scale
  map_zero' := by ext; simp [scale]
  map_add' x y := by ext; simp [scale, smul_add]

private theorem winding_boundary : Chain.{u}.d 2 1 ≫ winding = 0 := by
  apply SSet.chainComplex_hom_ext
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp, comp_zero]
  simp only [Preadditive.zsmul_comp, winding_on_simplex]
  change (∑ i : Fin 3, (-1 : ℤ) ^ i.val • scaleAdd
    (increment (fromSimplex (S.δ i s)))) = 0
  simp_rw [← map_zsmul scaleAdd, ← map_sum]
  have hh : (∑ i : Fin 3, (-1 : ℤ) ^ i.val • increment (fromSimplex (S.δ i s))) = 0 := by
    norm_num [Fin.sum_univ_three]
    simpa only [sub_eq_add_neg] using increments_cancel s
  rw [hh, map_zero]


private noncomputable def loopParam : C(Std 1, ℝ) :=
  ⟨fun x ↦ x.val 1, (continuous_apply 1).comp continuous_subtype_val⟩

private noncomputable def loop : S.{u} _⦋1⦌ :=
  toSimplex ((⟨cover, AddCircle.continuous_mk' (1 : ℝ)⟩ : C(ℝ, T)).comp loopParam)

private theorem loop_faces : S.{u}.δ (0 : Fin 2) loop = S.δ (1 : Fin 2) loop := by
  apply (TopCat.toSSetObjEquiv (liftTop.{u}.obj (TopCat.of T)) _).injective
  ext x
  apply ULift.down_injective
  change fromSimplex (S.δ (0 : Fin 2) loop.{u}) x = fromSimplex (S.δ (1 : Fin 2) loop.{u}) x
  have hx : x = stdSimplex.vertex 0 := Subsingleton.elim _ _
  subst x
  simp only [face_apply, stdSimplex.map_vertex, loop, from_to, ContinuousMap.comp_apply]
  change ((1 : ℝ) : T) = ((0 : ℝ) : T)
  rw [AddCircle.coe_period, QuotientAddGroup.mk_zero]

private theorem loop_cycles : S.{u}.ιChainComplex loop ≫ Chain.d 1 0 = (0 : Coeff ⟶ _) := by
  rw [SSet.ιChainComplex_d]
  simp [Fin.sum_univ_two, loop_faces]

private theorem loop_winding : S.{u}.ιChainComplex loop ≫ winding ≠ 0 := by
  rw [winding_on_simplex, loop, from_to, increment_spec _ loopParam (fun _ ↦ rfl)]
  intro he
  have hv := congrArg (fun f : Coeff.{u} ⟶ RealModule.{u} ↦ (f (ULift.up 1)).down) he
  change (1 : ℚ) • ((1 : ℝ) - 0) = 0 at hv
  norm_num at hv

private theorem T_betti_pos : 0 < bettiOne (ULift.{u} T) := by
  apply rank_pos_iff_nontrivial.mpr
  apply (not_subsingleton_iff_nontrivial).mp
  intro hs
  have hz : IsZero (H1 (liftTop.{u}.obj (TopCat.of T))) := ModuleCat.isZero_iff_subsingleton.mpr hs
  let hn := ChainComplex.next_nat_succ 0
  let v := Chain.{u}.liftCycles (S.ιChainComplex loop) 0 hn loop_cycles
  let w := Chain.{u}.iCycles 1 ≫ winding
  have hw : Chain.toCycles 2 1 ≫ w = 0 := by
    change Chain.toCycles 2 1 ≫ (Chain.iCycles 1 ≫ winding) = 0
    rw [← Category.assoc, Chain.toCycles_i, winding_boundary]
  let hc := Chain.homologyIsCokernel 2 1 (ChainComplex.prev ℕ 1)
  let L := hc.desc (CokernelCofork.ofπ w hw)
  have hl : Chain.homologyπ 1 ≫ L = w :=
    Cofork.IsColimit.π_desc hc
  have hv : v ≫ Chain.homologyπ 1 = 0 := hz.eq_of_tgt _ _
  apply loop_winding
  rw [← Chain.liftCycles_i (S.ιChainComplex loop) 0 hn loop_cycles, Category.assoc]
  change v ≫ w = 0
  rw [← hl, ← Category.assoc, hv, zero_comp]


private theorem reeb_betti_pos : 0 < bettiOne (Reeb fUp.{u}) := by
  have e := HFunctor.mapIso (TopCat.isoOfHomeo (X := TopCat.of (Reeb fUp.{u}))
    (Y := liftTop.{u}.obj (TopCat.of T)) reebCircle)
  have er : bettiOne (Reeb fUp.{u}) = bettiOne (ULift.{u} T) := e.toLinearEquiv.rank_eq
  rw [er]
  exact T_betti_pos

-- The same example also addresses the question about induced cycles.
end ReebCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280806.main) := by
  intro h
  have hw := h (ULift ReebCounterexample.W) ReebCounterexample.fUp
  rw [ReebCounterexample.W_betti_zero] at hw
  exact (not_lt_of_ge hw) ReebCounterexample.reeb_betti_pos
