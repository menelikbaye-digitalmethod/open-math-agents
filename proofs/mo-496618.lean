import OMAStatements.S_mo_496618

open Set Filter Topology unitInterval
open scoped ContinuousMap

namespace IrregularCover

/-- Over each label there is a real-indexed set of isolated points. The maps `a` and `b`
mark the points of the core where the entire set and its cocountable filter attach. -/
private inductive WithTips {A L : Type} (a b : L → A)
  | core (x : A)
  | tip (i : L) (r : ℝ)

section Topology

variable {A L : Type} {a b c : L → A}

private instance [TopologicalSpace A] : TopologicalSpace (WithTips a b) where
  IsOpen U := IsOpen (WithTips.core ⁻¹' U) ∧
    (∀ i, WithTips.core (a i) ∈ U → ∀ r, WithTips.tip i r ∈ U) ∧
    (∀ i, WithTips.core (b i) ∈ U → {r | WithTips.tip i r ∉ U}.Countable)
  isOpen_univ := ⟨isOpen_univ, fun _ _ _ => mem_univ _, fun _ _ => by simp⟩
  isOpen_inter U V hU hV := by
    refine ⟨hU.1.inter hV.1, fun i h r => ⟨hU.2.1 i h.1 r, hV.2.1 i h.2 r⟩, ?_⟩
    intro i hi
    refine ((hU.2.2 i hi.1).union (hV.2.2 i hi.2)).mono ?_
    classical
    intro r hr
    exact not_and_or.mp hr
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_iUnion fun U => isOpen_iUnion fun hU => (hS U hU).1
    · intro i hi r
      obtain ⟨U, hU, h⟩ := hi
      exact ⟨U, hU, (hS U hU).2.1 i h r⟩
    · intro i hi
      obtain ⟨U, hU, h⟩ := hi
      exact ((hS U hU).2.2 i h).mono fun r hr ht => hr ⟨U, hU, ht⟩

private def patch (S : Set A) (T : L → Set ℝ) : Set (WithTips a b)
  | .core x => x ∈ S
  | .tip i r => r ∈ T i

@[simp] private lemma core_mem_patch (S : Set A) (T : L → Set ℝ) (x : A) :
    WithTips.core (a := a) (b := b) x ∈ patch S T ↔ x ∈ S := Iff.rfl

@[simp] private lemma tip_mem_patch (S : Set A) (T : L → Set ℝ) (i : L) (r : ℝ) :
    WithTips.tip (a := a) (b := b) i r ∈ patch S T ↔ r ∈ T i := Iff.rfl

private lemma isOpen_patch [TopologicalSpace A] {S : Set A} {T : L → Set ℝ} :
    IsOpen (patch (a := a) (b := b) S T) ↔ IsOpen S ∧
      (∀ i, a i ∈ S → T i = univ) ∧ (∀ i, b i ∈ S → (T i)ᶜ.Countable) := by
  change (IsOpen S ∧ (∀ i, a i ∈ S → ∀ r, r ∈ T i) ∧
    (∀ i, b i ∈ S → (T i)ᶜ.Countable)) ↔ _
  simp only [eq_univ_iff_forall]

private lemma isInducing_core [TopologicalSpace A] : IsInducing (WithTips.core (a := a) (b := b)) := by
  constructor
  apply TopologicalSpace.ext
  funext U
  apply propext
  rw [isOpen_induced_iff]
  exact ⟨fun h => ⟨patch U (fun _ => univ), isOpen_patch.mpr ⟨h, by simp, by simp⟩, rfl⟩,
    fun ⟨V, hV, h⟩ => h ▸ hV.1⟩

private def changeTips : WithTips a b → WithTips a c
  | .core x => .core x
  | .tip i r => .tip i r

@[simp] private lemma changeTips_back (x : WithTips a b) :
    changeTips (c := b) (changeTips (c := c) x) = x := by
  cases x <;> rfl

variable [TopologicalSpace A]

private lemma continuous_relax : Continuous (changeTips (a := a) (b := a) (c := b)) := by
  refine continuous_def.mpr fun U hU => ⟨hU.1, hU.2.1, ?_⟩
  intro i hi
  change {r | WithTips.tip (a := a) (b := b) i r ∉ U}.Countable
  have h : {r | WithTips.tip (a := a) (b := b) i r ∉ U} = ∅ :=
    eq_empty_of_forall_notMem fun r hr => hr (hU.2.1 i hi r)
  simpa only [h] using (countable_empty : (∅ : Set ℝ).Countable)

/-- A sequence uses only countably many tips, so its neighborhood tests are the same
with or without the cocountable attachment. -/
private lemma continuous_refine_comp {Z : Type} [TopologicalSpace Z] [SequentialSpace Z]
    {f : Z → WithTips a b} (hf : Continuous f) : Continuous (changeTips (c := a) ∘ f) := by
  apply SeqContinuous.continuous
  intro s z hs
  refine tendsto_nhds.mpr fun U hU hz => ?_
  let V : Set (WithTips a b) := {y | changeTips (c := a) y ∈ U ∨
    (∃ i r, y = WithTips.tip i r) ∧ y ∉ range (f ∘ s)}
  have hV : IsOpen V := by
    refine ⟨?_, ?_, ?_⟩
    · have heq : WithTips.core (a := a) (b := b) ⁻¹' V =
          WithTips.core (a := a) (b := a) ⁻¹' U := by
        ext x
        simp [V, changeTips]
      rw [heq]
      exact hU.1
    · intro i hi r
      have h : WithTips.core (a := a) (b := a) (a i) ∈ U := by
        simpa [V, changeTips] using hi
      exact Or.inl (hU.2.1 i h r)
    · intro i _
      refine ((countable_range (f ∘ s)).preimage (f := WithTips.tip i) (by
        intro r r' h
        exact (WithTips.tip.inj h).2)).mono ?_
      intro r hr
      by_contra hn
      exact hr (Or.inr ⟨⟨i, r, rfl⟩, hn⟩)
  have h := tendsto_nhds.mp (hf.seqContinuous hs) V hV (Or.inl hz)
  filter_upwards [h] with n hn
  exact hn.resolve_right fun ht => ht.2 ⟨n, rfl⟩

private def collapse : WithTips a a → A
  | .core x => x
  | .tip i _ => a i

private lemma fine_simplyConnected [SimplyConnectedSpace A] (a : L → A) :
    SimplyConnectedSpace (WithTips a a) := by
  classical
  let R : C(WithTips a a, A) := ⟨collapse, by
    refine continuous_def.mpr fun U hU => ⟨hU, fun _ hi _ => hi, ?_⟩
    intro i hi
    change {r : ℝ | a i ∉ U}.Countable
    simp [show a i ∈ U from hi]⟩
  let J : C(A, WithTips a a) := ⟨WithTips.core, isInducing_core.continuous⟩
  let e : WithTips a a ≃ₕ A :=
    { toFun := R
      invFun := J
      right_inv := by
        have he : R.comp J = ContinuousMap.id A := by ext x; rfl
        rw [he]
      left_inv := by
        refine ⟨{ toFun := fun p => if p.1 = 0 then J (R p.2) else p.2
                  continuous_toFun := ?_
                  map_zero_left := by simp
                  map_one_left := by simp }⟩
        refine continuous_def.mpr fun U hU => ?_
        have hsub : (J.comp R) ⁻¹' U ⊆ U := by
          intro x hx
          cases x with
          | core x => exact hx
          | tip i r => exact hU.2.1 i hx r
        have heq : (fun p : I × WithTips a a => if p.1 = 0 then J (R p.2) else p.2) ⁻¹' U =
            (univ ×ˢ ((J.comp R) ⁻¹' U)) ∪ ({0}ᶜ ×ˢ U) := by
          ext ⟨t, x⟩
          by_cases ht : t = 0
          · simp [ht]
          · simp only [mem_preimage, ht, if_false, mem_union, mem_prod, mem_univ,
              true_and, mem_compl_iff, mem_singleton_iff, not_false_eq_true]
            exact ⟨Or.inr, fun h => h.elim (fun h' => hsub h') id⟩
        rw [heq]
        exact (isOpen_univ.prod (hU.preimage (J.comp R).continuous)).union
          (isOpen_compl_singleton.prod hU) }
  exact e.simplyConnectedSpace

private lemma simplyConnected [SimplyConnectedSpace A] (a b : L → A) :
    SimplyConnectedSpace (WithTips a b) := by
  let : SimplyConnectedSpace (WithTips a a) := fine_simplyConnected a
  let j : C(WithTips a a, WithTips a b) := ⟨changeTips, continuous_relax⟩
  refine simply_connected_iff_paths_homotopic'.mpr ⟨?_, ?_⟩
  · have hj : Function.Surjective j := fun x => ⟨changeTips (c := a) x, changeTips_back x⟩
    exact hj.pathConnectedSpace j.continuous
  · intro x y p q
    let liftPath (γ : Path x y) : Path (changeTips (c := a) x) (changeTips (c := a) y) :=
      { toFun := changeTips ∘ γ
        continuous_toFun := continuous_refine_comp γ.continuous
        source' := by simp
        target' := by simp }
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (liftPath p) (liftPath q)
    refine ⟨{ toFun := j ∘ H
              continuous_toFun := j.continuous.comp H.continuous
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro t
      exact (congrArg j (H.map_zero_left t)).trans (changeTips_back _)
    · intro t
      exact (congrArg j (H.map_one_left t)).trans (changeTips_back _)
    · intro t s hs
      exact (congrArg j (H.eq_fst t hs)).trans (changeTips_back _)

end Topology

section Covering

variable {A B L : Type} {a b : L → A} {u v : B}

private def extend (q : A → B) :
    WithTips a b → WithTips (fun _ : Unit => u) (fun _ : Unit => v)
  | .core x => .core (q x)
  | .tip _ r => .tip () r

variable [TopologicalSpace A] [TopologicalSpace B]

/-- A slit chart has at most one attachment point. Its sheets receive the tips
with the label of the corresponding lift of that point. -/
private lemma coveringOn_patch [Nonempty L] [TopologicalSpace L] [DiscreteTopology L]
    (q : A → B) (hqc : Continuous q) (hqo : IsOpenMap q)
    (haq : ∀ i, q (a i) = u) (hbq : ∀ i, q (b i) = v)
    (V : Set B) (U : L → Set A) (hV : IsOpen V) (hU : ∀ i, IsOpen (U i))
    (hinj : ∀ i, (U i).InjOn q) (hsurj : ∀ i, (U i).SurjOn q V)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) (hexh : q ⁻¹' V ⊆ ⋃ i, U i)
    (ha : ∀ i j, a j ∈ U i ↔ u ∈ V ∧ j = i)
    (hb : ∀ i j, b j ∈ U i ↔ v ∈ V ∧ j = i) :
    IsCoveringMapOn (extend (a := a) (b := b) (u := u) (v := v) q)
      (patch V (fun _ => univ)) := by
  classical
  let p := extend (a := a) (b := b) (u := u) (v := v) q
  let V' : Set (WithTips (fun _ : Unit => u) (fun _ : Unit => v)) := patch V (fun _ => univ)
  let U' (i : L) : Set (WithTips a b) := patch (U i) (fun j => {r | j = i})
  have hV' : IsOpen V' := isOpen_patch.mpr ⟨hV, by simp, by simp⟩
  have hChart (i : L) {W : Set _} (hW : W ⊆ V') :
      IsOpen W ↔ IsOpen (p ⁻¹' W ∩ U' i) := by
    let S : Set B := WithTips.core ⁻¹' W
    let T : Set ℝ := WithTips.tip () ⁻¹' W
    have hSV : S ⊆ V := fun x hx => hW hx
    have hW' : W = patch S (fun _ => T) := by
      ext x
      cases x with
      | core x => rfl
      | tip j r => cases j; rfl
    have hPre : p ⁻¹' W ∩ U' i =
        patch (q ⁻¹' S ∩ U i) (fun j => {r | r ∈ T ∧ j = i}) := by
      ext x
      cases x <;> rfl
    have hCore : IsOpen S ↔ IsOpen (q ⁻¹' S ∩ U i) := by
      refine ⟨fun h => (h.preimage hqc).inter (hU i), fun h => ?_⟩
      have he : q '' (q ⁻¹' S ∩ U i) = S := by
        apply subset_antisymm
        · rintro _ ⟨x, hx, rfl⟩
          exact hx.1
        · intro x hx
          obtain ⟨y, hy, rfl⟩ := hsurj i (hSV hx)
          exact ⟨y, ⟨hx, hy⟩, rfl⟩
      rw [← he]
      exact hqo _ h
    have hA (j : L) : a j ∈ q ⁻¹' S ∩ U i ↔ u ∈ S ∧ j = i := by
      simp only [mem_inter_iff, mem_preimage, haq, ha]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hSV h.1, h.2⟩⟩
    have hB (j : L) : b j ∈ q ⁻¹' S ∩ U i ↔ v ∈ S ∧ j = i := by
      simp only [mem_inter_iff, mem_preimage, hbq, hb]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hSV h.1, h.2⟩⟩
    rw [hPre, hW', isOpen_patch, isOpen_patch, hCore]
    simp [hA, hB, and_imp]
  have hInj (i : L) : (U' i).InjOn p := by
    intro x hx y hy hxy
    cases x <;> cases y
    · exact congrArg WithTips.core (hinj i hx hy (WithTips.core.inj hxy))
    · cases hxy
    · cases hxy
    · rename_i j r k s
      have hj : j = i := hx
      have hk : k = i := hy
      subst j
      subst k
      exact congrArg (WithTips.tip i) (WithTips.tip.inj hxy).2
  have hSurj (i : L) : (U' i).SurjOn p V' := by
    intro x hx
    cases x with
    | core x =>
      obtain ⟨y, hy, rfl⟩ := hsurj i hx
      exact ⟨WithTips.core y, hy, rfl⟩
    | tip j r => cases j; exact ⟨WithTips.tip i r, rfl, rfl⟩
  have hDisj : Pairwise (fun i j => Disjoint (U' i) (U' j)) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => ?_
    cases x with
    | core x => exact disjoint_left.mp (hdisj hij) hx hy
    | tip k r => exact hij ((show k = i from hx).symm.trans (show k = j from hy))
  have hExh : p ⁻¹' V' ⊆ ⋃ i, U' i := by
    intro x hx
    cases x with
    | core x =>
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hexh (show x ∈ q ⁻¹' V from hx))
      exact mem_iUnion.mpr ⟨i, hi⟩
    | tip i r => exact mem_iUnion.mpr ⟨i, rfl⟩
  have : Nonempty (_ → WithTips a b) := ⟨fun _ : WithTips (fun _ : Unit => u)
    (fun _ : Unit => v) => WithTips.tip (Classical.arbitrary L) 0⟩
  let t := hV'.trivializationDiscrete U' V' hChart hInj hSurj hDisj hExh
  intro x hx
  exact (IsEvenlyCovered.of_trivialization (t := t) hx).to_isEvenlyCovered_preimage

end Covering

private abbrev Circle := AddCircle (1 : ℝ)

private def circleProjection (x : ℝ) : Circle := x

private lemma circleCover : IsCoveringMap circleProjection := AddCircle.isCoveringMap_coe 1

private lemma circle_eq_iff (x y : ℝ) : circleProjection x = circleProjection y ↔
    ∃ k : ℤ, x = (k : ℝ) + y := by
  change (x : Circle) = (y : Circle) ↔ _
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [zsmul_eq_mul, mul_one] at hk
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [zsmul_eq_mul, mul_one]
    linarith

private lemma circle_translate (k : ℤ) (x : ℝ) :
    circleProjection ((k : ℝ) + x) = circleProjection x :=
  (circle_eq_iff _ _).mpr ⟨k, rfl⟩

private def slit (c : ℝ) : Set Circle := {circleProjection c}ᶜ

private def arc (c : ℝ) (i : ℤ) : Set ℝ := Ioo ((i : ℝ) + c) ((i : ℝ) + c + 1)

private lemma arc_chart (c : ℝ) (i : ℤ) :
    (arc c i).InjOn circleProjection ∧ (arc c i).SurjOn circleProjection (slit c) ∧
      MapsTo circleProjection (arc c i) (slit c) := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) ((i : ℝ) + c)
  have ht : e.target = slit c := by
    change {circleProjection ((i : ℝ) + c)}ᶜ = {circleProjection c}ᶜ
    rw [circle_translate]
  refine ⟨e.injOn, ?_, ?_⟩
  · intro y hy
    rw [← ht] at hy
    exact ⟨e.symm y, e.map_target hy, e.right_inv hy⟩
  · rw [← ht]
    exact e.mapsTo

private lemma arc_index {c x : ℝ} {i : ℤ} (hx : x ∈ arc c i) : ⌊x - c⌋ = i := by
  apply Int.floor_eq_iff.mpr
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma mem_arc_iff {c t : ℝ} {i j : ℤ} (ht : t ∈ Ioo c (c + 1)) :
    (j : ℝ) + t ∈ arc c i ↔ j = i := by
  have h : (j : ℝ) + t ∈ arc c j := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨fun hx => (arc_index h).symm.trans (arc_index hx), fun he => he ▸ h⟩

private lemma arcs_exhaust {c x : ℝ} (hx : circleProjection x ∈ slit c) :
    ∃ i : ℤ, x ∈ arc c i := by
  let i := ⌊x - c⌋
  have hl := Int.floor_le (x - c)
  have hu := Int.lt_floor_add_one (x - c)
  have hne : (i : ℝ) + c ≠ x := fun he => hx (he ▸ circle_translate i c)
  exact ⟨i, lt_of_le_of_ne (by dsimp [i]; linarith) hne, by dsimp [i]; linarith⟩

private def attach (i : ℤ) : ℝ := i

private def swapSheets : Equiv.Perm ℤ := Equiv.swap 0 1

private noncomputable def accumulate (i : ℤ) : ℝ := (swapSheets i : ℝ) + 1 / 2

private def zeroMark : Circle := circleProjection 0

private noncomputable def halfMark : Circle := circleProjection (1 / 2)

private abbrev Base := WithTips (fun _ : Unit => zeroMark) (fun _ : Unit => halfMark)

private abbrev Total := WithTips attach accumulate

private noncomputable def projection : Total → Base := extend circleProjection

private lemma project_attach (i : ℤ) : circleProjection (attach i) = zeroMark := by
  simpa [attach, zeroMark] using circle_translate i 0

private lemma project_accumulate (i : ℤ) : circleProjection (accumulate i) = halfMark :=
  circle_translate (swapSheets i) (1 / 2)

private lemma zeroMark_ne_halfMark : zeroMark ≠ halfMark := by
  intro h
  obtain ⟨k, hk⟩ := (circle_eq_iff (1 / 2) 0).mp h.symm
  have h₀ : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ (k : ℝ) by linarith)
  have h₁ : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
  have he : k = 0 := by omega
  norm_num [he] at hk

private lemma slitCover (c : ℝ) (e : Equiv.Perm ℤ)
    (ha : ∀ i j, attach j ∈ arc c (e i) ↔ zeroMark ∈ slit c ∧ j = i)
    (hb : ∀ i j, accumulate j ∈ arc c (e i) ↔ halfMark ∈ slit c ∧ j = i) :
    IsCoveringMapOn projection (patch (slit c) (fun _ => univ)) := by
  apply coveringOn_patch circleProjection circleCover.continuous circleCover.isOpenMap
    project_attach project_accumulate (slit c) (fun i => arc c (e i))
    isOpen_compl_singleton (fun _ => isOpen_Ioo)
    (fun i => (arc_chart c (e i)).1) (fun i => (arc_chart c (e i)).2.1) ?_ ?_ ha hb
  · intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij (e.injective ((arc_index hi).symm.trans (arc_index hj)))
  · intro x hx
    obtain ⟨i, hi⟩ := arcs_exhaust hx
    exact mem_iUnion.mpr ⟨e.symm i, by simpa using hi⟩

private lemma projection_cover : IsCoveringMap projection := by
  have hhalf : halfMark = circleProjection (-(1 / 2)) := by
    have h : ((1 : ℤ) : ℝ) + (-(1 / 2)) = (1 / 2 : ℝ) := by norm_num
    simpa only [h, halfMark] using circle_translate 1 (-(1 / 2))
  have hzero : zeroMark ∈ slit (-(1 / 2)) := by
    change zeroMark ≠ circleProjection (-(1 / 2))
    rw [← hhalf]
    exact zeroMark_ne_halfMark
  have hnot_half : halfMark ∉ slit (-(1 / 2)) := fun h => h hhalf
  have not_zero : zeroMark ∉ slit 0 := fun h => h rfl
  have mem_half : halfMark ∈ slit 0 := zeroMark_ne_halfMark.symm
  have hA := slitCover (-(1 / 2)) (Equiv.refl ℤ) (by
    intro i j
    have h : (0 : ℝ) ∈ Ioo (-(1 / 2)) (-(1 / 2) + 1) := by norm_num
    have he : attach j ∈ arc (-(1 / 2)) i ↔ j = i := by
      simpa only [attach, add_zero] using (mem_arc_iff (i := i) (j := j) h)
    exact he.trans ⟨fun hj => ⟨hzero, hj⟩, And.right⟩) (by
    intro i j
    have hn : accumulate j ∉ arc (-(1 / 2)) i := by
      intro hm
      exact hnot_half (project_accumulate j ▸ (arc_chart _ i).2.2 hm)
    exact ⟨fun h => (hn h).elim, fun h => (hnot_half h.1).elim⟩)
  have hB := slitCover 0 swapSheets (by
    intro i j
    have hn : attach j ∉ arc 0 (swapSheets i) := by
      intro hm
      exact not_zero (project_attach j ▸ (arc_chart _ (swapSheets i)).2.2 hm)
    exact ⟨fun h => (hn h).elim, fun h => (not_zero h.1).elim⟩) (by
    intro i j
    have h : (1 / 2 : ℝ) ∈ Ioo 0 (0 + 1) := by norm_num
    simpa [accumulate, mem_half] using
      (mem_arc_iff (i := swapSheets i) (j := swapSheets j) h))
  intro x
  cases x with
  | core x =>
    by_cases h : x = zeroMark
    · subst x
      exact hA _ hzero
    · exact hB _ h
  | tip i r => exact hA _ (mem_univ r)

private lemma projection_surjective : Function.Surjective projection := by
  intro x
  cases x with
  | core x =>
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨WithTips.core y, rfl⟩
  | tip i r => cases i; exact ⟨WithTips.tip 0 r, rfl⟩

/-- A tip specializes to the core point where its entire family is attached. -/
private lemma tip_specializes_core {A L : Type} [TopologicalSpace A] [T1Space A]
    {a b : L → A} (i : L) (r : ℝ) (x : A) :
    WithTips.tip (a := a) (b := b) i r ⤳ WithTips.core x ↔ x = a i := by
  classical
  constructor
  · intro h
    by_contra hn
    let U : Set (WithTips a b) :=
      patch {a i}ᶜ (fun j => if j = i then {r}ᶜ else univ)
    have hU : IsOpen U := by
      refine isOpen_patch.mpr ⟨isOpen_compl_singleton, ?_, ?_⟩
      · intro j hj
        have hji : j ≠ i := fun hji => hj (mem_singleton_iff.mpr (congrArg a hji))
        simp [hji]
      · intro j _
        by_cases hji : j = i <;> simp [hji]
    have ht := h.mem_open hU (show WithTips.core x ∈ U from hn)
    simp [U] at ht
  · rintro rfl
    exact specializes_iff_forall_open.mpr fun U hU h => hU.2.1 i h r

private lemma projection_irregular : OMA.S_mo_496618.IsIrregular projection := by
  refine ⟨WithTips.core 0, WithTips.core 1, ?_, ?_⟩
  · exact congrArg WithTips.core (by simpa using (circle_translate 1 0).symm)
  rintro ⟨d, hd, h01⟩
  have coreImage (x : ℝ) : ∃ t, d (WithTips.core x) = WithTips.core t := by
    cases h : d (WithTips.core x) with
    | core t => exact ⟨t, rfl⟩
    | tip i r =>
      have hp := hd (WithTips.core x)
      rw [h] at hp
      cases hp
  choose g hg using coreImage
  have hg_cont : Continuous g := by
    apply (isInducing_core (a := attach) (b := accumulate)).continuous_iff.mpr
    have he : WithTips.core ∘ g = d ∘ WithTips.core := funext fun x => (hg x).symm
    rw [he]
    exact d.continuous.comp isInducing_core.continuous
  have hf : circleProjection ∘ g = circleProjection ∘ fun x => x + 1 := by
    funext x
    have hp := hd (WithTips.core x)
    rw [hg] at hp
    have h : circleProjection (x + 1) = circleProjection x := by
      simpa [add_comm] using circle_translate 1 x
    exact (WithTips.core.inj hp).trans h.symm
  have h0 : g 0 = (0 : ℝ) + 1 := by
    simpa using WithTips.core.inj ((hg 0).symm.trans h01)
  have hg_shift := circleCover.eq_of_comp_eq hg_cont (continuous_id.add continuous_const) hf 0 h0
  have hCore (x : ℝ) : d (WithTips.core x) = WithTips.core (x + 1) := by
    have h := congrFun hg_shift x
    change g x = x + 1 at h
    rw [hg, h]
  have hTip (r : ℝ) : d (WithTips.tip 1 r) = WithTips.tip 2 r := by
    cases h : d (WithTips.tip 1 r) with
    | core x =>
      have hp := hd (WithTips.tip 1 r)
      rw [h] at hp
      cases hp
    | tip i s =>
      have hp := hd (WithTips.tip 1 r)
      rw [h] at hp
      have hrs : s = r := (WithTips.tip.inj hp).2
      subst s
      have hspec : WithTips.tip (a := attach) (b := accumulate) 1 r ⤳ WithTips.core (attach 1) :=
        (tip_specializes_core 1 r (attach 1)).mpr rfl
      have him := hspec.map d.continuous
      rw [h, hCore] at him
      have hi := (tip_specializes_core i r (attach 1 + 1)).mp him
      have hi' : (i : ℝ) = 2 := by norm_num [attach] at hi ⊢; exact hi.symm
      have : i = 2 := by exact_mod_cast hi'
      subst i
      rfl
  /- The cocountable limit of family 1 moves into a neighborhood omitting all of family 2. -/
  let W : Set Total := patch ({attach 2}ᶜ ∩ {accumulate 2}ᶜ)
    (fun i => if i = 2 then ∅ else univ)
  have hW : IsOpen W := by
    refine isOpen_patch.mpr ⟨isOpen_compl_singleton.inter isOpen_compl_singleton, ?_, ?_⟩
    · intro i hi
      by_cases he : i = 2
      · subst i
        exact (hi.1 rfl).elim
      · simp [he]
    · intro i hi
      by_cases he : i = 2
      · subst i
        exact (hi.2 rfl).elim
      · simp [he]
  have hmem : WithTips.core (accumulate 1) ∈ d ⁻¹' W := by
    rw [mem_preimage, hCore]
    change accumulate 1 + 1 ≠ attach 2 ∧ accumulate 1 + 1 ≠ accumulate 2
    norm_num [attach, accumulate, swapSheets, Equiv.swap_apply_def]
  have hc : {r | WithTips.tip (a := attach) (b := accumulate) 1 r ∉ d ⁻¹' W}.Countable :=
    (hW.preimage d.continuous).2.2 1 hmem
  exact Set.not_countable_univ (α := ℝ) (hc.mono fun r _ => by simp [W, hTip])

end IrregularCover

open IrregularCover in
theorem OMA.solution : type_of% @OMA.S_mo_496618.main := by
  let hY : SimplyConnectedSpace Total := simplyConnected attach accumulate
  have hX : PathConnectedSpace Base := projection_surjective.pathConnectedSpace projection_cover.continuous
  exact ⟨Base, Total, inferInstance, inferInstance, hX, hY,
    projection, projection_surjective, projection_cover, projection_irregular⟩
