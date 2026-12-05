import OMAStatements.S_mo_405182

namespace OMA.P_mo_405182

open Set Filter Topology OMA.S_mo_405182

/-- A set all of whose points, up to finitely many, lie in every open set around `x0`
is compact. -/
theorem compact_of_cofinite {X : Type*} [TopologicalSpace X] (s : Set X) (x0 : X) (hx : x0 ∈ s)
    (h : ∀ U : Set X, IsOpen U → x0 ∈ U → (s \ U).Finite) : IsCompact s := by
  classical
  apply isCompact_of_finite_subcover
  intro ι U hU hsU
  obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hsU hx)
  have hfin := h (U i0) (hU i0) hi0
  obtain ⟨t, ht⟩ := hfin.isCompact.elim_finite_subcover U hU (sdiff_subset.trans hsU)
  refine ⟨insert i0 t, fun y hy => ?_⟩
  by_cases hy0 : y ∈ U i0
  · exact mem_biUnion (Finset.mem_insert_self _ _) hy0
  · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht ⟨hy, hy0⟩)
    exact mem_biUnion (Finset.mem_insert_of_mem hi) hyi

/-- Urysohn extension: if the complement of `S` is Lindelof and the closure of `S` is covered
by the interiors of two disjoint closed sets, these are separated by a continuous function. -/
theorem ext_lemma {X : Type*} [TopologicalSpace X] [RegularSpace X] (S C0 C1 : Set X)
    (hS : IsLindelof Sᶜ) (h0 : IsClosed C0) (h1 : IsClosed C1) (hd : Disjoint C0 C1)
    (hcl : closure S ⊆ interior C0 ∪ interior C1) :
    ∃ f : X → ℝ, Continuous f ∧ EqOn f 0 C0 ∧ EqOn f 1 C1 := by
  classical
  have : LindelofSpace ↥(Sᶜ) := isLindelof_iff_lindelofSpace.1 hS
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed
    (h0.preimage (continuous_subtype_val (p := fun y => y ∈ Sᶜ)))
    (h1.preimage (continuous_subtype_val (p := fun y => y ∈ Sᶜ)))
    (hd.preimage (Subtype.val : ↥(Sᶜ) → X))
  let g2 : X → ℝ := fun y => if h : y ∈ Sᶜ then g ⟨y, h⟩ else 0
  have hg2c : ContinuousOn g2 Sᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Sᶜ.domRestrict g2 = g := by
      funext y
      exact dif_pos y.2
    rw [this]
    exact g.continuous
  have hd2 : ∀ y, y ∈ C0 → y ∈ C1 → False := fun y a b => Set.disjoint_left.1 hd a b
  have hv0 : ∀ y (hy : y ∈ Sᶜ), y ∈ C0 → g ⟨y, hy⟩ = 0 := fun y hy hc => hg0 hc
  have hv1 : ∀ y (hy : y ∈ Sᶜ), y ∈ C1 → g ⟨y, hy⟩ = 1 := fun y hy hc => hg1 hc
  refine ⟨fun x => if x ∈ interior C0 then 0 else if x ∈ interior C1 then 1 else g2 x,
    ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx0 : x ∈ interior C0
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isOpen_interior.mem_nhds hx0] with y hy
      simp [hy]
    by_cases hx1 : x ∈ interior C1
    · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
      filter_upwards [isOpen_interior.mem_nhds hx1] with y hy
      have : y ∉ interior C0 := fun h => hd2 y (interior_subset h) (interior_subset hy)
      simp [hy, this]
    have hxS : x ∉ closure S := fun h => (hcl h).elim hx0 hx1
    have hnh : (closure S)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hxS
    have hca : ContinuousAt g2 x :=
      hg2c.continuousAt (mem_of_superset hnh (compl_subset_compl.2 subset_closure))
    refine hca.congr ?_
    filter_upwards [hnh] with y hy
    have hyS : y ∈ Sᶜ := fun h => hy (subset_closure h)
    have hgy : g2 y = g ⟨y, hyS⟩ := dif_pos hyS
    by_cases a : y ∈ interior C0
    · rw [if_pos a, hgy, hv0 y hyS (interior_subset a)]
    · rw [if_neg a]
      by_cases b : y ∈ interior C1
      · rw [if_pos b, hgy, hv1 y hyS (interior_subset b)]
      · rw [if_neg b]
  · intro x hx
    show (if x ∈ interior C0 then (0 : ℝ) else if x ∈ interior C1 then 1 else g2 x) = 0
    by_cases a : x ∈ interior C0
    · rw [if_pos a]
    · have b : x ∉ interior C1 := fun h => hd2 x hx (interior_subset h)
      have hxS : x ∈ Sᶜ := fun h => (hcl (subset_closure h)).elim a b
      rw [if_neg a, if_neg b]
      show g2 x = 0
      rw [show g2 x = g ⟨x, hxS⟩ from dif_pos hxS, hv0 x hxS hx]
  · intro x hx
    show (if x ∈ interior C0 then (0 : ℝ) else if x ∈ interior C1 then 1 else g2 x) = 1
    have a : x ∉ interior C0 := fun h => hd2 x (interior_subset h) hx
    rw [if_neg a]
    by_cases b : x ∈ interior C1
    · rw [if_pos b]
    · have hxS : x ∈ Sᶜ := fun h => (hcl (subset_closure h)).elim a b
      rw [if_neg b]
      show g2 x = 1
      rw [show g2 x = g ⟨x, hxS⟩ from dif_pos hxS, hv1 x hxS hx]

/-- The abstract core: a `T₃` extension by finitely many points of a space `P` with the
listed properties of the plank is completely regular. -/
theorem core {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [T3Space X]
    (A B : Set P) (hBl : IsLindelof Bᶜ) (hBo : ∀ x : P, IsOpen (Bᶜ ∪ {x}))
    (h2 : ∀ D : Set P, IsClosed D → Disjoint D A →
      ∃ Z : Set P, Z.Countable ∧ ∀ U : Set P, IsOpen U → U ⊆ D → U ∩ B ⊆ Z)
    (h3 : ∀ U : Set P, IsOpen U → (U ∩ A).Infinite → (B \ closure U).Countable)
    (e : P → X) (he : IsOpenEmbedding e) (hF : (range e)ᶜ.Finite) :
    CompletelyRegularSpace X := by
  classical
  have hinj := he.injective
  have hclS : ∀ T : Set P, T ⊆ B → closure (e '' T) ⊆ e '' T ∪ (range e)ᶜ := by
    intro T hT y hy
    by_cases hyF : y ∈ (range e)ᶜ
    · exact Or.inr hyF
    · left
      obtain ⟨x, rfl⟩ : y ∈ range e := not_not.1 hyF
      have ho : IsOpen (e '' (Bᶜ ∪ {x})) := he.isOpenMap _ (hBo x)
      obtain ⟨z, ⟨w, hw, rfl⟩, ⟨t, ht, hte⟩⟩ := mem_closure_iff.1 hy _ ho ⟨x, Or.inr rfl, rfl⟩
      have : t = w := hinj hte
      subst this
      rcases hw with hw | hw
      · exact absurd (hT ht) hw
      · rw [mem_singleton_iff] at hw
        subst hw
        exact ⟨_, ht, rfl⟩
  have hlind : ∀ Z : Set P, Z.Countable → IsLindelof (e '' (B \ Z))ᶜ := by
    intro Z hZ
    have : (e '' (B \ Z))ᶜ = (range e)ᶜ ∪ e '' (Bᶜ ∪ Z) := by
      ext y
      constructor
      · intro hy
        by_cases hyF : y ∈ (range e)ᶜ
        · exact Or.inl hyF
        · obtain ⟨x, rfl⟩ : y ∈ range e := not_not.1 hyF
          right
          refine ⟨x, ?_, rfl⟩
          by_contra hx
          exact hy ⟨x, ⟨by_contra fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩, rfl⟩
      · rintro (hy | ⟨x, hx, rfl⟩) ⟨w, hw, hwe⟩
        · exact hy ⟨w, hwe⟩
        · have := hinj hwe
          subst this
          rcases hx with hx | hx
          · exact hx hw.1
          · exact hw.2 hx
    rw [this]
    exact hF.isLindelof.union ((hBl.union hZ.isLindelof).image he.continuous)
  have fin : ∀ (x0 : X) (K C0 C1 : Set X) (Z : Set P), (range e)ᶜ ⊆ {x0} ∪ K → IsClosed C0 →
      IsClosed C1 → Disjoint C0 C1 → x0 ∈ interior C0 → K ⊆ interior C1 → Z.Countable →
      e '' (B \ Z) ⊆ interior C0 ∪ interior C1 →
      ∃ f : X → ℝ, Continuous f ∧ f x0 = 0 ∧ EqOn f 1 K := by
    intro x0 K C0 C1 Z hFK h0 h1 hd hx0 hK hZ hS
    obtain ⟨f, hf, hf0, hf1⟩ := ext_lemma (e '' (B \ Z)) C0 C1 (hlind Z hZ) h0 h1 hd (by
      intro y hy
      rcases hclS _ sdiff_subset hy with h | h
      · exact hS h
      · rcases hFK h with h | h
        · rw [mem_singleton_iff] at h
          subst h
          exact Or.inl hx0
        · exact Or.inr (hK h))
    exact ⟨f, hf, hf0 (interior_subset hx0), fun y hy => hf1 (interior_subset (hK hy))⟩
  have hint : ∀ N : Set X, IsClosed N → Nᶜ ⊆ interior (interior N)ᶜ := by
    intro N hN
    rw [interior_compl]
    exact compl_subset_compl.2 (closure_minimal interior_subset hN)
  have hreg : ∀ (x : X) (O : Set X), O ∈ 𝓝 x → ∃ N : Set X, N ∈ 𝓝 x ∧ IsClosed N ∧ N ⊆ O := by
    intro x O hO
    obtain ⟨N, ⟨hN, hNc⟩, hNO⟩ := (closed_nhds_basis x).mem_iff.1 hO
    exact ⟨N, hN, hNc, hNO⟩
  refine ⟨fun x0 K0 hK0 hx0K => ?_⟩
  suffices h : ∃ f : X → ℝ, Continuous f ∧ f x0 = 0 ∧ EqOn f 1 K0 by
    obtain ⟨f, hf, hf0, hf1⟩ := h
    refine ⟨fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (f x), continuous_projIcc.comp hf, ?_, ?_⟩
    · show Set.projIcc (0 : ℝ) 1 zero_le_one (f x0) = 0
      rw [hf0]
      exact Set.projIcc_left _
    · intro y hy
      show Set.projIcc (0 : ℝ) 1 zero_le_one (f y) = 1
      rw [hf1 hy]
      exact Set.projIcc_right _
  have hKc : IsClosed (K0 ∪ ((range e)ᶜ \ {x0})) := hK0.union (hF.subset sdiff_subset).isClosed
  have hx0K2 : x0 ∉ K0 ∪ ((range e)ᶜ \ {x0}) := by
    rintro (h | h)
    · exact hx0K h
    · exact h.2 rfl
  have hFK : (range e)ᶜ ⊆ {x0} ∪ (K0 ∪ ((range e)ᶜ \ {x0})) := by
    intro y hy
    by_cases h : y = x0
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hy, h⟩)
  suffices h : ∃ f : X → ℝ, Continuous f ∧ f x0 = 0 ∧ EqOn f 1 (K0 ∪ ((range e)ᶜ \ {x0})) by
    obtain ⟨f, hf, hf0, hf1⟩ := h
    exact ⟨f, hf, hf0, fun y hy => hf1 (Or.inl hy)⟩
  generalize K0 ∪ ((range e)ᶜ \ {x0}) = K at hKc hx0K2 hFK ⊢
  have T1 : ∀ (N1 : Set X) (Z : Set P), N1 ∈ 𝓝 x0 → IsClosed N1 → Disjoint N1 K → Z.Countable →
      Disjoint (e '' (B \ Z)) (interior N1) →
      ∃ f : X → ℝ, Continuous f ∧ f x0 = 0 ∧ EqOn f 1 K := by
    intro N1 Z hN1 hN1c hN1K hZ hdis
    obtain ⟨N2, hN2, hN2c, hN2s⟩ := hreg x0 (interior N1) (interior_mem_nhds.2 hN1)
    obtain ⟨N3, hN3, hN3c, hN3s⟩ := hreg x0 (interior N2) (interior_mem_nhds.2 hN2)
    refine fin x0 K N3 (interior N2)ᶜ Z hFK hN3c isOpen_interior.isClosed_compl
      (disjoint_compl_right.mono_left hN3s) (mem_interior_iff_mem_nhds.2 hN3) ?_ hZ ?_
    · intro y hy
      apply hint N2 hN2c
      intro h
      exact disjoint_left.1 hN1K (interior_subset (hN2s h)) hy
    · intro y hy
      right
      apply hint N2 hN2c
      intro h
      exact disjoint_left.1 hdis hy (hN2s h)
  by_cases hxr : x0 ∈ range e
  · obtain ⟨x, rfl⟩ := hxr
    have hO : (Kᶜ ∩ e '' (Bᶜ ∪ {x})) ∈ 𝓝 (e x) :=
      (hKc.isOpen_compl.inter (he.isOpenMap _ (hBo x))).mem_nhds ⟨hx0K2, x, Or.inr rfl, rfl⟩
    obtain ⟨N1, hN1, hN1c, hN1s⟩ := hreg _ _ hO
    refine T1 N1 {x} hN1 hN1c ?_ (countable_singleton x) ?_
    · exact disjoint_left.2 fun y hy hyK => (hN1s hy).1 hyK
    · refine disjoint_left.2 ?_
      rintro _ ⟨w, hw, rfl⟩ hy
      obtain ⟨w2, hw2, hwe⟩ := (hN1s (interior_subset hy)).2
      have := hinj hwe
      subst this
      rcases hw2 with h | h
      · exact h hw.1
      · exact hw.2 h
  · by_cases hxA : x0 ∈ closure (e '' A)
    · obtain ⟨N1, hN1, hN1c, hN1s⟩ := hreg x0 Kᶜ (hKc.isOpen_compl.mem_nhds hx0K2)
      obtain ⟨N2, hN2, hN2c, hN2s⟩ := hreg x0 (interior N1) (interior_mem_nhds.2 hN1)
      obtain ⟨N3, hN3, hN3c, hN3s⟩ := hreg x0 (interior N2) (interior_mem_nhds.2 hN2)
      have hU : IsOpen (e ⁻¹' interior N3) := isOpen_interior.preimage he.continuous
      have hinf : ((e ⁻¹' interior N3) ∩ A).Infinite := by
        intro hfin
        have hc : IsClosed (e '' ((e ⁻¹' interior N3) ∩ A)) := (hfin.image e).isClosed
        have hO : (interior N3 \ e '' ((e ⁻¹' interior N3) ∩ A)) ∈ 𝓝 x0 :=
          (isOpen_interior.sdiff hc).mem_nhds
            ⟨mem_interior_iff_mem_nhds.2 hN3, fun ⟨w, _, hw⟩ => hxr ⟨w, hw⟩⟩
        obtain ⟨y, hy, ⟨a, ha, rfl⟩⟩ := mem_closure_iff_nhds.1 hxA _ hO
        exact hy.2 ⟨a, ⟨hy.1, ha⟩, rfl⟩
      have hZ := h3 _ hU hinf
      refine fin x0 K N2 (interior N1)ᶜ _ hFK hN2c isOpen_interior.isClosed_compl
        (disjoint_compl_right.mono_left hN2s) (mem_interior_iff_mem_nhds.2 hN2) ?_ hZ ?_
      · intro y hy
        apply hint N1 hN1c
        intro h
        exact hN1s h hy
      · rintro _ ⟨b, hb, rfl⟩
        left
        have hbc : b ∈ closure (e ⁻¹' interior N3) := by_contra fun h => hb.2 ⟨hb.1, h⟩
        apply hN3s
        have h1 : e b ∈ closure (interior N3) :=
          map_mem_closure he.continuous hbc (fun z hz => hz)
        exact closure_minimal interior_subset hN3c h1
    · have hO : Kᶜ ∩ (closure (e '' A))ᶜ ∈ 𝓝 x0 :=
        (hKc.isOpen_compl.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hx0K2, hxA⟩
      obtain ⟨N1, hN1, hN1c, hN1s⟩ := hreg _ _ hO
      obtain ⟨Z, hZ, hZU⟩ := h2 (e ⁻¹' N1) (hN1c.preimage he.continuous)
        (disjoint_left.2 fun a ha haA => (hN1s ha).2 (subset_closure ⟨a, haA, rfl⟩))
      refine T1 N1 Z hN1 hN1c (disjoint_left.2 fun y hy hyK => (hN1s hy).1 hyK) hZ ?_
      refine disjoint_left.2 ?_
      rintro _ ⟨b, hb, rfl⟩ hy
      exact hb.2 (hZU (e ⁻¹' interior N1) (isOpen_interior.preimage he.continuous)
        (preimage_mono interior_subset) ⟨hy, hb.1⟩)

/-- Points of the plank are determined by their coordinates. -/
theorem pext (z w : Plank) (hx : z.x = w.x) (hy : z.y = w.y) : z = w := by
  obtain ⟨a, b, m⟩ := z
  obtain ⟨c, d, m2⟩ := w
  dsimp only at hx hy
  subst hx
  subst hy
  rfl

theorem y_ne (n : ℕ) (hn : 0 < n) : (1 / (n : ℝ)) ≠ 0 := by positivity

theorem B_range (z : Plank) (hz : z.y = 0) : 0 < z.x ∧ z.x < 1 := by
  rcases z.mem with h | ⟨n, hn, hy, -, -⟩
  · exact h.2
  · exact absurd (hy.symm.trans hz) (y_ne n hn)

/-- The two properties of open sets of the plank that the proof uses. -/
def good (U : Set Plank) : Prop :=
  (∀ z ∈ U, z.x = 0 → {w : Plank | w.y = z.y ∧ w ∉ U}.Finite) ∧
  (∀ z ∈ U, z.y = 0 → ∃ i : ℕ, ∀ w : Plank, w.x = z.x →
    (∃ n : ℕ, i < n ∧ w.y = 1 / (n : ℝ)) → w ∈ U)

theorem open_good (U : Set Plank) (hU : @IsOpen Plank plankTopology U) : good U := by
  change TopologicalSpace.GenerateOpen basicOpens U at hU
  induction hU with
  | basic s hs =>
    rcases hs with ⟨z0, hx0, hy0, rfl⟩ | ⟨n, F, hn, hF, h0F, rfl⟩ | ⟨a, i, ha, ha1, rfl⟩
    · refine ⟨fun z hz hzx => ?_, fun z hz hzy => ?_⟩
      · rw [mem_singleton_iff] at hz
        subst hz
        exact absurd hzx hx0
      · rw [mem_singleton_iff] at hz
        subst hz
        exact absurd hzy hy0
    · refine ⟨fun z hz hzx => ?_, fun z hz hzy => ?_⟩
      · apply Set.Finite.of_finite_image (f := Plank.x) (hF.subset ?_) ?_
        · rintro _ ⟨w, ⟨hwy, hwU⟩, rfl⟩
          by_contra hwF
          exact hwU ⟨hwy.trans hz.1, hwF⟩
        · intro w hw w2 hw2 hxx
          exact pext w w2 hxx (hw.1.trans hw2.1.symm)
      · exact absurd (hz.1.symm.trans hzy) (y_ne n hn)
    · refine ⟨fun z hz hzx => ?_,
        fun z hz hzy => ⟨i, fun w hwx hwn => ⟨hwx.trans hz.1, Or.inr hwn⟩⟩⟩
      exact absurd (hz.1.symm.trans hzx) (ne_of_gt ha)
  | univ =>
    exact ⟨fun z _ _ => finite_empty.subset (fun w hw => hw.2 trivial),
      fun z _ _ => ⟨0, fun w _ _ => trivial⟩⟩
  | inter s t _ _ ihs iht =>
    refine ⟨fun z hz hzx => ?_, fun z hz hzy => ?_⟩
    · refine ((ihs.1 z hz.1 hzx).union (iht.1 z hz.2 hzx)).subset ?_
      rintro w ⟨hwy, hw⟩
      by_cases h : w ∈ s
      · exact Or.inr ⟨hwy, fun h2 => hw ⟨h, h2⟩⟩
      · exact Or.inl ⟨hwy, h⟩
    · obtain ⟨i, hi⟩ := ihs.2 z hz.1 hzy
      obtain ⟨j, hj⟩ := iht.2 z hz.2 hzy
      refine ⟨max i j, fun w hwx hwn => ?_⟩
      obtain ⟨n, hn, hwn⟩ := hwn
      exact ⟨hi w hwx ⟨n, lt_of_le_of_lt (le_max_left _ _) hn, hwn⟩,
        hj w hwx ⟨n, lt_of_le_of_lt (le_max_right _ _) hn, hwn⟩⟩
  | sUnion S _ ih =>
    refine ⟨fun z hz hzx => ?_, fun z hz hzy => ?_⟩
    · obtain ⟨s, hs, hzs⟩ := hz
      refine ((ih s hs).1 z hzs hzx).subset ?_
      rintro w ⟨hwy, hw⟩
      exact ⟨hwy, fun h => hw ⟨s, hs, h⟩⟩
    · obtain ⟨s, hs, hzs⟩ := hz
      obtain ⟨i, hi⟩ := (ih s hs).2 z hzs hzy
      exact ⟨i, fun w hwx hwn => ⟨s, hs, hi w hwx hwn⟩⟩

theorem basic_open (U : Set Plank) (h : U ∈ basicOpens) : @IsOpen Plank plankTopology U :=
  TopologicalSpace.GenerateOpen.basic U h

/-- The line `L_n`. -/
def lvl (n : ℕ) : Set Plank := {w | w.y = 1 / (n : ℝ)}

/-- The bottom line `L_0`. -/
def Bs : Set Plank := {z | z.y = 0}

/-- The points `(0, 1/n)`. -/
def As : Set Plank := {z | z.x = 0}

theorem lvl_open (n : ℕ) (hn : 0 < n) : @IsOpen Plank plankTopology (lvl n) := by
  refine basic_open _ (Or.inr (Or.inl ⟨n, ∅, hn, finite_empty, fun h => h, ?_⟩))
  ext w
  simp [lvl]

theorem lvl_compact (n : ℕ) (hn : 0 < n) : @IsCompact Plank plankTopology (lvl n) := by
  let := plankTopology
  refine compact_of_cofinite (lvl n)
    ⟨0, 1 / (n : ℝ), Or.inr ⟨n, hn, rfl, le_rfl, zero_lt_one⟩⟩ rfl ?_
  intro U hU h0
  exact ((open_good U hU).1 _ h0 rfl).subset (fun w hw => ⟨hw.1, hw.2⟩)

theorem Bc_eq : (Bsᶜ : Set Plank) = ⋃ n : ℕ, lvl (n + 1) := by
  ext z
  simp only [mem_compl_iff, mem_iUnion, Bs, lvl, mem_ofPred_eq]
  constructor
  · intro hz
    rcases z.mem with h | ⟨n, hn, hy, -, -⟩
    · exact absurd h.1 hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hn)
      exact ⟨m, hy⟩
  · rintro ⟨n, hn⟩ hz
    exact y_ne (n + 1) (Nat.succ_pos n) (hn.symm.trans hz)

theorem Bc_isOpen : @IsOpen Plank plankTopology Bsᶜ := by
  let := plankTopology
  rw [Bc_eq]
  exact isOpen_iUnion (fun n => lvl_open (n + 1) (Nat.succ_pos n))

theorem Bc_lind : @IsLindelof Plank plankTopology Bsᶜ := by
  let := plankTopology
  rw [Bc_eq]
  exact isLindelof_iUnion (fun n => (lvl_compact (n + 1) (Nat.succ_pos n)).isLindelof)

theorem Bc_open (x : Plank) : @IsOpen Plank plankTopology (Bsᶜ ∪ {x}) := by
  let := plankTopology
  by_cases hx : x ∈ Bs
  · have hr := B_range x hx
    have hcol : IsOpen {z : Plank | z.x = x.x ∧ (z.y = 0 ∨ ∃ n : ℕ, 0 < n ∧ z.y = 1 / (n : ℝ))} :=
      basic_open _ (Or.inr (Or.inr ⟨x.x, 0, hr.1, hr.2, rfl⟩))
    have : Bsᶜ ∪ {x} =
        Bsᶜ ∪ {z : Plank | z.x = x.x ∧ (z.y = 0 ∨ ∃ n : ℕ, 0 < n ∧ z.y = 1 / (n : ℝ))} := by
      ext z
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · rw [mem_singleton_iff] at h
          subst h
          exact Or.inr ⟨rfl, Or.inl hx⟩
      · rintro (h | ⟨hzx, hzy⟩)
        · exact Or.inl h
        · by_cases hz : z ∈ Bs
          · exact Or.inr (pext z x hzx ((hz : z.y = 0).trans (hx : x.y = 0).symm))
          · exact Or.inl hz
    rw [this]
    exact Bc_isOpen.union hcol
  · have : Bsᶜ ∪ {x} = Bsᶜ := union_eq_self_of_subset_right (singleton_subset_iff.2 hx)
    rw [this]
    exact Bc_isOpen

theorem ctb (E : Set Plank) (hE : E.Countable) :
    {b : Plank | b ∈ Bs ∧ ∃ w ∈ E, w.x = b.x}.Countable := by
  refine Set.MapsTo.countable_of_injOn (f := Plank.x) (t := Plank.x '' E) ?_ ?_ (hE.image _)
  · rintro b ⟨-, w, hw, hwx⟩
    exact ⟨w, hw, hwx⟩
  · intro b hb b2 hb2 h
    exact pext b b2 h ((hb.1 : b.y = 0).trans (hb2.1 : b2.y = 0).symm)

theorem plank_h2 (D : Set Plank) (hD : @IsClosed Plank plankTopology D) (hDA : Disjoint D As) :
    ∃ Z : Set Plank, Z.Countable ∧
      ∀ U : Set Plank, @IsOpen Plank plankTopology U → U ⊆ D → U ∩ Bs ⊆ Z := by
  let := plankTopology
  have hg := open_good Dᶜ hD.isOpen_compl
  have hE : (D ∩ Bsᶜ).Countable := by
    rw [Bc_eq, inter_iUnion]
    refine countable_iUnion (fun n => Set.Finite.countable ?_)
    refine (hg.1 ⟨0, 1 / ((n + 1 : ℕ) : ℝ),
      Or.inr ⟨n + 1, Nat.succ_pos n, rfl, le_rfl, zero_lt_one⟩⟩ ?_ rfl).subset ?_
    · intro h
      exact disjoint_left.1 hDA h rfl
    · rintro w ⟨hwD, hwl⟩
      exact ⟨hwl, fun h => h hwD⟩
  refine ⟨_, ctb _ hE, ?_⟩
  rintro U hU hUD b ⟨hbU, hbB⟩
  obtain ⟨i, hi⟩ := (open_good U hU).2 b hbU hbB
  have hr := B_range b hbB
  refine ⟨hbB, ⟨b.x, 1 / ((i + 1 : ℕ) : ℝ),
    Or.inr ⟨i + 1, Nat.succ_pos i, rfl, hr.1.le, hr.2⟩⟩,
    ⟨hUD (hi _ rfl ⟨i + 1, Nat.lt_succ_self i, rfl⟩), ?_⟩, rfl⟩
  exact y_ne (i + 1) (Nat.succ_pos i)

theorem plank_h3 (U : Set Plank) (hU : @IsOpen Plank plankTopology U)
    (hinf : (U ∩ As).Infinite) : (Bs \ @closure Plank plankTopology U).Countable := by
  let := plankTopology
  have hg := open_good U hU
  have hE : (⋃ n : ℕ, {w : Plank | w.y = 1 / (n : ℝ) ∧ w ∉ U ∧
      ∃ a ∈ U, a.x = 0 ∧ a.y = 1 / (n : ℝ)}).Countable := by
    refine countable_iUnion (fun n => Set.Finite.countable ?_)
    by_cases h : ∃ a ∈ U, a.x = 0 ∧ a.y = 1 / (n : ℝ)
    · obtain ⟨a, haU, hax, hay⟩ := h
      exact (hg.1 a haU hax).subset (fun w hw => ⟨hw.1.trans hay.symm, hw.2.1⟩)
    · exact finite_empty.subset (fun w hw => h hw.2.2)
  refine (ctb _ hE).mono ?_
  rintro b ⟨hbB, hbc⟩
  refine ⟨hbB, ?_⟩
  by_contra hno
  apply hbc
  rw [mem_closure_iff]
  intro V hV hbV
  obtain ⟨i, hi⟩ := (open_good V hV).2 b hbV hbB
  have hfin : {a : Plank | a.x = 0 ∧ ∃ n : ℕ, n ≤ i ∧ a.y = 1 / (n : ℝ)}.Finite := by
    have hsub : {a : Plank | a.x = 0 ∧ ∃ n : ℕ, n ≤ i ∧ a.y = 1 / (n : ℝ)} ⊆
        ⋃ n ∈ (Finset.range (i + 1) : Set ℕ), {a : Plank | a.x = 0 ∧ a.y = 1 / (n : ℝ)} := by
      rintro a ⟨hax, n, hn, hay⟩
      exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) ⟨hax, hay⟩
    refine (Set.Finite.biUnion (Finset.finite_toSet _)
      (fun n _ => Set.Subsingleton.finite ?_)).subset hsub
    intro a ha a2 ha2
    exact pext a a2 (ha.1.trans ha2.1.symm) (ha.2.trans ha2.2.symm)
  obtain ⟨a, ⟨haU, haA⟩, hna⟩ := (hinf.sdiff hfin).nonempty
  rcases a.mem with h | ⟨n, hn, hay, -, -⟩
  · exact absurd haA (ne_of_gt h.2.1)
  · have hin : i < n := by
      by_contra hle
      exact hna ⟨haA, n, not_lt.1 hle, hay⟩
    have hr := B_range b hbB
    refine ⟨⟨b.x, 1 / (n : ℝ), Or.inr ⟨n, hn, rfl, hr.1.le, hr.2⟩⟩,
      hi _ rfl ⟨n, hin, rfl⟩, ?_⟩
    by_contra hwU
    exact hno ⟨⟨b.x, 1 / (n : ℝ), Or.inr ⟨n, hn, rfl, hr.1.le, hr.2⟩⟩,
      mem_iUnion.2 ⟨n, rfl, hwU, a, haU, haA, hay⟩, rfl⟩

/-- The plank is a `T₀` space. -/
theorem plank_insep (a b : Plank) (h : @Inseparable Plank plankTopology a b) : a = b := by
  let := plankTopology
  have key : ∀ U : Set Plank, IsOpen U → (a ∈ U ↔ b ∈ U) := fun U hU => h.mem_open_iff hU
  by_contra hab
  have hb : b ∉ Bs := by
    rcases (key _ (Bc_open a)).1 (Or.inr rfl) with h1 | h1
    · exact h1
    · exact absurd (h1 : b = a).symm hab
  have ha : a ∉ Bs := by
    rcases (key _ (Bc_open b)).2 (Or.inr rfl) with h1 | h1
    · exact h1
    · exact absurd (h1 : a = b) hab
  have hax : a.x = 0 := by
    by_contra h1
    exact hab ((key {a} (basic_open _ (Or.inl ⟨a, h1, ha, rfl⟩))).1 rfl).symm
  have hbx : b.x = 0 := by
    by_contra h1
    exact hab ((key {b} (basic_open _ (Or.inl ⟨b, h1, hb, rfl⟩))).2 rfl)
  rcases a.mem with h1 | ⟨n, hn, hay, -, -⟩
  · exact ha h1.1
  · have hbl : b ∈ lvl n := (key _ (lvl_open n hn)).1 hay
    exact hab (pext a b (hax.trans hbx.symm) (hay.trans hbl.symm))

end OMA.P_mo_405182

open OMA.S_mo_405182 OMA.P_mo_405182 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405182.main) := by
  rintro ⟨t, hemb, hreg, hncr⟩
  apply hncr
  let : TopologicalSpace (Plank ⊕ Fin 2) := t
  have : RegularSpace (Plank ⊕ Fin 2) := hreg
  have hcr : CompletelyRegularSpace (SeparationQuotient (Plank ⊕ Fin 2)) := by
    refine @core Plank (SeparationQuotient (Plank ⊕ Fin 2)) plankTopology _ _ As Bs
      Bc_lind Bc_open plank_h2 plank_h3 (SeparationQuotient.mk ∘ Sum.inl) ?_ ?_
    · let := plankTopology
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (SeparationQuotient.continuous_mk.comp hemb.continuous) ?_
        (SeparationQuotient.isOpenMap_mk.comp hemb.isOpenMap)
      intro a b hab
      exact plank_insep a b
        (hemb.isInducing.inseparable_iff.1 (SeparationQuotient.mk_eq_mk.1 hab))
    · refine ((Set.finite_range (Sum.inr : Fin 2 → Plank ⊕ Fin 2)).image
        SeparationQuotient.mk).subset ?_
      intro y hy
      obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk y
      rcases x with a | i
      · exact absurd ⟨a, rfl⟩ hy
      · exact ⟨_, ⟨i, rfl⟩, rfl⟩
  exact SeparationQuotient.isInducing_mk.completelyRegularSpace
