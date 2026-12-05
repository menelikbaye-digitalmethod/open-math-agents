import OMAStatements.S_mo_206696

/-
Crux. For every topological space X, every x : X, every sequence p : ℕ → X,
and every family γ : ∀ n : ℕ, Path (p n) (p (n + 1)), if for every
neighborhood U of x there exists N : ℕ such that for all n ≥ N and every
t : unitInterval, γ n t ∈ U, then Joined x (p 0).
This gives a path to a vertex outside the arrow class of all the p n.
-/

open Set Filter Topology CategoryTheory OMA.S_mo_206696

private lemma joined_of_convergent_paths {X : Type*} [TopologicalSpace X]
    (x : X) (p : ℕ → X) (γ : ∀ n : ℕ, Path (p n) (p (n + 1)))
    (hγ : ∀ U ∈ 𝓝 x, ∃ N : ℕ, ∀ n ≥ N, ∀ t : unitInterval, γ n t ∈ U) :
    Joined x (p 0) := by
  classical
  let a (n : ℕ) : ℝ := (1 / 2) ^ n
  have hpos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hanti : StrictAnti a := pow_right_strictAnti₀ (by norm_num) (by norm_num)
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let J (n : ℕ) : Set unitInterval := Subtype.val ⁻¹' Icc (a (n + 1)) (a n)
  have hcover (t : unitInterval) (ht : 0 < (t : ℝ)) : ∃ n, t ∈ J n := by
    obtain ⟨n, hn, hn'⟩ :=
      exists_nat_pow_near_of_lt_one ht t.2.2 (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
    exact ⟨n, hn.le, hn'⟩
  let F (n : ℕ) (t : unitInterval) : X :=
    (γ n).extend ((a n - (t : ℝ)) / (a n - a (n + 1)))
  have hF (n : ℕ) : Continuous (F n) :=
    (γ n).continuous_extend.comp
      ((continuous_const.sub continuous_subtype_val).div_const _)
  have hleft (n : ℕ) (t : unitInterval) (ht : (t : ℝ) = a (n + 1)) :
      F n t = p (n + 1) := by
    simp [F, ht, (sub_ne_zero.mpr (hanti (Nat.lt_succ_self n)).ne')]
  have hright (n : ℕ) (t : unitInterval) (ht : (t : ℝ) = a n) :
      F n t = p n := by
    simp [F, ht]
  have hagree (i j : ℕ) (t : unitInterval) (hi : t ∈ J i) (hj : t ∈ J j) :
      F i t = F j t := by
    have forward (n m : ℕ) (hnm : n < m) (hn : t ∈ J n) (hm : t ∈ J m) :
        F n t = F m t := by
      have hnm' : n + 1 ≤ m := hnm
      have hn' : a (n + 1) ≤ (t : ℝ) := hn.1
      have hm' : (t : ℝ) ≤ a m := hm.2
      have he : n + 1 = m := le_antisymm hnm' (hanti.le_iff_ge.mp (hn'.trans hm'))
      subst m
      have ht : (t : ℝ) = a (n + 1) := le_antisymm hm' hn'
      exact (hleft n t ht).trans (hright (n + 1) t ht).symm
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact forward i j hij hi hj
    · rfl
    · exact (forward j i hji hj hi).symm
  let g (t : unitInterval) : X :=
    if h : ∃ n, t ∈ J n then F h.choose t else x
  have hg (n : ℕ) (t : unitInterval) (ht : t ∈ J n) : g t = F n t := by
    have h : ∃ n, t ∈ J n := ⟨n, ht⟩
    simp only [g, dif_pos h]
    exact hagree _ _ _ h.choose_spec ht
  have hg0 : g 0 = x := by
    apply dif_neg
    rintro ⟨n, hn⟩
    exact (hpos (n + 1)).not_ge hn.1
  have hg1 : g 1 = p 0 := by
    have ht : (1 : unitInterval) ∈ J 0 := by
      change a 1 ≤ 1 ∧ (1 : ℝ) ≤ a 0
      norm_num [a]
    exact (hg 0 1 ht).trans (hright 0 1 (by norm_num [a]))
  refine ⟨⟨⟨g, continuous_iff_continuousAt.mpr ?_⟩, hg0, hg1⟩⟩
  intro t
  by_cases ht : t = 0
  · subst t
    show Tendsto g (𝓝 0) (𝓝 (g 0))
    rw [hg0]
    intro U hU
    change g ⁻¹' U ∈ 𝓝 0
    obtain ⟨N, hN⟩ := hγ U hU
    filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds
      (show ((0 : unitInterval) : ℝ) < a N from hpos N)] with y hy
    change (y : ℝ) < a N at hy
    change g y ∈ U
    by_cases hy0 : y = 0
    · simpa [hy0, hg0] using mem_of_mem_nhds hU
    have hyp : 0 < (y : ℝ) := lt_of_le_of_ne y.2.1
      (Ne.symm (fun h => hy0 (Subtype.ext h)))
    obtain ⟨n, hn⟩ := hcover y hyp
    have hindex : N ≤ n := by
      by_contra! hlt
      exact (not_lt_of_ge (hn.1.trans' (hanti.antitone (Nat.succ_le_of_lt hlt)))) hy
    rw [hg n y hn]
    have hr : range (γ n).extend ⊆ U := by
      rw [Path.extend_range]
      exact range_subset_iff.mpr (hN n hindex)
    exact hr (mem_range_self _)
  · have htp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1
      (Ne.symm (fun h => ht (Subtype.ext h)))
    obtain ⟨N, hN⟩ := ((ha.eventually (gt_mem_nhds htp)).exists_forall_of_atTop)
    let B : Set unitInterval := ⋃ n : Fin N, J n
    have hB : B ∈ 𝓝 t := by
      refine mem_of_superset
        ((isOpen_Ioi.preimage continuous_subtype_val).mem_nhds (hN N le_rfl)) ?_
      intro y hy
      change a N < (y : ℝ) at hy
      obtain ⟨n, hn⟩ := hcover y ((hpos N).trans hy)
      have hlt : n < N := by
        by_contra! hle
        exact (not_lt_of_ge (hn.2.trans (hanti.antitone hle))) hy
      exact mem_iUnion.mpr ⟨⟨n, hlt⟩, hn⟩
    have hcont : ContinuousOn g B :=
      (locallyFinite_of_finite (fun n : Fin N => J n)).continuousOn_iUnion
        (fun _ => isClosed_Icc.preimage continuous_subtype_val)
        (fun n => (hF n).continuousOn.congr (hg n))
    exact (hcont t (mem_of_mem_nhds hB)).continuousAt hB

universe u v

private def ratLabel (x : ULift.{u} ℚ) : Bool := decide (x.down = 0)

private def ratColor (x : ULift.{u} ℚ) : Discrete (ULift.{v} Bool) :=
  ⟨⟨ratLabel x⟩⟩

private abbrev RatCat := InducedCategory _ (@ratColor.{u, v})

private instance : TopologicalSpace RatCat.{u, v} :=
  inferInstanceAs (TopologicalSpace (ULift.{u} ℚ))

private instance (x y : RatCat.{u, v}) : Subsingleton (x ⟶ y) :=
  ⟨fun f g => InducedCategory.hom_ext (Subsingleton.elim f.hom g.hom)⟩

private abbrev ends (f : TotalArrow RatCat.{u, v}) : RatCat.{u, v} × RatCat.{u, v} :=
  (f.1, f.2.1)

private abbrev ratArrowTopology : TopologicalSpace (TotalArrow RatCat.{u, v}) :=
  TopologicalSpace.induced ends inferInstance

private def ratD : TopologicalCategory RatCat.{u, v} where
  arrowTopology := ratArrowTopology
  continuous_source := by
    let _ : TopologicalSpace (TotalArrow RatCat.{u, v}) := ratArrowTopology
    exact continuous_fst.comp (continuous_induced_dom (f := ends))
  continuous_target := by
    let _ : TopologicalSpace (TotalArrow RatCat.{u, v}) := ratArrowTopology
    exact continuous_snd.comp (continuous_induced_dom (f := ends))
  continuous_identity := continuous_induced_rng.mpr (continuous_id.prodMk continuous_id)
  continuous_composition := by
    let _ : TopologicalSpace (TotalArrow RatCat.{u, v}) := ratArrowTopology
    apply continuous_induced_rng.mpr
    have hc : Continuous (ends : TotalArrow RatCat.{u, v} → _) := continuous_induced_dom
    exact ((continuous_fst.comp hc).comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp hc).comp (continuous_snd.comp continuous_subtype_val))

private def q₀ : RatCat.{u, v} := ⟨0⟩

private def q (n : ℕ) : RatCat.{u, v} := ⟨((n : ℚ) + 1)⁻¹⟩

private lemma label_q (n : ℕ) : ratLabel (q.{u, v} n) = false := by
  apply decide_eq_false_iff_not.mpr
  change ((n : ℚ) + 1)⁻¹ ≠ 0
  positivity

private lemma tendsto_q : Tendsto (q.{u, v}) atTop (𝓝 q₀) := by
  have h : Tendsto (fun n : ℕ => ((n : ℚ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1 (f := fun n => (n : ℚ)⁻¹)).mpr
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℚ)))
  exact (continuous_uliftUp.tendsto 0).comp h

private def qArrow (n : ℕ) : TotalArrow RatCat.{u, v} :=
  ⟨q n, q (n + 1), InducedCategory.homMk (Discrete.eqToHom (by
    change ULift.up (ratLabel (q n)) = ULift.up (ratLabel (q (n + 1)))
    rw [label_q, label_q]))⟩

private def limitArrow : TotalArrow RatCat.{u, v} := ⟨q₀, q₀, 𝟙 q₀⟩

private def edge (f : TotalArrow RatCat.{u, v}) : NerveSpace ratD 1 :=
  WithTopology.toTopology _ (ComposableArrows.mk₁ f.2.2)

private lemma continuous_edge :
    Continuous[ratD.{u, v}.arrowTopology, _] edge := by
  let _ : TopologicalSpace (TotalArrow RatCat.{u, v}) := ratD.arrowTopology
  let _ : TopologicalSpace (ComposableArrows RatCat.{u, v} 1) := nerveTopology ratD 1
  have hc : Continuous (ends : TotalArrow RatCat.{u, v} → _) := continuous_induced_dom
  have hobj (i : Fin 2) :
      Continuous (fun f : TotalArrow RatCat.{u, v} => (ComposableArrows.mk₁ f.2.2).obj i) := by
    fin_cases i
    · exact continuous_fst.comp hc
    · exact continuous_snd.comp hc
  change Continuous (WithTopology.toTopology (nerveTopology ratD 1) ∘
    (fun f : TotalArrow RatCat.{u, v} => ComposableArrows.mk₁ f.2.2))
  refine (WithTopology.continuous_toTopology _).comp ?_
  let M (f : TotalArrow RatCat.{u, v}) := ComposableArrows.mk₁ f.2.2
  let objEval (F : ComposableArrows RatCat.{u, v} 1) := F.obj
  let arrEval (F : ComposableArrows RatCat.{u, v} 1)
      (ij : {ij : Fin 2 × Fin 2 // ij.1 ≤ ij.2}) : TotalArrow RatCat.{u, v} :=
    ⟨F.obj ij.1.1, F.obj ij.1.2, F.map (homOfLE ij.2)⟩
  have ho : Continuous[ratD.arrowTopology, TopologicalSpace.induced objEval inferInstance] M :=
    continuous_induced_rng.mpr (continuous_pi hobj)
  have ha : Continuous[ratD.arrowTopology, TopologicalSpace.induced arrEval inferInstance] M := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro ij
    exact (continuous_induced_rng (f := ends)).mpr ((hobj ij.1.1).prodMk (hobj ij.1.2))
  exact continuous_inf_rng.mpr ⟨ho, ha⟩

private lemma tendsto_edges :
    Tendsto (fun n => edge (qArrow.{u, v} n)) atTop (𝓝 (edge limitArrow)) := by
  let _ : TopologicalSpace (TotalArrow RatCat.{u, v}) := ratD.arrowTopology
  apply (continuous_edge.tendsto limitArrow).comp
  change Tendsto qArrow atTop
    (@nhds _ (TopologicalSpace.induced ends inferInstance) limitArrow)
  rw [nhds_induced, tendsto_comap_iff, nhds_prod_eq]
  exact tendsto_q.prodMk ((tendsto_add_atTop_iff_nat 1).mpr tendsto_q)

private noncomputable def realize {C : Type*} [TopologicalSpace C] [Category C]
    (D : TopologicalCategory C) {n : ℕ} (F : NerveSpace D n)
    (t : stdSimplex ℝ (Fin (n + 1))) : ClassifyingSpace D :=
  Quot.mk _ ⟨n, F, t⟩

private lemma continuous_realize {C : Type*} [TopologicalSpace C] [Category C]
    (D : TopologicalCategory C) (n : ℕ) :
    Continuous (fun p : NerveSpace D n × stdSimplex ℝ (Fin (n + 1)) => realize D p.1 p.2) := by
  change Continuous (Quot.mk (RealizationRelation D) ∘
    @Sigma.mk ℕ (fun k => NerveSpace D k × stdSimplex ℝ (Fin (k + 1))) n)
  exact continuous_quot_mk.comp (continuous_sigmaMk
    (σ := fun k => NerveSpace D k × stdSimplex ℝ (Fin (k + 1))))

private lemma realize_vertex {C : Type*} [TopologicalSpace C] [Category C]
    (D : TopologicalCategory C) {n : ℕ} (F : ComposableArrows C n) (i : Fin (n + 1)) :
    realize D (WithTopology.toTopology _ F) (stdSimplex.vertex i) = vertex D (F.obj i) := by
  let α : Fin 1 →o Fin (n + 1) := ⟨fun _ => i, monotone_const⟩
  have h : α.monotone.functor ⋙ F = ComposableArrows.mk₀ (F.obj i) :=
    ComposableArrows.ext (fun _ => rfl) (fun j hj => (Nat.not_lt_zero j hj).elim)
  have he := Quot.sound (RealizationRelation.reindex (D := D) α F
    (stdSimplex.vertex (0 : Fin 1)))
  simpa only [h, stdSimplex.map_vertex, show α 0 = i from rfl, realize, vertex] using he.symm

private lemma realize_limit (t : stdSimplex ℝ (Fin 2)) :
    realize ratD.{u, v} (edge limitArrow) t = vertex ratD q₀ := by
  let α : Fin 2 →o Fin 1 := ⟨fun _ => 0, monotone_const⟩
  have h : α.monotone.functor ⋙ ComposableArrows.mk₀ (q₀.{u, v}) =
      ComposableArrows.mk₁ (𝟙 q₀) := by
    refine ComposableArrows.ext ?_ ?_
    · intro i
      fin_cases i <;> rfl
    · intros
      apply Subsingleton.elim
  have he := Quot.sound (RealizationRelation.reindex (D := ratD.{u, v}) α
    (ComposableArrows.mk₀ (q₀.{u, v})) t)
  have ht : stdSimplex.map α t = stdSimplex.vertex (0 : Fin 1) := Subsingleton.elim _ _
  simpa only [h, ht, edge, limitArrow, vertex, realize] using he

private noncomputable def edgeSegment :
    Path (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) (stdSimplex.vertex (1 : Fin 2)) :=
  PathConnectedSpace.somePath _ _

private noncomputable def qPath (n : ℕ) :
    Path (vertex ratD.{u, v} (q n)) (vertex ratD (q (n + 1))) where
  toFun t := realize ratD (edge (qArrow n)) (edgeSegment t)
  continuous_toFun :=
    (continuous_realize ratD 1).comp (continuous_const.prodMk edgeSegment.continuous)
  source' := by
    change realize ratD (edge (qArrow n)) (edgeSegment 0) = _
    rw [edgeSegment.source]
    exact realize_vertex ratD (ComposableArrows.mk₁ (qArrow n).2.2) 0
  target' := by
    change realize ratD (edge (qArrow n)) (edgeSegment 1) = _
    rw [edgeSegment.target]
    exact realize_vertex ratD (ComposableArrows.mk₁ (qArrow n).2.2) 1

private lemma realization_joins :
    Joined (vertex ratD.{u, v} q₀) (vertex ratD (q 0)) := by
  apply joined_of_convergent_paths _ _ qPath
  intro U hU
  obtain ⟨W, hWU, hWo, hW⟩ := mem_nhds_iff.mp hU
  let f (p : NerveSpace ratD.{u, v} 1 × stdSimplex ℝ (Fin 2)) :=
    realize ratD p.1 p.2
  have hsubset : ({edge limitArrow} : Set (NerveSpace ratD.{u, v} 1)) ×ˢ univ ⊆ f ⁻¹' W := by
    rintro ⟨a, t⟩ ⟨ha, _⟩
    change a = edge limitArrow at ha
    subst a
    change realize ratD (edge limitArrow) t ∈ W
    rwa [realize_limit]
  obtain ⟨A, B, hAo, _, hA, hB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ
      (hWo.preimage (continuous_realize ratD 1)) hsubset
  obtain ⟨N, hN⟩ := (tendsto_edges.eventually
    (hAo.mem_nhds (hA (mem_singleton _)))).exists_forall_of_atTop
  refine ⟨N, ?_⟩
  intro n hn t
  apply hWU
  exact hAB (show (edge (qArrow n), edgeSegment t) ∈ A ×ˢ B from
    ⟨hN n hn, hB (mem_univ (edgeSegment t))⟩)

private def classLabel :
    Quot (arrowRelation (C := RatCat.{u, v})) → Bool :=
  Quot.lift (ZerothHomotopy.lift (fun x : RatCat.{u, v} => ratLabel x) (by
    intro x y p
    have h : x.down = y.down := by
      simpa only [p.source, p.target] using
        TotallyDisconnectedSpace.eq_of_continuous (fun t => (p t).down)
          (continuous_uliftDown.comp p.continuous) 0 1
    exact congrArg (fun r : ℚ => decide (r = 0)) h)) (by
      rintro _ _ ⟨f, rfl, rfl⟩
      exact congrArg ULift.down (Discrete.eq_of_hom f.2.2.hom))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206696.main) := by
  intro h
  obtain ⟨e, he⟩ := h RatCat ratD
  obtain ⟨p⟩ := realization_joins
  have hh := e.injective ((he q₀).trans ((ZerothHomotopy.sound p).trans (he (q 0)).symm))
  have hl := congrArg classLabel hh
  change ratLabel q₀ = ratLabel (q 0) at hl
  rw [label_q] at hl
  cases hl
