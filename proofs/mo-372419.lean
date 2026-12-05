import OMAStatements.S_mo_372419

private abbrev CounterEx : Type :=
  { p : ℝ × ℝ // 0 < p.2 ∨ (p.2 = 0 ∧ ∃ q : ℚ, (q : ℝ) = p.1) }

private lemma counterEx_baireSpace : BaireSpace CounterEx := by
  let U : Set CounterEx := { x | 0 < x.1.2 }
  have hU_open : IsOpen U := isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val)
  have hU_dense : Dense U := by
    rw [Metric.dense_iff]
    intro x r hr
    by_cases hx : 0 < x.1.2
    · exact ⟨x, by simpa [Metric.mem_ball, dist_self] using hr, hx⟩
    · have hx0 : x.1.2 = 0 := by
        rcases x.2 with h | ⟨h, _⟩
        · exact (hx h).elim
        · exact h
      refine ⟨⟨(x.1.1, r / 2), Or.inl (half_pos hr)⟩, ?_, half_pos hr⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
      simp only [hx0, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact max_lt hr (half_lt_self hr)
  let e : U ≃ₜ { p : ℝ × ℝ // 0 < p.2 } :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun p => ⟨⟨p.1, Or.inl p.2⟩, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _ }
  have hOpen_prod : IsOpen { p : ℝ × ℝ | 0 < p.2 } := isOpen_Ioi.preimage continuous_snd
  have hU_baire : BaireSpace U := by
    have : BaireSpace { p : ℝ × ℝ // 0 < p.2 } := hOpen_prod.baireSpace
    exact e.symm.baireSpace
  constructor
  intro f hf_open hf_dense
  have hg_open : ∀ n, IsOpen (((↑) : U → CounterEx) ⁻¹' f n) :=
    fun n => (hf_open n).preimage continuous_subtype_val
  have hg_dense : ∀ n, Dense (((↑) : U → CounterEx) ⁻¹' f n) :=
    fun n => (hf_dense n).preimage hU_open.isOpenEmbedding_subtypeVal.isOpenMap
  have hg_inter : Dense (⋂ n, ((↑) : U → CounterEx) ⁻¹' f n) :=
    hU_baire.baire_property _ hg_open hg_dense
  rw [dense_iff_inter_open]
  intro V hV_open hV_ne
  have hVU_ne : (((↑) : U → CounterEx) ⁻¹' V).Nonempty := by
    obtain ⟨x, hxV, hxU⟩ := hU_dense.inter_open_nonempty V hV_open hV_ne
    exact ⟨⟨x, hxU⟩, hxV⟩
  obtain ⟨u, huV, hu_inter⟩ :=
    hg_inter.inter_open_nonempty _ (hV_open.preimage continuous_subtype_val) hVU_ne
  exact ⟨u.1, huV, Set.mem_iInter.mpr fun n => Set.mem_iInter.mp hu_inter n⟩

private lemma baire_of_complete_subspace {X : Type} (D : MetricSpace X) (C : Set X)
    (hComp : @CompleteSpace X D.toUniformSpace)
    (hClosed : @IsClosed X D.toUniformSpace.toTopologicalSpace C) :
    @BaireSpace C (@instTopologicalSpaceSubtype X C D.toUniformSpace.toTopologicalSpace) := by
  let instD : MetricSpace X := D
  have instComp : CompleteSpace X := hComp
  have instCompC : CompleteSpace C := hClosed.completeSpace_coe
  exact BaireSpace.of_completelyPseudoMetrizable

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372419.main) := by
  intro hmain
  obtain ⟨D, hTop, hComp⟩ := hmain CounterEx inferInstance counterEx_baireSpace
  let C : Set CounterEx := { x | x.1.2 = 0 }
  have hC_closed_d : IsClosed C :=
    isClosed_singleton.preimage (continuous_snd.comp continuous_subtype_val)
  have hC_closed_D : @IsClosed CounterEx D.toUniformSpace.toTopologicalSpace C := by
    rw [hTop]
    exact hC_closed_d
  have hC_baire_D :
      @BaireSpace C (@instTopologicalSpaceSubtype CounterEx C D.toUniformSpace.toTopologicalSpace) :=
    baire_of_complete_subspace D C hComp hC_closed_D
  have hC_baire_d : BaireSpace C := by
    rw [hTop] at hC_baire_D
    exact hC_baire_D
  let W : ℚ → Set C := fun q => { c | c.1.1.1 ≠ (q : ℝ) }
  have hW_open : ∀ q, IsOpen (W q) := fun q =>
    isOpen_ne.preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hW_dense : ∀ q, Dense (W q) := by
    intro q
    rw [Metric.dense_iff]
    intro c r hr
    have hq0 : ∃ q₀ : ℚ, (q₀ : ℝ) = c.1.1.1 := by
      rcases c.1.2 with hpos | ⟨_, hrat⟩
      · exfalso
        have : c.1.1.2 = 0 := c.2
        linarith
      · exact hrat
    obtain ⟨q₀, hq₀⟩ := hq0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
    let δ : ℚ := 1 / ((n : ℚ) + 1)
    have hδ_pos : (0 : ℚ) < δ := by positivity
    have hδ_pos_real : (0 : ℝ) < (δ : ℝ) := Rat.cast_pos.mpr hδ_pos
    have hδ_lt : (δ : ℝ) < r := by
      simpa [δ, one_div] using hn
    let q' : ℚ := if q₀ + δ = q then q₀ - δ else q₀ + δ
    have hq'_ne : q' ≠ q := by
      by_cases h : q₀ + δ = q
      · simp only [q', h, ↓reduceIte]
        linarith
      · simp only [q', h, ↓reduceIte]
        exact h
    let c' : C := ⟨⟨((q' : ℝ), 0), Or.inr ⟨rfl, q', rfl⟩⟩, rfl⟩
    refine ⟨c', ?_, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Subtype.dist_eq, Prod.dist_eq]
      have hc0 : c.1.1.2 = 0 := c.2
      simp only [c', hc0, dist_self, Real.dist_eq, ← hq₀]
      have hdiff : |(q' : ℝ) - (q₀ : ℝ)| = (δ : ℝ) := by
        by_cases h : q₀ + δ = q
        · simp only [q', h, ↓reduceIte, Rat.cast_sub]
          ring_nf
          rw [abs_neg, abs_of_pos hδ_pos_real]
        · simp only [q', h, ↓reduceIte, Rat.cast_add]
          ring_nf
          exact abs_of_pos hδ_pos_real
      rw [hdiff]
      exact max_lt hδ_lt hr
    · exact Rat.cast_injective.ne hq'_ne
  have hInter_dense : Dense (⋂₀ Set.range W) :=
    @dense_sInter_of_isOpen C _ hC_baire_d (Set.range W)
      (Set.forall_mem_range.mpr hW_open) (Set.countable_range W)
      (Set.forall_mem_range.mpr hW_dense)
  have hInter_empty : ⋂₀ Set.range W = ∅ := by
    ext c
    simp only [Set.mem_sInter, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      Set.mem_empty_iff_false, iff_false, not_forall, W, Set.mem_ofPred_eq, not_not]
    rcases c.1.2 with hpos | ⟨_, q₀, hq₀⟩
    · exfalso
      have : c.1.1.2 = 0 := c.2
      linarith
    · exact ⟨q₀, hq₀.symm⟩
  rw [hInter_empty, dense_iff_closure_eq, closure_empty] at hInter_dense
  let c₀ : C := ⟨⟨(0, 0), Or.inr ⟨rfl, 0, Rat.cast_zero⟩⟩, rfl⟩
  have hc₀ : c₀ ∈ (∅ : Set C) := hInter_dense.symm ▸ Set.mem_univ c₀
  exact hc₀
