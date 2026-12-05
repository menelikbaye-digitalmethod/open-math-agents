import OMAStatements.S_mo_495339

open Filter Set Topology

private theorem compactUnionLocallyCompact {X : Type*} [MetricSpace X]
    (arcs : ℕ → Set X) (hlocal : LocallyFinite arcs) (hcompact : ∀ n, IsCompact (arcs n))
    (hclosed : IsClosed (⋃ n, arcs n)) : WeaklyLocallyCompactSpace (⋃ n, arcs n : Set X) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨u, hu, hfinite⟩ := hlocal x.val
  refine ⟨_, hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hfinite.isCompact_biUnion fun i _ => hcompact i), ?_⟩
  apply mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hu)
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp y.property
  exact mem_iUnion₂.mpr ⟨i, ⟨y, hi, hy⟩, hi⟩

theorem OMA.solution : type_of% @OMA.S_mo_495339.main := by
  intro X _ arcs _ hlocal harcs _ e he _ htop
  have hcompact (n : ℕ) : IsCompact (arcs n) := by
    obtain ⟨f, hf, hrange, _, _⟩ := harcs n
    exact hrange ▸ isCompact_range hf.continuous
  let A : Set X := ⋃ n, arcs n
  have hA : IsClosed A := hlocal.isClosed_iUnion (fun n => (hcompact n).isClosed)
  let : WeaklyLocallyCompactSpace A := compactUnionLocallyCompact arcs hlocal hcompact hA

  -- Restrict the given arc to parameters strictly below its infinite endpoint.
  let incl := inclusion (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ Icc 0 1)
  have hfinite (t : Icc (0 : ℝ) 1) : e t ≠ OnePoint.infty ↔ (t : ℝ) < 1 := by
    simp only [ne_eq, ← htop, he.injective.eq_iff, Subtype.ext_iff]
    exact ⟨lt_of_le_of_ne t.2.2, ne_of_lt⟩
  classical
  choose f hf using fun t : Ico (0 : ℝ) 1 =>
    OnePoint.ne_infty_iff_exists.mp ((hfinite (incl t)).mpr t.2.2)
  let coeA : A → OnePoint A := (↑)
  have hfRange : range f = coeA ⁻¹' range e := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨incl t, (hf t).symm⟩
    · rintro ⟨t, ht⟩
      have hlt := (hfinite t).mp (ht.symm ▸ OnePoint.coe_ne_infty y)
      exact ⟨⟨t.val, t.2.1, hlt⟩, OnePoint.coe_injective ((hf _).trans ht)⟩

  -- The compactification is Hausdorff, so the full compact arc is closed there.
  have hfClosed : IsClosedEmbedding f := by
    refine ⟨OnePoint.isOpenEmbedding_coe.isEmbedding.of_comp_iff.mp ?_, ?_⟩
    · change IsEmbedding (coeA ∘ f)
      rw [show coeA ∘ f = e ∘ incl from funext hf]
      exact he.comp (IsEmbedding.inclusion _)
    · rw [hfRange]
      exact (isCompact_range he.continuous).isClosed.preimage OnePoint.continuous_coe
  let j : Ico (0 : ℝ) 1 → X := Subtype.val ∘ f
  have hjClosed : IsClosedEmbedding j := hA.isClosedEmbedding_subtypeVal.comp hfClosed
  let R : Set X := Subtype.val '' (coeA ⁻¹' range e)
  have hjRange : range j = R := by
    change range (Subtype.val ∘ f) = R
    rw [Set.range_comp, hfRange]

  -- Apply Tietze within the half-open interval, then map back into the arc.
  let coord : C(Ico (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨g, hg, hfix⟩ := coord.exists_extension_forall_mem_of_isClosedEmbedding
    (fun t => t.property) ⟨0, by norm_num⟩ hjClosed
  let param (x : X) : Ico (0 : ℝ) 1 := ⟨g x, hg x⟩
  change IsClosed R ∧ ∃ r : C(X, R), ∀ x : R, r x.val = x
  refine ⟨hjRange ▸ hjClosed.isClosed_range, ?_⟩
  refine ⟨⟨fun x => ⟨j (param x), hjRange ▸ mem_range_self _⟩,
    (hjClosed.continuous.comp (g.continuous.subtype_mk hg)).subtype_mk _⟩, ?_⟩
  intro x
  obtain ⟨t, ht⟩ : x.val ∈ range j := hjRange.symm ▸ x.property
  apply Subtype.ext
  change j (param x.val) = x.val
  rw [← ht, show param (j t) = t from Subtype.ext (congr_fun hfix t)]
