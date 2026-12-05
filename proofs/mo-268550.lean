import OMAStatements.S_mo_268550

/-!
Proof for mo-268550. It is enough to show that h -> h^(-1)(y) is measurable for each y, and for
that to show that {h : h^(-1)(y) in C} is measurable for each closed C. Let D be a countable dense
subset of C and b a countable base of X. Since h is a homeomorphism, h^(-1)(y) lies in C exactly
when every V in b containing y contains h(d) for some d in D. This is a countable intersection of
countable unions of sets {h : h(d) in V}.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_268550.main := by
  intro X _ _
  obtain ⟨m, hm⟩ : ∃ m : MeasurableSpace (X ≃ₜ X),
      m = ⨆ x : X, MeasurableSpace.comap (fun h : X ≃ₜ X => h x) (borel X) := ⟨_, rfl⟩
  rw [← hm]
  have hev : ∀ (d : X) (V : Set X), IsOpen V → MeasurableSet[m] {h : X ≃ₜ X | h d ∈ V} := by
    intro d V hV
    rw [hm]
    exact (le_iSup (fun x : X => MeasurableSpace.comap (fun h : X ≃ₜ X => h x) (borel X)) d) _
      ⟨V, MeasurableSpace.measurableSet_generateFrom hV, rfl⟩
  have hpt : ∀ y : X, @Measurable _ _ m (borel X) (fun h : X ≃ₜ X => h.symm y) := by
    intro y
    rw [borel_eq_generateFrom_isClosed]
    refine @measurable_generateFrom _ _ m _ _ ?_
    intro C hC
    have hCc : IsClosed C := hC
    obtain ⟨D0, hD0c, hD0d⟩ := TopologicalSpace.exists_countable_dense C
    obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
    have hDC : Subtype.val '' D0 ⊆ C := by
      rintro _ ⟨d, -, rfl⟩
      exact d.2
    have hCD : C ⊆ closure (Subtype.val '' D0) := Subtype.dense_iff.mp hD0d
    have hset : (fun h : X ≃ₜ X => h.symm y) ⁻¹' C =
        ⋂ V ∈ b, ⋂ (_ : y ∈ V), ⋃ d ∈ Subtype.val '' D0, {h : X ≃ₜ X | h d ∈ V} := by
      ext h
      simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hh V hV hyV
        have hopen : IsOpen (h ⁻¹' V) := (hb.isOpen hV).preimage h.continuous
        have hmem : h.symm y ∈ h ⁻¹' V := by
          show h (h.symm y) ∈ V
          rw [h.apply_symm_apply]
          exact hyV
        obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.mp (hCD hh) _ hopen hmem
        exact ⟨x, hx2, hx1⟩
      · intro hh
        refine closure_minimal hDC hCc (mem_closure_iff.mpr fun o ho hyo => ?_)
        obtain ⟨V, hV, hyV, hVo⟩ := hb.exists_subset_of_mem_open
          (show y ∈ h.symm ⁻¹' o from hyo) (ho.preimage h.symm.continuous)
        obtain ⟨d, hd, hdV⟩ := hh V hV hyV
        have hdo : h.symm (h d) ∈ o := hVo hdV
        rw [h.symm_apply_apply] at hdo
        exact ⟨d, hdo, hd⟩
    rw [hset]
    let _ : MeasurableSpace (X ≃ₜ X) := m
    exact MeasurableSet.biInter hbc fun V hV => MeasurableSet.iInter fun _ =>
      MeasurableSet.biUnion (hD0c.image _) fun d _ => hev d V (hb.isOpen hV)
  refine (@measurable_iff_comap_le _ _ m m _).mpr ?_
  conv_lhs => rw [hm]
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun y => ?_
  rw [MeasurableSpace.comap_comp]
  exact (@measurable_iff_comap_le _ _ m (borel X) _).mp (hpt y)
