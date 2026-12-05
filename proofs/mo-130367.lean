import OMAStatements.S_mo_130367


open OMA.S_mo_130367

private theorem finiteAmenable (G : Type) [Group G] [Finite G] : Amenable G := by
  refine ⟨fun s => (s.ncard : ℝ) / Nat.card G, fun s => by positivity, ?_, ?_, ?_⟩
  · have hcard : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩ : Nat.card G ≠ 0)
    simp [hcard]
  · intro s t h
    dsimp only
    rw [Set.ncard_union_eq h, Nat.cast_add, add_div]
  · intro g s
    dsimp only
    have hg := Group.mulLeft_bijective g
    rw [Set.ncard_preimage_of_injective_subset_range hg.injective
      (by simp [hg.surjective.range_eq])]

private theorem centerTop {G : Type} [Group G] (hz : Subgroup.center G = ⊥) :
    Subgroup.center (⊤ : Subgroup G) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro z h
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  have hz' : e z ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨u, rfl⟩ := e.surjective g
    simpa only [map_mul] using congrArg e ((Subgroup.mem_center_iff.mp h) u)
  rw [hz, Subgroup.mem_bot] at hz'
  rw [Subgroup.mem_bot]
  exact e.injective (by simpa using hz')

theorem OMA.solution : type_of% @OMA.S_mo_130367.main := by
  intro h
  let G := alternatingGroup (Fin 5)
  let : Group.IsPerfect G :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  obtain ⟨N, hN⟩ := h G (finiteAmenable G)
  apply hN N le_rfl
  rw [Group.IsPerfect.derivedSeries_eq_top]
  exact centerTop (alternatingGroup.center_eq_bot (by simp))
