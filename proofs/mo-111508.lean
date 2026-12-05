import OMAStatements.S_mo_111508

open OMA.S_mo_111508

private theorem detects_iff {G : Type} [Group G] (L H : Subgroup G) :
    detects L H ↔ ∀ x : G, x ∉ L → ∃ z : ℤ, x ^ z ∈ H ∧ x ^ z ∉ L := by
  classical
  constructor
  · intro h x hx
    by_contra! hn
    apply hx
    apply h (Subgroup.zpowers x) _ (Subgroup.mem_zpowers x)
    intro y hy
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy.2
    exact ⟨hn z hy.1, hy.2⟩
  · intro h K hK x hx
    by_contra hn
    obtain ⟨z, hzH, hzL⟩ := h x hn
    exact hzL ((hK ⟨hzH, K.zpow_mem hx z⟩).1)

theorem OMA.solution : type_of% @OMA.S_mo_111508.main := by
  classical
  refine ⟨fun _ _ L H => detects_iff L H, ?_⟩
  intro h
  let x : Fin 2 → Multiplicative (ZMod 2) := fun _ => Multiplicative.ofAdd 1
  have hx : x ∉ Subgroup.pi ({1} : Set (Fin 2))
      (fun _ => (⊥ : Subgroup (Multiplicative (ZMod 2)))) := by
    intro hmem
    have he : x 1 = 1 := Subgroup.mem_bot.mp (hmem 1 (by simp))
    have he' : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd he
    exact one_ne_zero he'
  obtain ⟨z, hzH, hzL⟩ := (detects_iff _ _).mp h x hx
  have hz : (x ^ z) 0 = 1 := Subgroup.mem_bot.mp (hzH 0 (by simp))
  apply hzL
  intro i hi
  exact Subgroup.mem_bot.mpr hz
