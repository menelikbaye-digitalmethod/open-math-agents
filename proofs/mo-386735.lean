import OMAStatements.S_mo_386735

open OMA.S_mo_386735

theorem OMA.solution : type_of% @OMA.S_mo_386735.main := by
  classical
  have existsLabel (G : Graph) : ∃ l, IsLeast (Set.range (rows G)) l := by
    obtain ⟨a, _, h⟩ := Finset.univ.exists_min_image (rows G) Finset.univ_nonempty
    exact ⟨_, ⟨a, rfl⟩, fun _ ⟨b, hb⟩ => hb ▸ h b (Finset.mem_univ _)⟩
  choose name least using existsLabel
  have bound {G H : Graph} (e : G ≃g H) : name H ≤ name G := by
    obtain ⟨a, ha⟩ := (least G).1
    apply (least H).2
    exact ⟨a.trans e.toEquiv, by simpa [rows, e.map_rel_iff] using ha⟩
  refine ⟨name, fun G _ => least G, ?_⟩
  intro G H _ _
  constructor
  · intro he
    obtain ⟨a, ha⟩ := (least G).1
    obtain ⟨b, hb⟩ := (least H).1
    have same := List.ofFn_injective (ha.trans (he.trans hb.symm))
    refine ⟨{ toEquiv := a.symm.trans b, map_rel_iff' := ?_ }⟩
    intro x y
    simpa using (congrFun (List.ofFn_injective (congrFun same (a.symm x))) (a.symm y)).symm
  · rintro ⟨e⟩
    exact le_antisymm (bound e.symm) (bound e)
