import OMAStatements.S_mo_401827

/-!
Proof for mo-401827. `weakSup` is literally `IsLUB` unfolded. For the set `{false} ∪ {true | p}`
of `Bool`, the only nontrivial upper-bound test is `b = false`, and `true ∈ S ↔ p`.
-/

open OMA.S_mo_401827

theorem OMA.solution : type_of% @OMA.S_mo_401827.main := by
  refine ⟨fun X _ S w => Iff.rfl, fun p => ⟨?_, ?_⟩⟩
  · constructor
    · rintro ⟨-, h⟩ hnp
      have := h false (by
        intro a ha
        rcases ha with rfl | hp
        · exact le_rfl
        · exact absurd hp hnp)
      exact absurd this (by decide)
    · intro hnn
      refine ⟨fun a _ => by cases a <;> decide, fun b hb => ?_⟩
      cases b
      · exfalso
        apply hnn
        intro hp
        have := hb true (Or.inr hp)
        exact absurd this (by decide)
      · exact le_rfl
  · constructor
    · rintro ⟨-, h⟩
      obtain ⟨a, ha, hab⟩ := h false (by decide)
      rcases ha with rfl | hp
      · exact absurd le_rfl hab
      · exact hp
    · intro hp
      refine ⟨fun a _ => by cases a <;> decide, fun b hb => ?_⟩
      cases b
      · exact ⟨true, Or.inr hp, by decide⟩
      · exact absurd le_rfl hb
