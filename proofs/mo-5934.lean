import OMAStatements.S_mo_5934

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_5934

private theorem polar {n : ℕ} (S : Set (LinAut n)) (F : Set (Form n)) :
    S ⊆ stab F ↔ F ⊆ invForms S :=
  ⟨fun h f hf _ hg => h hg f hf, fun h g hg _ hf => h hf g hg⟩

theorem OMA.solution : type_of% @OMA.S_mo_5934.main := by
  intro n S F
  refine ⟨polar S F, Set.Subset.antisymm ?_ ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro f hf g hg
    exact hf g (Subgroup.subset_closure hg)
  · intro f hf g hg
    have h : Subgroup.closure S ≤ stab (invForms S) :=
      (Subgroup.closure_le _).mpr ((polar S (invForms S)).mpr (fun _ h => h))
    exact h hg f hf
  · apply Set.Subset.antisymm
    · intro f hf g hg
      exact hf g (((polar S (invForms S)).mpr (fun _ h => h)) hg)
    · exact (polar _ _).mp (fun _ h => h)
  · intro H hH
    change invForms H = invForms S at hH
    exact (polar H (invForms S)).mpr hH.ge
  · apply le_antisymm
    · intro g hg f hf
      exact hg f (((polar (stab F) F).mp (fun _ h => h)) hf)
    · exact (polar _ _).mpr (fun _ h => h)
  · intro E hE
    change stab E = stab F at hE
    apply (polar (stab F) E).mp
    rw [hE]
