import OMAStatements.S_mo_313322

/-!
Proof of `mo-313322`: for a continuous map `f : X → Y` and dense `D : Set X`,
`closure (f '' D) = closure (Set.range f)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_313322.main := by
  intro X Y _ _ f hf D hD
  refine le_antisymm (closure_mono (Set.image_subset_range f D)) ?_
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, rfl⟩
  exact image_closure_subset_closure_image hf ⟨x, hD x, rfl⟩
