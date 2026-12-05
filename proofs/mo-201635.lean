import OMAStatements.S_mo_201635

theorem OMA.solution : type_of% @OMA.S_mo_201635.main := by
  intro n
  refine ⟨(Finset.range n).image (fun k => 2 * k + 1), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  · intro a ha
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    omega
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hab with ⟨k, _, hk⟩
    omega
