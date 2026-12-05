import OMAStatements.S_opg_generalized_path_connectedness_in_proximity_spaces

-- On Bool, X is related to Y iff false is in X and true is in Y: univ is connected, but a path from true
-- to false would need the cut {true}, {false} to be related.
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_generalized_path_connectedness_in_proximity_spaces.main) := fun h => by
  obtain ⟨_, _, -, -, _, _, _, -, h⟩ := (h _ ⟨fun X Y => (false, true) ∈ X ×ˢ Y, by simp, by simp,
    by simp, by simp⟩ .univ).1 (by
      rintro X Y ⟨_|_, _⟩ ⟨_|_, _⟩ - h <;> simp_all [Set.ext_iff]) true trivial false trivial
  refine absurd (h {true} {false} ?_ ?_ ?_ ?_ ?_) ?_ <;> simp [Set.ext_iff, *]
