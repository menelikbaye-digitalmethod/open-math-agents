import OMAStatements.S_oeis_a359664

open OMA.S_oeis_a359664

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a359664.main) := by
  intro separated
  apply separated
  exact (Relation.ReflTransGen.single
    (show Move 2 3 from ⟨by decide, by decide, 0, by decide⟩)).tail
    (show Move 3 11 from ⟨by decide, by decide, 3, by decide⟩)
