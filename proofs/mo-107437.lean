import OMAStatements.S_mo_107437
open Matrix OMA.S_mo_107437 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107437.main) := fun h => by
  have m : (blockM (0 : Matrix (Fin 1) (Fin 1) ℝ)).map (algebraMap ℝ ℂ) = 0 := by ext (i | i) (j | j) <;> simp [blockM]
  simpa using h 1 0 (fun _ _ => .inl rfl) (fun u v => Subsingleton.elim u v ▸ .refl) 0 (by rw [m, charpoly_zero, Fintype.card_sum, Fintype.card_fin]; simp [two_smul])
