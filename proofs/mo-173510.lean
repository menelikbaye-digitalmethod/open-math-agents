import OMAStatements.S_mo_173510
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173510.main) := fun h => by
  rcases h 4 13 (by norm_num) (by norm_num) (by norm_num) 180 (by decide) with p | ⟨i, j, hi, hj, s⟩
  · norm_num at p
  · exact ((by simp_rw [Nat.prime_def_le_sqrt]; decide +kernel : ∀ k : Fin 361, ¬(4 + k.1 * 13).Prime ∨ ¬(4 + (360 - k.1) * 13).Prime) ⟨i, by omega⟩).elim (· hi) (fun hn => hn (by rwa [show j = 360 - i by omega] at hj))
