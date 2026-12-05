import OMAStatements.S_oeis_a262147
open OMA.S_oeis_a262147 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262147.main := fun n => by
  show terms (n + 6 + 6) = _
  simp only [terms, phase, Nat.add_mod_right]
  generalize (⟨_, _⟩ : Fin 6) = p
  fin_cases p <;> simp [block, base, mul_add] <;> omega
