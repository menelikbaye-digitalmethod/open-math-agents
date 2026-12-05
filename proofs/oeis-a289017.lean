import OMAStatements.S_oeis_a289017
open OMA.S_oeis_a289017
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289017.main) := fun ⟨_, _, _, hb⟩ => by simpa [a, @Nat.nth_zero_of_zero (W · = 0) rfl] using hb 1 .refl
