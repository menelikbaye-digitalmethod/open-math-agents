import OMAStatements.S_oeis_a289018
open OMA.S_oeis_a289018
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289018.main) := fun ⟨_, _, _, hb⟩ => by simpa [a, show Nat.nth _ 0 = 2 from @Nat.nth_count (W · = 1) _ 2 rfl] using hb 1 .refl
