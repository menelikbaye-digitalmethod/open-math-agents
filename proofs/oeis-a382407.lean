import OMAStatements.S_oeis_a382407

open OMA.S_oeis_a382407 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a382407.main) := fun H => by
  rcases (H 10 (by decide)).1 (by decide +kernel) with h | ⟨_ | j,h⟩ | ⟨_ | j,h⟩ <;>
    simp [pow_succ] at h <;> omega
