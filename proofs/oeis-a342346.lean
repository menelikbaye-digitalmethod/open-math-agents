import OMAStatements.S_oeis_a342346
open OMA.S_oeis_a342346
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342346.main) := fun h => by
  have : step (a 7) ≤ 84080331866919511591966813308048 := by
    rw [h 7 (by decide)]
    exact Nat.sInf_le ⟨by decide, by decide +kernel, by decide +kernel, by unfold IsPal; decide +kernel, by decide +kernel⟩
  rw [← show a 8 = step (a 7) from rfl, h 8 (by decide)] at this
  exact absurd this (by decide +kernel)
