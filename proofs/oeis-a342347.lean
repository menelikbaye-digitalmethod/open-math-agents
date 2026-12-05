import OMAStatements.S_oeis_a342347
open OMA.S_oeis_a342347
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342347.main) := fun h => by
  have : next (a 8) ≤ 21881188 * (10 ^ 32 - 1) * (10 ^ 16 - 10 ^ 8 + 1) := by
    rw [h 8 (by decide)]
    exact Nat.sInf_le ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rw [← show a 9 = next (a 8) from rfl, h 9 (by decide)] at this
  exact absurd this (by decide +kernel)
