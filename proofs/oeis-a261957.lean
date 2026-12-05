import OMAStatements.S_oeis_a261957
import Mathlib

namespace OMA.S_oeis_a261957
open PowerSeries

lemma a0 : a 0 = 1 := rfl

end OMA.S_oeis_a261957

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261957.main) := by
  intro h
  have h0 := congrArg (PowerSeries.constantCoeff (R := ℤ)) h.2
  simp [OMA.S_oeis_a261957.a0] at h0
