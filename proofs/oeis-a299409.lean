import OMAStatements.S_oeis_a299409
import Mathlib

namespace OEISA299409

open OMA.S_oeis_a299409

theorem disproof : ¬ (type_of% @OMA.S_oeis_a299409.main) := by
  intro h
  have := (h 0).1.1
  push_cast at this
  have h0 : (0 : ℤ) ≤ (a 0 : ℤ) := by positivity
  omega

end OEISA299409

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299409.main) := OEISA299409.disproof
