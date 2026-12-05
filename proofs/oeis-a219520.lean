import OMAStatements.S_oeis_a219520
import Mathlib.Tactic

open OMA.S_oeis_a219520

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a219520.main) := by
  rintro ⟨s, r⟩
  have h := s 8
  have k := r 8 (by decide)
  change a 8 - 5*a 7 + 10*a 6 - 10*a 5 + 5*a 4 - a 3 = -4 at h
  change a 8 = 5*a 7 - 10*a 6 + 10*a 5 - 5*a 4 + a 3 at k
  omega
