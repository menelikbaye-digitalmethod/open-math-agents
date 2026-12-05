import OMAStatements.S_oeis_a112826
import Mathlib

open OMA.S_oeis_a112826

theorem OMA.solution : type_of% @OMA.S_oeis_a112826.main := by
  intro m hm N _ _ ⟨p, q, _, _, hpq, hqN, hm', _, _⟩
  have h0 : m = 0 := by omega
  subst h0
  simp [conjecturedZeros] at hm
