import OMAStatements.S_mo_136886
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_136886.main := by
  intro z a b
  constructor
  · intro h
    constructor
    · intro p hp hpa
      exact h p hp (dvd_mul_of_dvd_left hpa b)
    · intro p hp hpb
      exact h p hp (dvd_mul_of_dvd_right hpb a)
  · rintro ⟨ha, hb⟩ p hp hpab
    rcases hp.dvd_mul.mp hpab with hpa | hpb
    · exact ha p hp hpa
    · exact hb p hp hpb
