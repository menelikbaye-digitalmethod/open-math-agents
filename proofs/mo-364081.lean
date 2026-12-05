import OMAStatements.S_mo_364081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_364081.main := by
  intro h hh
  simp only [Finset.mem_Icc] at hh
  obtain ⟨h1, h2⟩ := hh
  interval_cases h <;> simp [Nat.choose_eq_factorial_div_factorial] <;> decide +kernel
