import OMAStatements.S_mo_201554
import Mathlib

open Polynomial OMA.S_mo_201554

theorem OMA.solution : type_of% @OMA.S_mo_201554.main := by
  intro n hn
  have h := Finset.mem_Icc.mp hn
  obtain ⟨h1, h2⟩ := h
  interval_cases n <;>
    simp [D, R, Z, Finset.sum_range_succ, Nat.descFactorial, Nat.choose, Nat.factorial] <;>
    ring
