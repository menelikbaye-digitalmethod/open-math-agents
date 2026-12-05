import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H2
-- Credit: @dogaozden

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have h2 : m.descFactorial 9 ∣ m.factorial :=
    ⟨(m - 9).factorial, by rw [mul_comm, Nat.factorial_mul_descFactorial hm]⟩
  have := (Nat.Prime.dvd_factorial hp).mp (h.trans h2)
  omega

