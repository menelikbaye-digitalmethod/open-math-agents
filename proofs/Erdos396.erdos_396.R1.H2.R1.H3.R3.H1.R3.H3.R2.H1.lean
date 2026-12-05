import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H1.R3.H3.R2
-- Credit: @weed1231
-- Nat.factorization_le_iff_dvd; at non-primes both factorizations vanish.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R2.H1 := by
  intro m hm h
  refine (Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero m)).mp
    (Finsupp.le_def.mpr fun p => ?_)
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime m hp]
