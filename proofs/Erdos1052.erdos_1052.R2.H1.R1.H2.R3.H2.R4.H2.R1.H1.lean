import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1
import Mathlib
-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R4.H2.R1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1.H1 := by
  intro n q hq hqc
  obtain ⟨p, hpR, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqc
  rw [Finset.mem_filter] at hpR
  obtain ⟨hpF, hp2, hpe⟩ := hpR
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpF
  have hqp' : q = p := (Nat.prime_dvd_prime_iff_eq hq hpp).mp (hq.dvd_of_dvd_pow hqp)
  subst hqp'
  have hpos : 0 < n.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hpp (Nat.mem_primeFactors.mp hpF).2.2
      (Nat.dvd_of_mem_primeFactors hpF)
  exact ⟨hp2, Nat.dvd_of_mem_primeFactors hpF, by omega⟩
