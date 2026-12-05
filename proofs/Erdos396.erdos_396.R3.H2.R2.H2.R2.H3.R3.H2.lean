import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3
import Mathlib

-- Same argument as the fleet's twin proof for Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R3.H2 (lane desk-5), reused from lane desk-1 runs 18-19.
-- The descending factorial m(m-1)...(m-8) divides m!, and a prime p > m does not divide m!.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have h2 : p ∣ m.factorial :=
    h.trans ⟨(m - 9).factorial, by rw [← Nat.factorial_mul_descFactorial hm, mul_comm]⟩
  have := (Nat.Prime.dvd_factorial hp).mp h2
  omega
