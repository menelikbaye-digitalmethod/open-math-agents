import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3
import Mathlib

/-!
For `m < p` with `p` prime, `p` divides no factor `m - i` (`i < 9`) of `m.descFactorial 9`:
such a factor is positive and below `p`. So `p` does not divide the product, and its
`p`-adic exponent is `0`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3.H2 := by
  intro m p _ hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [Nat.descFactorial_eq_prod_range]
  intro hdvd
  obtain ⟨i, hi, hpi⟩ := ((Nat.Prime.prime hp).dvd_finsetProd_iff _).mp hdvd
  rw [Finset.mem_range] at hi
  have hpos : 0 < m - i := by omega
  have := Nat.le_of_dvd hpos hpi
  omega
