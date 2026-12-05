import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1
import Mathlib

open Polynomial in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1.H3 := by
  intro a ha
  have h1 := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ (d := a) (n := 2 * a)
    (Nat.mem_properDivisors.mpr ⟨dvd_mul_left a 2, by omega⟩)
  have e : (X : ℤ[X]) ^ (2 * a) - 1 = (X ^ a - 1) * (X ^ a + 1) := by ring
  rw [e] at h1
  have hne : (X : ℤ[X]) ^ a - 1 ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero ha (1 : ℤ)
  have key := (mul_dvd_mul_iff_left hne).mp h1
  have h2 := eval_dvd (x := (2 : ℤ)) key
  simp only [eval_add, eval_pow, eval_X, eval_one] at h2
  have h3 := Int.natAbs_dvd_natAbs.mpr h2
  have e2 : ((2 : ℤ) ^ a + 1).natAbs = 2 ^ a + 1 := by
    rw [show ((2 : ℤ) ^ a + 1) = ((2 ^ a + 1 : ℕ) : ℤ) by push_cast; ring]
    exact Int.natAbs_natCast _
  rwa [e2] at h3
