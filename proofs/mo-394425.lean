import OMAStatements.S_mo_394425
import Mathlib
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_394425.main := by
  intro K _ _ p hp _ h b hb _
  have bp : b ≠ 0 := by rintro rfl; exact hb ⟨0, by simp⟩
  have tc : (3 : K) ≠ 0 := by
    simpa using mt (CharP.cast_eq_zero_iff K p 3).mp (Nat.not_dvd_of_pos_of_lt (by decide) h)
  let u : K[X] := X^p-X
  have ud : derivative u = -1 := by simp [u, derivative_pow]
  have un : u.natDegree = p := by
    unfold u
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp <;> omega
  refine ⟨u, u^3 + C b, rfl, ?_, ?_, un, ?_, ?_⟩
  · rw [separable_def]
    simp only [derivative_add, derivative_pow, derivative_C, add_zero, ud]
    have hc : IsCoprime (u^3+C b) u := by
      refine ⟨C b⁻¹, -(C b⁻¹*u^2), ?_⟩
      calc
        _ = C b⁻¹ * C b := by ring
        _ = 1 := by rw [← C_mul]; simp [bp]
    apply IsCoprime.mul_right
    · apply IsCoprime.mul_right
      · refine ⟨0, C (3:K)⁻¹, ?_⟩
        rw [zero_mul, zero_add, ← C_mul]; simp [tc]
      · exact hc.pow_right
    · exact isCoprime_one_right.neg_right
  · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, un, Nat.mul_comm]
    simp [un]; omega
  · intro a
    simpa [separable_def, ud] using (isCoprime_one_right (x := u-C a)).neg_right
  · intro he
    have hh := congrArg derivative he
    simp [ud, derivative_pow] at hh
