import OMAStatements.S_oeis_a252815
import Mathlib

namespace OMA.S_oeis_a252815

open Finset Matrix PowerSeries
open scoped PowerSeries

lemma Tr7 : transition ^ 7 = (7 : ℤ) • transition ^ 6 - (21 : ℤ) • transition ^ 5
    + (35 : ℤ) • transition ^ 4 - (35 : ℤ) • transition ^ 3 + (21 : ℤ) • transition ^ 2
    - (7 : ℤ) • transition ^ 1 + 1 := by
  decide +kernel

lemma a_rec (m : ℕ) :
    a (m + 8) = 7 * a (m + 7) - 21 * a (m + 6) + 35 * a (m + 5) - 35 * a (m + 4)
      + 21 * a (m + 3) - 7 * a (m + 2) + a (m + 1) := by
  have := congrArg (fun M => ∑ i : Fin 4, ∑ row, (transition ^ m * M) (firstRow i) row) Tr7
  simp only [mul_add, mul_sub, Matrix.mul_smul, mul_one, ← pow_add, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    smul_eq_mul] at this
  simpa only [a, Finset.mul_sum] using this

theorem coeff_eq (n : ℕ) :
    PowerSeries.coeff n (((1-X)^7 : ℤ⟦X⟧) * mk a) =
      PowerSeries.coeff n (X*(4-11*X+28*X^2-37*X^3+27*X^4-11*X^5+2*X^6) : ℤ⟦X⟧) := by
  have e : ((1-X)^7 : ℤ⟦X⟧) = C 1 - C 7 * X^1 + C 21 * X^2 - C 35 * X^3 + C 35 * X^4 - C 21 * X^5
      + C 7 * X^6 - X^7 := by
    simp only [map_one, map_ofNat]; ring
  have e2 : (X*(4-11*X+28*X^2-37*X^3+27*X^4-11*X^5+2*X^6) : ℤ⟦X⟧) =
      C 4 * X^1 - C 11 * X^2 + C 28 * X^3 - C 37 * X^4 + C 27 * X^5 - C 11 * X^6 + C 2 * X^7 := by
    simp only [map_ofNat]; ring
  rw [e, e2]
  simp only [sub_mul, add_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_mk, mul_one,
    one_mul, map_one]
  by_cases hn : n < 8
  · interval_cases n <;> simp <;> decide +kernel
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have := OMA.S_oeis_a252815.a_rec m
    simp [Nat.add_sub_cancel]
    linarith

end OMA.S_oeis_a252815

theorem OMA.solution : type_of% @OMA.S_oeis_a252815.main := by
  refine ⟨PowerSeries.ext OMA.S_oeis_a252815.coeff_eq, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  simpa using OMA.S_oeis_a252815.a_rec m
