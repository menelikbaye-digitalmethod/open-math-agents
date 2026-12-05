import OMAStatements.S_oeis_a268553
import Mathlib

open OMA.S_oeis_a268553 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a268553.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h (k) : diagFactor k = (k + k + k)! / (k ! * k ! * k !) := by
    unfold diagFactor
    simp only [show ∀ a b c : ℕ, (a + b = 2 * k ∧ a + c = 2 * k ∧ b + c = 2 * k) ↔ (c = k ∧ b = k ∧ a = k) from
      fun a b c => by omega, ite_and, Finset.sum_ite_eq', Finset.mem_range, show k < 2 * k + 1 by omega, if_true]
  have d (k) : k ! * k ! * k ! ∣ (k + k + k)! :=
    (mul_dvd_mul_right (factorial_mul_factorial_dvd_factorial_add k k) _).trans (factorial_mul_factorial_dvd_factorial_add _ _)
  rw [show 3 * (m + 1) - 1 = 3 * m + 2 by omega, show 3 * (m + 1) - 2 = 3 * m + 1 by omega, ← Nat.cast_inj (R := ℚ)]
  push_cast [a268553, h, Nat.cast_div_charZero (d _)]
  rw [show m + 1 + (m + 1) + (m + 1) = m + m + m + 1 + 1 + 1 by ring]
  simp [factorial_succ]
  field_simp
  ring
