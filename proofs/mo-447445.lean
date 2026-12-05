import OMAStatements.S_mo_447445
import Mathlib

namespace OMA.P_mo_447445

open OMA.S_mo_447445

theorem chs (a : ℚ) (k : ℕ) :
    Ring.choose a (k + 1) * ((k : ℚ) + 1) = Ring.choose a k * (a - k) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right,
    ← Polynomial.aeval_eq_smeval, ← Polynomial.aeval_eq_smeval]
  simp only [map_mul, map_sub, Polynomial.aeval_X, map_natCast, smul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul]
  have h1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have h2 : ((k.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast
  field_simp

theorem vstep (k : ℕ) : v (k + 1) * ((k : ℚ) + 1) = v k * (3 * (3 * (k : ℚ) + 2)) := by
  unfold v
  rw [pow_succ, mul_assoc, chs]
  ring

end OMA.P_mo_447445

open OMA.P_mo_447445 in
theorem OMA.solution : type_of% @OMA.S_mo_447445.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h0 := vstep m
  have h1 := vstep (m + 1)
  simp only [Nat.add_sub_cancel] at *
  push_cast at *
  linear_combination ((m : ℚ) + 2) ^ 4 * h1 + (-3 * ((m : ℚ) + 1) ^ 3 * (3 * (m : ℚ) + 4)) * h0
