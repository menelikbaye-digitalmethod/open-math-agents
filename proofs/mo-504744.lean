import OMAStatements.S_mo_504744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504744.main := by
  intro x n y hx hn h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨S, hS⟩ := Nat.sub_one_dvd_pow_sub_one x (k + 2)
  have hx1 : 0 < x - 1 := by omega
  rw [hS, Nat.mul_div_cancel_left S hx1] at h
  have hpow : x ^ (k + 2) % 4 = 0 := by
    rw [Nat.pow_mod, hx, pow_add]
    simp
  have hmul : (x - 1) * S % 4 = S % 4 := by
    rw [Nat.mul_mod]
    have h1 : (x - 1) % 4 = 1 := by omega
    rw [h1, one_mul, Nat.mod_mod]
  have hpos : 1 ≤ x ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
  have hS4 : S % 4 = 3 := by omega
  have hsq : y ^ 2 % 4 = 0 ∨ y ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    obtain h' | h' | h' | h' : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
    all_goals simp [h']
  omega
