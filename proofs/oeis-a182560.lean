import OMAStatements.S_oeis_a182560

open OMA.S_oeis_a182560

def P (L n : ℕ) : Bool :=
  decide (n / L % 4 = 1 ∧ n % L % 3 ≠ 2 ∨ n / L % 4 = 2 ∧ L % 3 = 2 ∨ n / L % 4 = 3 ∧ n % L % 3 ≠ (L + 1) % 3)

theorem m3 (j : ℕ) : 2 ^ j % 3 = j % 2 + 1 := by
  induction j with
  | zero => rfl
  | succ j => have := Nat.mod_two_eq_zero_or_one j; omega

theorem hb (j n : ℕ) : (a n).testBit j = P (2 ^ j) n := by
  induction n using Nat.twoStepInduction with
  | more n h₀ h₁ =>
    rw [a, Nat.testBit_xor, Nat.testBit_and, h₀, h₁, Nat.testBit_eq_decide_div_mod_eq, Bool.eq_iff_iff]
    have := m3 j
    have := Nat.two_pow_pos j
    generalize 2 ^ j = L at *
    have := Nat.mod_lt n this
    rw [← Nat.div_add_mod n L]
    simp only [P, add_assoc, Nat.mul_add_mod_self_left, Nat.mul_add_div ‹0 < L›]
    by_cases n % L + 2 < L <;> by_cases n % L + 1 < L <;> by_cases L = 1 <;>
      simp (disch := omega) [Nat.div_eq_of_lt, Nat.mod_eq_of_lt, Nat.div_eq_sub_div, Nat.mod_eq_sub_mod] <;> rw [Bool.eq_iff_iff] <;> simp <;> omega
  | _ => cases j <;> simp [a, P, Nat.testBit_succ, Nat.div_eq_of_lt]

theorem wz (k : ℕ) : a (3 * 2 ^ (2 * k + 1)) = 0 := Nat.eq_of_testBit_eq fun j => by
  simp [hb, P]
  have := m3 j
  rcases (by omega : j ≤ 2 * k + 1 ∨ j = 2 * k + 2 ∨ 2 * k + 3 ≤ j) with h | rfl | h
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
    rcases d with _ | _ | d <;> simp [hd, pow_add, pow_succ, mul_left_comm] <;> omega
  · have := m3 (2 * k)
    simp (disch := omega) [pow_succ, Nat.div_eq_sub_div, Nat.mod_eq_sub_mod, Nat.div_eq_of_lt, Nat.mod_eq_of_lt]
    omega
  · rw [Nat.div_eq_of_lt (by have := Nat.pow_le_pow_right two_pos h; rw [pow_succ, pow_succ] at this; omega)]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a182560.main :=
  Set.infinite_of_forall_exists_gt fun N => ⟨_, wz N, by
    have := Nat.lt_two_pow_self (n := 2 * N + 1); omega⟩
