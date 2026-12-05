import OMAStatements.S_oeis_a087403
import Mathlib

-- For n = 100 every candidate is V = 1 + 1000 + ... + 1000^c with c ≥ 1. With N = c + 1,
-- R = 1 + 10 + ... + 10^(N-1) and X = 10^N = 9R + 1 one has 111 V = R (X^2 + X + 1), so V
-- is never prime (N = 2, 3 are checked directly) and a(100) = sInf ∅ = 0.

open OMA.S_oeis_a087403 Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087403.main) := fun h => h 100 (by norm_num) (by
  have : {p : ℕ | p.Prime ∧ ∃ c : ℕ, 0 < c ∧ p = 10 * repeatDecimal 100 c + 1} = ∅ := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hp ⟨c, hc, rfl⟩
    rw [show 10 * repeatDecimal 100 c + 1 = ∑ j ∈ range (c + 1), 1000 ^ j by
      rw [repeatDecimal, show (Nat.digits 10 100).length = 3 by norm_num, sum_range_succ', mul_sum]
      simp only [pow_zero]
      congr 1
      exact sum_congr rfl fun j _ => by ring] at hp
    rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with rfl | rfl | hc
    · norm_num [sum_range_succ] at hp
    · norm_num [sum_range_succ] at hp
    have e1 := geom_sum_mul_add (9 : ℕ) (c + 1)
    have e2 := geom_sum_mul_add (999 : ℕ) (c + 1)
    norm_num only at e1 e2
    have hX : 10000 ≤ 10 ^ (c + 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 4 ≤ c + 1))
    rw [show (1000 : ℕ) ^ (c + 1) = (10 ^ (c + 1)) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num] at e2
    generalize ∑ j ∈ range (c + 1), 1000 ^ j = V at *
    generalize ∑ j ∈ range (c + 1), 10 ^ j = R at *
    generalize 10 ^ (c + 1) = X at *
    obtain rfl : X = 9 * R + 1 := by omega
    have key : 111 * V = R * ((9 * R + 1) ^ 2 + (9 * R + 1) + 1) := by linarith
    rcases (Nat.Prime.dvd_mul hp).1 (Dvd.intro_left 111 key) with h | ⟨t, ht⟩
    · have := Nat.le_of_dvd (by omega) h
      have : R * ((9 * R + 1) ^ 2 + (9 * R + 1) + 1) ≤ R * 111 := by linarith
      have := Nat.le_of_mul_le_mul_left this (by omega)
      nlinarith
    · rw [ht] at key
      have : 111 = R * t := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
      have := Nat.le_of_dvd (by norm_num) ⟨t, this⟩
      omega
  rw [a, this, Nat.sInf_empty])
