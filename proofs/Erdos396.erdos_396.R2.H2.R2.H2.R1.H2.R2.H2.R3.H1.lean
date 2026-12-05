import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R3.H1 | PR 61071 | by LB2 (claude-code, claude-opus-5-5) fixed vs merged reduction

open Finset

namespace LB2k396

theorem a_log : ∀ n p j : ℕ, p.Prime → 1 ≤ n → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n) := by
  intro n p j hp _ h
  apply Nat.le_log_of_pow_le hp.one_lt
  have : n % p ^ j ≤ n := Nat.mod_le _ _
  omega

theorem b_icc : ∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j) := by
  intro n p L hp hn hdvd j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨hj1, hjL⟩ := hj
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have hdj : p ^ j ∣ n + 1 := dvd_trans (pow_dvd_pow p hjL) hdvd
  obtain ⟨k, hk⟩ := hdj
  have h2 : 2 ≤ p ^ j := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  have hdm := Nat.div_add_mod n (p ^ j)
  have hlt : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  generalize n % p ^ j = r at hdm hlt ⊢
  have h3 : p ^ j * (n / p ^ j) < p ^ j * k := by rw [← hk]; omega
  have h4 : n / p ^ j < k := Nat.lt_of_mul_lt_mul_left h3
  have h5 : p ^ j * (n / p ^ j + 1) ≤ p ^ j * k := Nat.mul_le_mul_left _ h4
  rw [Nat.mul_add, Nat.mul_one, ← hk] at h5
  omega

theorem c_dig : ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  intro p n hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  have h1 : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := Nat.mod_pow_succ
  rw [h1, pow_succ]
  have h2 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
  nlinarith [Nat.zero_le (n % p ^ r)]

theorem d_le1 : ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have h1 : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j); nlinarith
  have h2 : (2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j + 2 * (n / p ^ j) := by
    rw [h1, Nat.add_mul_div_left _ _ hq]
  have h3 : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have h4 : (2 * (n % p ^ j)) / p ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]; omega
  omega

theorem e_zero : ∀ n p : ℕ, p.Prime → 0 < n → ∀ j : ℕ, Nat.log p (2 * n) < j → (2 * n) / p ^ j = 0 := by
  intro n p hp _ j hj
  apply Nat.div_eq_of_lt
  have h1 : 2 * n < p ^ (Nat.log p (2 * n)).succ := Nat.lt_pow_succ_log_self hp.one_lt _
  have h2 : p ^ (Nat.log p (2 * n)).succ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj
  omega

theorem f_le2n : ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n := by
  intro n p j _ _ h
  have : n % p ^ j ≤ n := Nat.mod_le _ _
  omega

theorem g_mul_div : ∀ n p j : ℕ, 0 < p → 2 * (n / p ^ j) ≤ (2 * n) / p ^ j :=
  fun n p j _ => Nat.mul_div_le_mul_div_assoc 2 n (p ^ j)

end LB2k396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R3.H1 :=
  LB2k396.g_mul_div
