import OMAReductions.R_Erdos396_erdos_396_R10_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R1.H1 := fun k n p hkn hp h => by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply, Nat.factorization_choose hp (by omega : k + 1 ≤ n) (Nat.lt_succ_self _),
    Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : n ≤ 2 * n) (Nat.lt_succ_self _),
    filter_congr (s := Ico 1 (Nat.log p n + 1)) (q := fun i => n % p ^ i < (k + 1) % p ^ i) fun i _ => by
      have hq := pow_pos hp.pos i
      have ha := Nat.mod_lt (k + 1) hq; have hc := Nat.mod_lt (n - (k + 1)) hq
      have key : n % p ^ i = ((k + 1) % p ^ i + (n - (k + 1)) % p ^ i) % p ^ i := by
        simpa [show k + 1 + (n - (k + 1)) = n by omega] using Nat.add_mod (k + 1) (n - (k + 1)) (p ^ i)
      generalize (k + 1) % p ^ i = a at ha key ⊢; generalize (n - (k + 1)) % p ^ i = c at hc key ⊢
      by_cases hle : p ^ i ≤ a + c
      · rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (show a + c - p ^ i < p ^ i by omega)] at key; omega
      · rw [Nat.mod_eq_of_lt (show a + c < p ^ i by omega)] at key; omega,
    filter_congr (s := Ico 1 (Nat.log p (2 * n) + 1)) (q := fun i => p ^ i ≤ 2 * (n % p ^ i)) fun i _ => by
      rw [show 2 * n - n = n by omega]; omega]
  exact h
