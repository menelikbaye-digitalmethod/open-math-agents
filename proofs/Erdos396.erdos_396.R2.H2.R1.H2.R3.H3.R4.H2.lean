import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4
import Mathlib

private lemma no_carry_of_small_digits {p n : ℕ} (hp : p.Prime)
    (hsmall : ∀ d : ℕ, 2 * ((n / p ^ d) % p) < p) :
    ∀ j : ℕ, 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => rw [pow_zero, Nat.mod_one]; decide
  | succ j ih =>
    have hd : 2 * ((n / p ^ j) % p) + 1 ≤ p := hsmall j
    rw [pow_succ, Nat.mod_mul]
    have hmul : p ^ j * (2 * ((n / p ^ j) % p)) + p ^ j ≤ p ^ j * p := by
      calc p ^ j * (2 * ((n / p ^ j) % p)) + p ^ j
          = p ^ j * (2 * ((n / p ^ j) % p) + 1) := by ring
        _ ≤ p ^ j * p := Nat.mul_le_mul_left _ hd
    have hlin : 2 * (n % p ^ j + p ^ j * ((n / p ^ j) % p)) =
        2 * (n % p ^ j) + p ^ j * (2 * ((n / p ^ j) % p)) := by ring
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R4.H2 := by
  intro p n hp ⟨j, _, hjump⟩
  by_contra! hsmall
  have hnc := no_carry_of_small_digits hp hsmall j
  have hq : 0 < p ^ j := pow_pos hp.pos j
  have h2n : 2 * n = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by
    calc 2 * n
        = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [Nat.div_add_mod]
      _ = p ^ j * (2 * (n / p ^ j)) + 2 * (n % p ^ j) := by ring
  have hquot : (2 * n) / p ^ j = 2 * (n / p ^ j) + (2 * (n % p ^ j)) / p ^ j := by
    rw [h2n, Nat.mul_add_div hq]
  rw [Nat.div_eq_of_lt hnc, add_zero] at hquot
  omega
