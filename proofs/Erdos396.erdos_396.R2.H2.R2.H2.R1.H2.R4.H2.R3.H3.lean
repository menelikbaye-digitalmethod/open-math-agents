import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R4.H2.R3.H3` -/

private lemma no_carry_of_small_digits {p q : ℕ}
    (hsmall : ∀ d : ℕ, 2 * ((q / p ^ d) % p) < p) :
    ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero => rw [pow_zero, Nat.mod_one]; decide
  | succ j ih =>
    have hd : 2 * ((q / p ^ j) % p) + 1 ≤ p := hsmall j
    rw [pow_succ, Nat.mod_mul]
    have hmul : p ^ j * (2 * ((q / p ^ j) % p)) + p ^ j ≤ p ^ j * p := by
      calc p ^ j * (2 * ((q / p ^ j) % p)) + p ^ j
          = p ^ j * (2 * ((q / p ^ j) % p) + 1) := by ring
        _ ≤ p ^ j * p := Nat.mul_le_mul_left _ hd
    have hlin : 2 * (q % p ^ j + p ^ j * ((q / p ^ j) % p)) =
        2 * (q % p ^ j) + p ^ j * (2 * ((q / p ^ j) % p)) := by ring
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4_H2_R3.H3 := by
  intro p q j hp hp2 _ hjc
  have hex : ∃ d : ℕ, p ≤ 2 * ((q / p ^ d) % p) := by
    by_contra! hsmall
    have hlt := no_carry_of_small_digits hsmall j
    omega
  obtain ⟨d, hd⟩ := hex
  refine ⟨d, ?_⟩
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · omega
