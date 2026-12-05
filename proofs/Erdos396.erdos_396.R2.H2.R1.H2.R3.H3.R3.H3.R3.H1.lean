import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3
import Mathlib

/-! # Proof of `Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H3.R3.H1` -/

open Finset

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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3_H3_R3.H1 := by
  intro p n hp hlt
  have : Fact p.Prime := ⟨hp⟩
  have hleg := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hlt' : (Nat.digits p (n + n)).sum < (Nat.digits p n).sum + (Nat.digits p n).sum := by
    simpa [two_mul] using hlt
  have hpos_mul : 0 < (p - 1) * padicValNat p ((n + n).choose n) := by omega
  have hpos_val : 0 < padicValNat p ((n + n).choose n) := by
    by_contra h0
    have hz : padicValNat p ((n + n).choose n) = 0 := by omega
    rw [hz, mul_zero] at hpos_mul; omega
  have hfac_pos : 0 < ((n + n).choose n).factorization p := by
    rw [Nat.factorization_def _ hp]; exact hpos_val
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))] at hfac_pos
  by_contra! hsmall
  have hnc := no_carry_of_small_digits hsmall
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hfac_pos
  have hc := (mem_filter.mp hj).2
  have hltj := hnc j; omega
