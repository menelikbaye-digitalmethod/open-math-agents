import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H2.R3.H3`

Term-by-term Euclidean division gives `(2 * q) / p ^ j - 2 * (q / p ^ j) = if p ^ j ≤ 2 * (q % p ^ j) then 1 else 0`,
so the Legendre quotient-difference sum on `Icc 1 (Nat.log p (2 * q))` equals the Kummer
carry count `(Nat.centralBinom q).factorization p`.
-/

open Finset

private lemma carry_indicator {d n : ℕ} (hd : 0 < d) :
    (2 * n) / d - 2 * (n / d) = if d ≤ 2 * (n % d) then 1 else 0 := by
  have hmod : n % d < d := Nat.mod_lt n hd
  have hdiv : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  split_ifs with h
  · have hmul : d * (2 * (n / d) + 1) = 2 * (d * (n / d)) + d := by ring
    have h2 : 2 * n = d * (2 * (n / d) + 1) + (2 * (n % d) - d) := by omega
    have hlt : 2 * (n % d) - d < d := by omega
    have hq : (2 * n) / d = 2 * (n / d) + 1 := by
      rw [h2, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]
    omega
  · have hmul : d * (2 * (n / d)) = 2 * (d * (n / d)) := by ring
    have h2 : 2 * n = d * (2 * (n / d)) + 2 * (n % d) := by omega
    have hlt : 2 * (n % d) < d := by omega
    have hq : (2 * n) / d = 2 * (n / d) := by
      rw [h2, Nat.mul_add_div hd, Nat.div_eq_of_lt hlt, add_zero]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4_H2_R3.H3 := by
  intro p q hp
  have hcb_fac : (Nat.centralBinom q).factorization p =
      ((Ico 1 (Nat.log p (q + q) + 1)).filter (fun j => p ^ j ≤ q % p ^ j + q % p ^ j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))]
  rw [hcb_fac]
  have hsum_eq :
      ∑ j ∈ Icc 1 (Nat.log p (2 * q)), ((2 * q) / p ^ j - 2 * (q / p ^ j)) =
      ((Icc 1 (Nat.log p (2 * q))).filter (fun j => p ^ j ≤ 2 * (q % p ^ j))).card := by
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ => carry_indicator (pow_pos hp.pos j)
  rw [hsum_eq]
  apply Finset.card_le_card
  intro j hj
  rw [mem_filter, mem_Icc] at hj
  rw [mem_filter, mem_Ico]
  refine ⟨⟨hj.1.1, ?_⟩, ?_⟩
  · rw [← two_mul]; omega
  · omega

