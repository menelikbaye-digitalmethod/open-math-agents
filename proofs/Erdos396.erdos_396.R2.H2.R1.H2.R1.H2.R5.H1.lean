import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R5

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R5.H1`

If every base-`p` digit of `q` is strictly below `p / 2`, then by induction
`2 * (q % p ^ j) < p ^ j` for all `j`, contradicting Kummer's theorem (`Nat.factorization_choose'`)
when `p ∣ q.centralBinom`.
-/

open Finset

lemma no_carry_of_small_digits {p q : ℕ}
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

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R5.H1 := by
  intro p q hp hdvd
  by_contra! hsmall
  have hnc := no_carry_of_small_digits hsmall
  have hpos : 1 ≤ q.centralBinom.factorization p :=
    (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero q)).mp hdvd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (q + q)))] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
  grind

