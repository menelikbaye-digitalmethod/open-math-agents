import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

/-! The prime 25342605037666235678081 divides 2^472 + 1. Its successor
forces both 29 and 73, and the latter forces 37 and then 19.
Thus 5 divides the successors of two distinct simple primes, contradicting
uniqueness in the unitary divisor sum. The two Lucas certificates below
verify the large prime using the factorization of its predecessor. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private theorem power_by_squaring {M : Type*} [Monoid M] (a : M) (e : ℕ) :
    a ^ e = npowBinRec e a := by
  induction e with
  | zero => simp [npowBinRec_zero]
  | succ e ih => rw [pow_succ, npowBinRec_succ, ih]

private theorem prime_231388057 : Nat.Prime 231388057 := by
  apply lucas_primality 231388057 (5 : ZMod 231388057)
  · rw [power_by_squaring]
    decide +kernel
  · intro q hq hdiv
    rw [show ((231388057 : ℕ) - 1) = 2^3 * 3^3 * 1071241 by decide] at hdiv
    have prime_div {p : ℕ} (hp : p.Prime) := Nat.prime_dvd_prime_iff_eq hq hp
    simp only [hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (3 : ℕ) ≠ 0),
      prime_div Nat.prime_two,
      prime_div Nat.prime_three,
      prime_div (by norm_num : Nat.Prime 1071241), or_assoc] at hdiv
    rcases hdiv with rfl | rfl | rfl <;> rw [power_by_squaring] <;> decide +kernel

private theorem prime_seed : Nat.Prime 25342605037666235678081 := by
  apply lucas_primality 25342605037666235678081 (3 : ZMod 25342605037666235678081)
  · rw [power_by_squaring]
    decide +kernel
  · intro q hq hdiv
    rw [show ((25342605037666235678081 : ℕ) - 1) = 2^7 * 5 * 59 * 41771 * 69439 * 231388057 by decide] at hdiv
    have prime_div {p : ℕ} (hp : p.Prime) := Nat.prime_dvd_prime_iff_eq hq hp
    simp only [hq.dvd_mul, hq.prime.dvd_pow_iff_dvd (by decide : (7 : ℕ) ≠ 0),
      prime_div Nat.prime_two,
      prime_div (by norm_num : Nat.Prime 5),
      prime_div (by norm_num : Nat.Prime 59),
      prime_div (by norm_num : Nat.Prime 41771),
      prime_div (by norm_num : Nat.Prime 69439),
      prime_div prime_231388057, or_assoc] at hdiv
    rcases hdiv with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [power_by_squaring] <;> decide +kernel

private theorem impossible_seed {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hrepeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (hclass : padicValNat 2 n % 944 = 472) : False := by
  classical
  have hn : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hodd hthree
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h2 =>
      hthree ((hrepeated r).mp ⟨hp, hodd, (hp.pow_dvd_iff_le_factorization hn).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn⟩
  obtain ⟨hP, hbalance⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he, Nat.factorization_def n Nat.prime_two] at hbalance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨succ_mem, root_mem, unique, _⟩ := facts hP hK hbalance
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 472) hclass
  have hroot := root_mem 25342605037666235678081 prime_seed (by decide) (by decide)
    (dvd_trans (show 25342605037666235678081 ∣ (2:ℕ)^472+1 by decide +kernel) hd)
  have h29 := succ_mem 29 (by norm_num) (by decide) (by decide) _ hroot (by decide +kernel)
  have h73 := succ_mem 73 (by norm_num) (by decide) (by decide) _ hroot (by decide +kernel)
  have h37 := succ_mem 37 (by norm_num) (by decide) (by decide) _ h73 (by decide)
  have h19 := succ_mem 19 (by norm_num) (by decide) (by decide) _ h37 (by decide)
  exact (by decide : (19:ℕ) ≠ 29)
    (unique 5 (by norm_num) (by decide) (by decide) _ h19 _ h29 (by decide) (by decide))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hr he _ _ _ hclass _ _ _
  exact (impossible_seed h hr he hclass).elim

