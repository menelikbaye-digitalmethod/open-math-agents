import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Exclude the exponent class 332 modulo 664 by a repeated prime source. -/

namespace OMAProof.UnitaryPerfect332

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- The list-based Lucas certificate is adapted from the merged
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1 reduction.
private lemma prime_of_lucas_list (n g : ℕ) (f : List (ℕ × ℕ))
    (hf : n - 1 = (f.map fun x => x.1 ^ x.2).prod)
    (hunit : (g : ZMod n) ^ (n - 1) = 1)
    (hcert : ∀ x ∈ f, x.1.Prime ∧ (g : ZMod n) ^ ((n - 1) / x.1) ≠ 1) :
    n.Prime := by
  refine lucas_primality n (g : ZMod n) hunit ?_
  intro q hq hd
  rw [hf] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hxprime, hxpow⟩ := hcert x hx
  have he := (Nat.prime_dvd_prime_iff_eq hq hxprime).mp (hq.dvd_of_dvd_pow hqr)
  rwa [he]

private theorem prime_490520489 : Nat.Prime 490520489 := by
  refine prime_of_lucas_list 490520489 3
    [(2, 3), (5233, 1), (11717, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5233 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 11717 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_580837 : Nat.Prime 580837 := by
  refine prime_of_lucas_list 580837 5
    [(2, 2), (3, 1), (97, 1), (499, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 97 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 499 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_859638761 : Nat.Prime 859638761 := by
  refine prime_of_lucas_list 859638761 3
    [(2, 3), (5, 1), (37, 1), (580837, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 37 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_580837, by reduce_mod_char; decide +kernel⟩

private theorem prime_6877110089 : Nat.Prime 6877110089 := by
  refine prime_of_lucas_list 6877110089 3
    [(2, 3), (859638761, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_859638761, by reduce_mod_char; decide +kernel⟩

private theorem prime_715219449257 : Nat.Prime 715219449257 := by
  refine prime_of_lucas_list 715219449257 3
    [(2, 3), (13, 1), (6877110089, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 13 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_6877110089, by reduce_mod_char; decide +kernel⟩

private theorem prime_226697 : Nat.Prime 226697 := by
  refine prime_of_lucas_list 226697 3
    [(2, 3), (43, 1), (659, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 43 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 659 by norm_num), by reduce_mod_char; decide +kernel⟩

private theorem prime_53807065687951 : Nat.Prime 53807065687951 := by
  refine prime_of_lucas_list 53807065687951 6
    [(2, 1), (3, 1), (5, 2), (47, 1), (131, 1), (257, 1), (226697, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 5 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 47 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 131 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 257 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_226697, by reduce_mod_char; decide +kernel⟩

private theorem prime_692709477974487648734443327 : Nat.Prime 692709477974487648734443327 := by
  refine prime_of_lucas_list 692709477974487648734443327 3
    [(2, 1), (3, 2), (715219449257, 1), (53807065687951, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_715219449257, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_53807065687951, by reduce_mod_char; decide +kernel⟩

private theorem prime_14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := by
  refine prime_of_lucas_list 14767689550320172808742174828062347720350769 7
    [(2, 4), (3, 1), (83, 1), (10909, 1), (490520489, 1), (692709477974487648734443327, 1)] (by norm_num) (by reduce_mod_char) ?_
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(show Nat.Prime 2 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 3 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 83 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨(show Nat.Prime 10909 by norm_num), by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_490520489, by reduce_mod_char; decide +kernel⟩
  · exact ⟨prime_692709477974487648734443327, by reduce_mod_char; decide +kernel⟩

-- The two prime divisors of 2^332 + 1 used below force a repeated 5.
-- See the Cunningham table 2+, row 332:
-- https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt
private lemma exclude_332 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (exponent : m % 664 = 332) : False := by
  have factors_of_three : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨successor, root, unique, _, _, _, _, _⟩ := facts hP factors_of_three balance
  have divides := two_pow_add_one_dvd_of_odd_mul (d := 332) exponent
  have large_root : 14767689550320172808742174828062347720350769 ∈ P :=
    root 14767689550320172808742174828062347720350769 prime_14767689550320172808742174828062347720350769 (by norm_num) (by simp)
      ((show 14767689550320172808742174828062347720350769 ∣ 2 ^ (332 : ℕ) + 1 by
        decide +kernel).trans divides)
  have small_root : 11953 ∈ P :=
    root 11953 (by norm_num) (by norm_num) (by simp)
      ((show (11953 : ℕ) ∣ 2 ^ (332 : ℕ) + 1 by decide +kernel).trans divides)
  have p139 : 139 ∈ P :=
    successor 139 (by norm_num) (by norm_num) (by simp) 11953 small_root (by norm_num)
  exact (show 14767689550320172808742174828062347720350769 ≠ (139 : ℕ) by norm_num)
    (unique 5 (by norm_num) (by norm_num) (by simp) 14767689550320172808742174828062347720350769 large_root
      139 p139 (by norm_num) (by norm_num))

end OMAProof.UnitaryPerfect332

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, fun n perfect repeated exponent_three _ _ _ _ _ congruence _ => ?_⟩
  have nonzero : n ≠ 0 := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr not_two not_three
    have prime := Nat.prime_of_mem_primeFactors hr
    have positive := prime.factorization_pos_of_dvd nonzero (Nat.dvd_of_mem_primeFactors hr)
    have not_repeated : ¬ 2 ≤ n.factorization r := fun h =>
      not_three ((repeated r).mp ⟨prime, not_two, (prime.pow_dvd_iff_le_factorization nonzero).mpr h⟩)
    omega
  have divides_three : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have prime_three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, divides_three, nonzero⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one perfect prime_three (by norm_num) simple
  rw [exponent_three, Nat.factorization_def n Nat.prime_two] at balance
  exact (OMAProof.UnitaryPerfect332.exclude_332 hP balance congruence).elim
