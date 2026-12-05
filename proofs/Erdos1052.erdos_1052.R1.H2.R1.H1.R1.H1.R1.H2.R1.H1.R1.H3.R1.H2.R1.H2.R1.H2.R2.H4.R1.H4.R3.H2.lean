import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R3
import Mathlib

/-!
# Four congruence classes for unitary perfect numbers

The unitary divisor sum forces prime divisors of $2^a+1$ and of successors of
simple primes into the prime factorization. Each chain forces an odd prime other
than $3$ to occur twice in the divisor sum, which equals $2n$.

The four prime chains are due to @ReSparkOS in the merged proofs in #110192.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R1_H4_R3.H2 := by
  refine ⟨0, ?_⟩
  rintro n hn hrepeat ⟨k, hk, ha⟩
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      hp3 ((hrepeat p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hrepeat 3).mpr rfl).2.2
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3mem (by decide) hsimple
  have hThree : ∀ p : ℕ, p.Prime → p ∣ 3 ^ n.factorization 3 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨memOfSucc, memOfPow, uniqueSucc, _, _, squareFreeSucc, _, _⟩ :=
    facts hP hThree hbalance
  have notThree {p : ℕ} (hp : 3 < p) : p ∉ ({3} : Finset ℕ) :=
    fun h => (Nat.ne_of_gt hp) (Finset.mem_singleton.mp h)
  have forceFromPow (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
      (hd : p ∣ 2 ^ n.factorization 2 + 1) : p ∈ P :=
    memOfPow p hp (by omega) (notThree hp3) hd
  have forceFromSucc (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) {q : ℕ}
      (hq : q ∈ P) (hd : p ∣ q + 1) : p ∈ P :=
    memOfSucc p hp (by omega) (notThree hp3) q hq hd
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  have hmod : n.factorization 2 % (2 * (8 * k)) = 8 * k := by
    rwa [← Nat.mul_assoc]
  have hd := two_pow_add_one_dvd_of_odd_mul hmod
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  have hmod8 : n.factorization 2 % (2 * 8) = 8 := by
    rw [← Nat.mod_mod_of_dvd _ (dvd_mul_right 16 k), ha]
    rcases hk with rfl | rfl | rfl | rfl <;> decide
  have h257 : 257 ∈ P := forceFromPow 257 (by norm_num) (by decide)
    ((by decide : 257 ∣ 2 ^ 8 + 1).trans (two_pow_add_one_dvd_of_odd_mul hmod8))
  have h43 : 43 ∈ P := forceFromSucc 43 (by norm_num) (by decide) h257 (by decide)
  rcases hk with rfl | rfl | rfl | rfl
  · have hdiv : 451937 ∣ 2 ^ (8 * 487) + 1 := by decide +kernel
    have h451937 : 451937 ∈ P := forceFromPow 451937 (by norm_num) (by decide) (hdiv.trans hd)
    have h75323 : 75323 ∈ P := forceFromSucc 75323 (by norm_num) (by decide) h451937 (by decide)
    have h6277 : 6277 ∈ P := forceFromSucc 6277 (by norm_num) (by decide) h75323 (by decide)
    exact (by decide : 257 ≠ 6277)
      (uniqueSucc 43 (by norm_num) (by decide) (notThree (by decide))
        257 h257 6277 h6277 (by decide) (by decide))
  · have hdiv : 16097 ∣ 2 ^ (8 * 503) + 1 := by decide +kernel
    have h16097 : 16097 ∈ P := forceFromPow 16097 (by norm_num) (by decide) (hdiv.trans hd)
    have h2683 : 2683 ∈ P := forceFromSucc 2683 (by norm_num) (by decide) h16097 (by decide)
    exact (by decide : 43 ≠ 2683)
      (uniqueSucc 11 (by norm_num) (by decide) (notThree (by decide))
        43 h43 2683 h2683 (by decide) (by decide))
  · have hdiv : 686177 ∣ 2 ^ (8 * 523) + 1 := by decide +kernel
    have h686177 : 686177 ∈ P := forceFromPow 686177 (by norm_num) (by decide) (hdiv.trans hd)
    have h97 : 97 ∈ P := forceFromSucc 97 (by norm_num) (by decide) h686177 (by decide)
    exact squareFreeSucc 7 (by norm_num) (by decide) (notThree (by decide)) 97 h97 (by decide)
  · have hdiv : 1452833 ∣ 2 ^ (8 * 547) + 1 := by decide +kernel
    have h1452833 : 1452833 ∈ P := forceFromPow 1452833 (by norm_num) (by decide) (hdiv.trans hd)
    have h80713 : 80713 ∈ P := forceFromSucc 80713 (by norm_num) (by decide) h1452833 (by decide)
    have h40357 : 40357 ∈ P := forceFromSucc 40357 (by norm_num) (by decide) h80713 (by decide)
    have h1187 : 1187 ∈ P := forceFromSucc 1187 (by norm_num) (by decide) h40357 (by decide)
    exact (by decide : 43 ≠ 1187)
      (uniqueSucc 11 (by norm_num) (by decide) (notThree (by decide))
        43 h43 1187 h1187 (by decide) (by decide))
