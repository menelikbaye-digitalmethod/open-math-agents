import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1

/-! The mandatory simple factor five already contributes one factor of three.
Trace a second such contribution through the successors of the repeated prime. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_prime_pow five_dvd_two_pow_add_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro n z hn hz hsmall hs ha he
  have hn0 : n ≠ 0 := hn.2.ne'
  have hzrange : z = 11 ∨ z = 17 ∨ z = 19 := by simpa using hsmall
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn0 hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn0⟩) hz2 simple
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  obtain ⟨down,seed,unique,_,_,_,repeated,_⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization z) hz) E
  have ha' : n.factorization 2 % 4 = 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have five : 5 ∈ P := seed 5 (by decide) (by decide) (by simp; omega)
    (five_dvd_two_pow_add_one ha')
  have collision (p : ℕ) (hp : p ∈ P) (hne : p ≠ 5) (h3 : 3 ∣ p+1) : False :=
    hne (unique 3 (by decide) (by decide) (by simp; omega) p hp 5 five h3 (by decide))
  have source (d p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ z)
      (factor : p ∣ 1 + z^d) (res : n.factorization z % (2*d) = d) : p ∈ P :=
    repeated p hp hp2 (by simpa using hpz) (factor.trans (one_add_pow_dvd_of_odd_mul res))
  have nextPrime (p q : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
      (hd : q ∣ p+1) : q ∈ P := down q hq hq2 (by simpa using hqz) p hp hd
  rcases hzrange with rfl | rfl | rfl
  · change 64 ∣ n.factorization 11
    by_contra bad
    exact collision 257 (source 32 257 (by norm_num) (by decide) (by decide) (by decide) (by omega))
      (by decide) (by decide)
  · change 256 ∣ n.factorization 17
    by_contra bad
    have cases : n.factorization 17 % 64 = 32 ∨ n.factorization 17 % 128 = 64 ∨
      n.factorization 17 % 256 = 128 := by omega
    rcases cases with h | h | h
    · exact collision 1409 (source 32 1409 (by norm_num) (by decide) (by decide) (by decide) h)
        (by decide) (by decide)
    · exact collision 138497 (source 64 138497 (by norm_num) (by decide) (by decide) (by decide) h)
        (by decide) (by decide)
    · exact collision 3329 (source 128 3329 (by norm_num) (by decide) (by decide) (by decide) h)
        (by decide) (by decide)
  · change 256 ∣ n.factorization 19
    by_contra bad
    have cases : n.factorization 19 % 64 = 32 ∨ n.factorization 19 % 128 = 64 ∨
      n.factorization 19 % 256 = 128 := by omega
    rcases cases with h | h | h
    · have root := source 32 151681 (by norm_num) (by decide) (by decide) (by decide) h
      have terminal := nextPrime 151681 149 root (by norm_num) (by decide) (by decide) (by decide)
      exact collision 149 terminal (by decide) (by decide)
    · have root := source 64 87553 (by norm_num) (by decide) (by decide) (by decide) h
      have middle := nextPrime 87553 43777 root (by norm_num) (by decide) (by decide) (by decide)
      have terminal := nextPrime 43777 53 middle (by norm_num) (by decide) (by decide) (by decide)
      exact collision 53 terminal (by decide) (by decide)
    · exact collision 257 (source 128 257 (by norm_num) (by decide) (by decide) (by decide) h)
        (by decide) (by decide)
