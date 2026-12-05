import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

/-! A finite sieve and a least-prime-factor reduction for the 257 case.
For a = v₂(n), the sieve excludes odd multiples of twelve numbers 8d.
Each certificate starts with a prime divisor of 2^(8d)+1. Following prime
divisors of successive p+1 reaches a square that cannot divide a simple
prime's successor. The two remaining tasks bound the least prime factor
of a/8 and bound a for each fixed value of that prime factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem exclude_classes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) :
    ∀ d ∈ ({3, 11, 29, 37, 53, 103, 113, 227, 239, 263, 277, 419} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : (257 : ℕ).Prime := by norm_num
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨successor, root, _, _, _, noSquare, _, _⟩ := facts hP hK balance
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  have start (d p : ℕ) (bad : padicValNat 2 n % (16 * d) = 8 * d)
      (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) (hd : p ∣ 1 + 2 ^ (8 * d)) : p ∈ P := by
    have hmod : padicValNat 2 n % (2 * (8 * d)) = 8 * d := by
      simpa only [← Nat.mul_assoc] using bad
    have hpow := one_add_pow_dvd_of_odd_mul (z := 2) hmod
    apply root p hp hp2 (by simpa only [Finset.mem_singleton] using hpz)
    rw [add_comm (2 ^ padicValNat 2 n) 1]
    exact hd.trans hpow
  have follow (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q ∣ p + 1) : q ∈ P :=
    successor q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  have stop (q p : ℕ) (hp : p ∈ P) (hq : q.Prime) (hq2 : q ≠ 2)
      (hqz : q ≠ 257) (hd : q * q ∣ p + 1) : False :=
    noSquare q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) p hp hd
  intro d hd bad
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h97 := start 3 97 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 7 97 h97 (by norm_num) (by decide) (by decide) (by decide)
  · have h229153 := start 11 229153 bad (by norm_num) (by decide) (by decide) (by decide)
    have h114577 := follow 114577 229153 h229153 (by norm_num) (by decide) (by decide) (by decide)
    have h971 := follow 971 114577 h114577 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 971 h971 (by norm_num) (by decide) (by decide) (by decide)
  · have h5569 := start 29 5569 bad (by norm_num) (by decide) (by decide) (by decide)
    have h557 := follow 557 5569 h5569 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 557 h557 (by norm_num) (by decide) (by decide) (by decide)
  · have h80513 := start 37 80513 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 80513 h80513 (by norm_num) (by decide) (by decide) (by decide)
  · have h1697 := start 53 1697 bad (by norm_num) (by decide) (by decide) (by decide)
    have h283 := follow 283 1697 h1697 (by norm_num) (by decide) (by decide) (by decide)
    have h71 := follow 71 283 h283 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 71 h71 (by norm_num) (by decide) (by decide) (by decide)
  · have h88993 := start 103 88993 bad (by norm_num) (by decide) (by decide) (by decide)
    have h44497 := follow 44497 88993 h88993 (by norm_num) (by decide) (by decide) (by decide)
    have h1171 := follow 1171 44497 h44497 (by norm_num) (by decide) (by decide) (by decide)
    have h293 := follow 293 1171 h1171 (by norm_num) (by decide) (by decide) (by decide)
    exact stop 7 293 h293 (by norm_num) (by decide) (by decide) (by decide)
  · have h3617 := start 113 3617 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 3617 h3617 (by norm_num) (by decide) (by decide) (by decide)
  · have h50849 := start 227 50849 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 50849 h50849 (by norm_num) (by decide) (by decide) (by decide)
  · have h7649 := start 239 7649 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 7649 h7649 (by norm_num) (by decide) (by decide) (by decide)
  · have h58913 := start 263 58913 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 58913 h58913 (by norm_num) (by decide) (by decide) (by decide)
  · have h17729 := start 277 17729 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 3 17729 h17729 (by norm_num) (by decide) (by decide) (by decide)
  · have h80449 := start 419 80449 bad (by norm_num) (by decide) (by decide) (by decide)
    exact stop 5 80449 h80449 (by norm_num) (by decide) (by decide) (by decide)

def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    8 < padicValNat 2 n →
    (∀ d ∈ ({3, 11, 29, 37, 53, 103, 113, 227, 239, 263, 277, 419} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    (padicValNat 2 n / 8).minFac ≤ D

def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    8 < padicValNat 2 n →
    (∀ d ∈ ({3, 11, 29, 37, 53, 103, 113, 227, 239, 263, 277, 419} : Finset ℕ),
      padicValNat 2 n % (16 * d) ≠ 8 * d) →
    padicValNat 2 n ≤ B (padicValNat 2 n / 8).minFac

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H1 := by
  rintro ⟨D, hD⟩ ⟨B, hB⟩
  refine ⟨max 8 (∑ j ∈ Finset.range (D + 1), B j), ?_⟩
  intro n hn hs ha he
  by_cases small : padicValNat 2 n ≤ 8
  · exact small.trans (le_max_left _ _)
  have large : 8 < padicValNat 2 n := by omega
  have sieve := exclude_classes hn hs
  have lower := hD n hn hs ha he large sieve
  have upper := hB n hn hs ha he large sieve
  have mem : (padicValNat 2 n / 8).minFac ∈ Finset.range (D + 1) :=
    Finset.mem_range.mpr (by omega)
  have sum_bound : B (padicValNat 2 n / 8).minFac ≤ ∑ j ∈ Finset.range (D + 1), B j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (B j)) mem
  exact (upper.trans sum_bound).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R2
