import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R6 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2
-- Credit: @ChristFollower873461

/-!
# a = 2 (mod 4), sixteen repeated primes: what is left is z = 23, 41, 53 with two known simple primes

The unitary perfect number n has one repeated odd prime z, one of 23, 37, 41, 53, 61, 71, 79, 83, 97,
137, 139, 157, 173, 199, 229, 331, the exponent of z is divisible by 32 and a = v2(n) is 2 mod 4.
P is the set of simple odd primes.

Proved below (`lower_kill` of the parent reduction): if 13 is simple then 7 is simple
(13 + 1 = 2 * 7), and then 31 is not simple (3, 5, 7, 13, 31 give 2.0327 > 2) and 103, 127 are not both
simple (3, 5, 7, 13, 103, 127 give 2.0040 > 2).

The cases are chosen so that the frontier search of the merged `z = 13` and `z = 17` sibling steps
(by @aroth01 and @cristian-frunze; it takes z as a parameter) closes on H1, H2 and H3; I ran its
port for every z listed, from the start state with the named primes excluded:
* H1: 13 not simple. Closes for all sixteen z in at most 180 steps.
* H2: 31 not simple and z not 23, 41, 53. Closes for the other thirteen z in at most 1266 steps.
* H3: 31 not simple, and 103 not simple (z = 23) or 127 not simple (z = 41, 53). Closes in 260, 54
  and 221 steps.
* H4: the rest. Here 13 is simple, 31 is not, and z = 23 with 103 simple and 127 not, or z = 41, 53
  with 127 simple and 103 not. With these primes allowed the search follows near-solutions and does
  not close.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R6

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 kill_7_13_31 kill_7_13_103_127)

/-- 13 does not divide n (all sixteen primes z). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 13 ∣ n → padicValNat 2 n ≤ A

/-- 31 does not divide n, and z is not 23, 41 or 53. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 31 ∣ n → z ≠ 23 → z ≠ 41 → z ≠ 53 → padicValNat 2 n ≤ A

/-- 31 does not divide n; z = 23 and 103 does not divide n, or z is 41 or 53 and 127 does not divide n. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ¬ 31 ∣ n →
    ((z = 23 ∧ ¬ 103 ∣ n) ∨ ((z = 41 ∨ z = 53) ∧ ¬ 127 ∣ n)) → padicValNat 2 n ≤ A

/-- The remaining core: 13 divides n and 31 does not; z = 23 with 103 and without 127, or z = 41, 53 with 127 and
without 103. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    (z ∈ ({23, 37, 41, 53} : Finset ℕ) ∨ (61 ≤ z ∧ z < 823 ∧
      z ∉ ({67, 73, 89, 101, 103, 107, 109, 113, 127, 131, 149, 151, 163, 167, 179, 181, 191, 193, 197,
      211, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313,
      317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
      439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557,
      563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
      661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
      797, 809, 811, 821} : Finset ℕ))) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    13 ∣ n → ¬ 31 ∣ n →
    ((z = 23 ∧ 103 ∣ n ∧ ¬ 127 ∣ n) ∨ ((z = 41 ∨ z = 53) ∧ 127 ∣ n ∧ ¬ 103 ∣ n)) → padicValNat 2 n ≤ A

/-- `a = 2 (mod 4)`: `13` and `31` are not both simple primes. -/
theorem core_in {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h13 : 13 ∈ P) (h31 : 31 ∈ P) : False := by
  obtain ⟨h3P, h5P, -, -⟩ := setup5 hP hz (by omega) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) h7z 13 h13 (by norm_num)
  exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31

/-- `a = 2 (mod 4)`: `13`, `103` and `127` are not all simple primes. -/
theorem core_three {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h127 : 127 ∈ P) : False := by
  obtain ⟨h3P, h5P, -, -⟩ := setup5 hP hz (by omega) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    omega
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) h7z 13 h13 (by norm_num)
  exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), fun n h z hz hzl hS he h20 h28 ha => ?_⟩
  have b1 : A1 ≤ max A1 (max A2 (max A3 A4)) := le_max_left _ _
  have b2 : A2 ≤ max A1 (max A2 (max A3 A4)) := (le_max_left _ _).trans (le_max_right _ _)
  have b3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have b4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  by_cases d13 : 13 ∣ n
  swap
  · exact (h1 n h z hz hzl hS he h20 h28 ha d13).trans b1
  have hz23 : z = 23 ∨ 37 ≤ z := by
    rcases hzl with hmem | ⟨h61, -, -⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> norm_num
    · right
      omega
  have hz103 : z ≠ 103 := by
    rintro rfl
    rcases hzl with hmem | ⟨-, -, hnot⟩
    · exact absurd hmem (by decide)
    · exact hnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self 103 _)))))
  have hz127 : z ≠ 127 := by
    rintro rfl
    rcases hzl with hmem | ⟨-, -, hnot⟩
    · exact absurd hmem (by decide)
    · exact hnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self 127 _)))))))))
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz2 : z ≠ 2 := ((hS z).mpr rfl).2.1
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ z →
      (q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) ↔ q ∣ n) := by
    intro q hq hq2 hqz
    simp [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, hq, hq2, hqz, h.2.ne']
  have m13 := mem 13 (by norm_num) (by norm_num) (by omega)
  have m31 := mem 31 (by norm_num) (by norm_num) (by omega)
  have m103 := mem 103 (by norm_num) (by norm_num) (Ne.symm hz103)
  have m127 := mem 127 (by norm_num) (by norm_num) (Ne.symm hz127)
  by_cases d31 : 31 ∣ n
  · exact (core_in hP hz (by omega) E ha (m13.mpr d13) (m31.mpr d31)).elim
  have kill : 103 ∣ n → 127 ∣ n → False := fun d103 d127 =>
    core_three hP hz (by omega) E ha (m13.mpr d13) (m103.mpr d103) (m127.mpr d127)
  by_cases e23 : z = 23
  · by_cases d103 : 103 ∣ n
    · by_cases d127 : 127 ∣ n
      · exact (kill d103 d127).elim
      · exact (h4 n h z hz hzl hS he h20 h28 ha d13 d31 (Or.inl ⟨e23, d103, d127⟩)).trans b4
    · exact (h3 n h z hz hzl hS he h20 h28 ha d31 (Or.inl ⟨e23, d103⟩)).trans b3
  by_cases e4153 : z = 41 ∨ z = 53
  · by_cases d127 : 127 ∣ n
    · by_cases d103 : 103 ∣ n
      · exact (kill d103 d127).elim
      · exact (h4 n h z hz hzl hS he h20 h28 ha d13 d31 (Or.inr ⟨e4153, d127, d103⟩)).trans b4
    · exact (h3 n h z hz hzl hS he h20 h28 ha d31 (Or.inr ⟨e4153, d127⟩)).trans b3
  · push Not at e4153
    exact (h2 n h z hz hzl hS he h20 h28 ha d31 e23 e4153.1 e4153.2).trans b2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R6
