import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1

/-!
A divisor of `4 ^ p + 1` congruent to 2 modulo 3 and coprime to
`2 * 5 * 23 * 41 * 53 * 97` forces a simple prime congruent to 2 modulo 3,
distinct from 5. The product identity excludes such a prime.

The concrete divisors come from the Cunningham Project Table 2LM
(https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt) and FactorDB
(https://factordb.com/). Lean checks their divisibility and residue properties.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (o25_exists_prime_two_mod_three setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
  (odd_half_divisor)

theorem excludes_divisor {m e z p F : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hz : z.Prime)
    (hzs : z ∈ ({23, 41, 53, 97} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * z ^ e * ∏ q ∈ P, q)
    (hm : m % 4 = 2) (hF : F ∣ 4 ^ p + 1)
    (hF3 : F % 3 = 2) (hFc : Nat.Coprime F (2 * 5 * 23 * 41 * 53 * 97)) :
    ¬ p ∣ m / 2 := by
  intro hp
  obtain ⟨q, hq, hqF, hq3⟩ := o25_exists_prime_two_mod_three hF3
  have hqExc : ¬ q ∣ (2 * 5 * 23 * 41 * 53 * 97) := by
    intro hd
    have h := Nat.dvd_gcd hqF hd
    rw [Nat.coprime_iff_gcd_eq_one.mp hFc] at h
    exact hq.ne_one (Nat.dvd_one.mp h)
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hqExc (by decide)
  have hq5 : q ≠ 5 := by
    rintro rfl
    exact hqExc (by decide)
  have hqz : q ≠ z := by
    rintro rfl
    apply hqExc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzs
    rcases hzs with rfl | rfl | rfl | rfl <;> decide
  have hz7 : 7 ≤ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzs
    omega
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨_, hroot, _⟩ := facts hP hK E
  obtain ⟨_, _, _, h3⟩ := setup5 hP hz hz7 E hm
  have hqP : q ∈ P := hroot q hq hq2 (by simpa using hqz)
    (hqF.trans (hF.trans (odd_half_divisor hm hp)))
  exact hq5 (h3 q hqP (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem certified_divisor {p : ℕ}
    (hp : p ∈ ({353, 593, 769, 857, 953, 977, 1193, 1433, 1553, 1801, 1913, 2129, 2161, 2521,
          2897, 3041, 3217, 3433, 3617} : Finset ℕ)) :
    ∃ F : ℕ, F ∣ 4 ^ p + 1 ∧ F % 3 = 2 ∧ Nat.Coprime F (2 * 5 * 23 * 41 * 53 * 97) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨541028249071570661, by decide +kernel, by decide, by decide⟩
  · exact ⟨23360190343863455255753897, by decide +kernel, by decide, by decide⟩
  · exact ⟨1508116661, by decide +kernel, by decide, by decide⟩
  · exact ⟨6871169125116761, by decide +kernel, by decide, by decide⟩
  · exact ⟨2809306768001, by decide +kernel, by decide, by decide⟩
  · exact ⟨415313933724293297909, by decide +kernel, by decide, by decide⟩
  · exact ⟨55665356141, by decide +kernel, by decide, by decide⟩
  · exact ⟨44461655778705001209464244077, by decide +kernel, by decide, by decide⟩
  · exact ⟨16733127737, by decide +kernel, by decide, by decide⟩
  · exact ⟨23233706849, by decide +kernel, by decide, by decide⟩
  · exact ⟨1591150987961, by decide +kernel, by decide, by decide⟩
  · exact ⟨451991976928000319496195197770521473, by decide +kernel, by decide, by decide⟩
  · exact ⟨14170964957, by decide +kernel, by decide, by decide⟩
  · exact ⟨61260733613, by decide +kernel, by decide, by decide⟩
  · exact ⟨2204128525673029019500650719633, by decide +kernel, by decide, by decide⟩
  · exact ⟨27355152184604175317, by decide +kernel, by decide, by decide⟩
  · exact ⟨4163542550985749, by decide +kernel, by decide, by decide⟩
  · exact ⟨250173846653, by decide +kernel, by decide, by decide⟩
  · exact ⟨68415036481349, by decide +kernel, by decide, by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem classifyIndex (p : ℕ) (hp : p.Prime) (hp127 : 127 < p)
    (hp8 : p % 8 = 1)
    (hold : p ∉ ({137, 193, 233, 241, 257, 281, 313, 337, 401, 409, 433, 449, 457, 521,
          569, 577, 601, 617, 641, 673, 761, 809, 881, 929, 937} : Finset ℕ))
    (hp4000 : p ≤ 4000)
    (hnew : p ∉ ({1129, 1153, 1201, 1217, 1249, 1289, 1297, 1321, 1361, 1409, 1481, 1489, 1601, 1609,
          1657, 1697, 1721, 1753, 1777, 1873, 1889, 1993, 2017, 2081, 2089, 2113, 2137, 2153,
          2273, 2281, 2297, 2377, 2393, 2417, 2441, 2473, 2593, 2609, 2617, 2633, 2689, 2713,
          2729, 2753, 2777, 2801, 2833, 2857, 2953, 2969, 3001, 3049, 3089, 3121, 3137, 3169,
          3209, 3257, 3313, 3329, 3361, 3449, 3457, 3529, 3593, 3673, 3697, 3769, 3793, 3833,
          3881, 3889, 3929, 1009, 1033, 1049, 1097} : Finset ℕ)) :
    p = 2657 ∨ p = 3761 ∨ p ∈ ({353, 593, 769, 857, 953, 977, 1193, 1433, 1553, 1801, 1913, 2129, 2161, 2521,
          2897, 3041, 3217, 3433, 3617} : Finset ℕ) := by
  have hpk : 8 * (p / 8) + 1 = p := by omega
  have checked : (List.range 500).all (fun k =>
      let d := 8 * k + 1
      decide (d ≤ 127) || decide (d.minFac ≠ d) ||
      [137, 193, 233, 241, 257, 281, 313, 337, 401, 409, 433, 449,
        457, 521, 569, 577, 601, 617, 641, 673, 761, 809, 881, 929,
        937].contains d ||
      [1129, 1153, 1201, 1217, 1249, 1289, 1297, 1321, 1361, 1409, 1481, 1489,
        1601, 1609, 1657, 1697, 1721, 1753, 1777, 1873, 1889, 1993, 2017, 2081,
        2089, 2113, 2137, 2153, 2273, 2281, 2297, 2377, 2393, 2417, 2441, 2473,
        2593, 2609, 2617, 2633, 2689, 2713, 2729, 2753, 2777, 2801, 2833, 2857,
        2953, 2969, 3001, 3049, 3089, 3121, 3137, 3169, 3209, 3257, 3313, 3329,
        3361, 3449, 3457, 3529, 3593, 3673, 3697, 3769, 3793, 3833, 3881, 3889,
        3929, 1009, 1033, 1049, 1097].contains d ||
      (d == 2657) || (d == 3761) || [353, 593, 769, 857, 953, 977, 1193, 1433, 1553, 1801, 1913, 2129,
        2161, 2521, 2897, 3041, 3217, 3433, 3617].contains d) = true := by
    decide +kernel
  have h := List.all_eq_true.mp checked (p / 8) (List.mem_range.mpr (by omega))
  dsimp only at h
  rw [hpk] at h
  simp only [Bool.or_eq_true_iff, decide_eq_true_eq, List.contains_iff_mem, beq_iff_eq, or_assoc] at h
  rcases h with h | h | h | h | h
  · exact (Nat.not_le_of_lt hp127 h).elim
  · exact (h hp.minFac_eq).elim
  · exact (hold (by simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false] using h)).elim
  · exact (hnew (by simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false] using h)).elim
  · simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
      List.not_mem_nil, or_false] using h

/-- The remaining case with the prime index `2657`. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    2657 ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

/-- The remaining case with the prime index `3761`. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    3761 ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro h1 h2 p hp hp127 hp8 hold hp4000 hnew
  rcases classifyIndex p hp hp127 hp8 hold hp4000 hnew with rfl | rfl | hex
  · exact h1
  · exact h2
  · obtain ⟨F, hd, h3, hc⟩ := certified_divisor hex
    refine ⟨0, ?_⟩
    intro n hn z hz hzs hS he h20 h28 hm hpdiv
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
    obtain ⟨hP, E⟩ := kernel_balance_one hn
      (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    exact (excludes_divisor hP hz hzs E hm hd h3 hc hpdiv).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1
