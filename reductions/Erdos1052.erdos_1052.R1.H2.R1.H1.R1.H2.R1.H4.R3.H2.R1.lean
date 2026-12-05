import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3

/-! Five already supplies the unique factor of three. Explicit large prime divisors
of 2^d+1 therefore exclude every odd multiple of the listed exponents. The factor-balance argument follows the merged parent. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem exclude {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hzlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hf : 5 ∣ n)
    {d c : ℕ} (hc : c.Prime) (hlt : 2100 ≤ c)
    (h3c : c % 3 = 2) (hseed : c ∣ 2^d+1) :
    padicValNat 2 n % (2*d) ≠ d := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩)
    (by omega) hsimple
  obtain ⟨_, mem, unique, clash, _, nosq, _, zclash⟩ := facts hP (prime_dvd_prime_pow hz) E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have inside {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) (hpz : p ≠ z) : p ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using hpz⟩
  have h3 : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  have h5 (h : 5 ∣ n) : 5 ∈ P := inside (by norm_num) (by decide) h (by omega)
  rw [← Nat.factorization_def n Nat.prime_two]
  intro he
  let m := n.factorization 2
  change m % (2*d) = d at he
  have hm : m = d * (2*(m/(2*d))+1) := by
    have H := Nat.mod_add_div m (2*d)
    rw [he] at H
    calc m = d + (2*d)*(m/(2*d)) := H.symm
         _ = _ := by ring
  have hodd : Odd (2*(m/(2*d))+1) := ⟨_, rfl⟩
  have hdiv := hodd.nat_add_dvd_pow_add_pow (2^d) 1
  simp only [one_pow, ← pow_mul] at hdiv
  have hcseed : c ∣ 2^m+1 := by
    conv_rhs => rw [hm]
    exact hseed.trans hdiv
  have hcm := mem c hc (by omega) (by simp; omega) hcseed
  have eq := unique 3 (by norm_num) (by decide) h3 c hcm 5 (h5 hf) (by omega) (by decide)
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({46, 62, 82, 94, 146, 194} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    ((padicValNat 2 n % 8 = 4 ∧ z = 17) ∨ (padicValNat 2 n % 16 = 8 ∧ z = 257)) →
    (∀ d ∈ ({76, 116, 164, 268, 284, 56, 296, 536} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels hf h3 cases
  rcases cases with h | h
  · apply le_trans _ (le_max_left A B)
    apply hA n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels hf h3 h
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact exclude hn hz h7 hlt hs hf (c := 30269) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 8681) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 10169) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 3761) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 9929) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 3881) (by norm_num) (by decide) (by decide) (by decide +kernel)
  · apply le_trans _ (le_max_right A B)
    apply hB n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels hf h3 h
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exclude hn hz h7 hlt hs hf (c := 148961) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 59393) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 13121) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 75041) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 2273) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 5153) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 80513) (by norm_num) (by decide) (by decide) (by decide +kernel)
    · exact exclude hn hz h7 hlt hs hf (c := 4289) (by norm_num) (by decide) (by decide) (by decide +kernel)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1
