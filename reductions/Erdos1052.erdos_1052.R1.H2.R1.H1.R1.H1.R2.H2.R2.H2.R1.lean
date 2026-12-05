import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R2.H2
-- Credit: @builtfirst-ops
-- Covering congruences for the Cunningham chain 2^j*(r-1)+1.
-- 2 is a primitive root mod 5 and mod 11, so unless 5 | r-1 (resp. 11 | r-1)
-- some member with j ≤ 3 (resp. j ≤ 9) is a proper multiple of 5 (resp. 11):
-- members are 1 mod 3 and never equal 5 or 11. Mod 7, 2 generates the squares,
-- so if r-1 is a non-residue mod 7 a member with j ∈ {3,4,5} is a multiple of 7
-- that exceeds 7. The leaves keep only 55 | r-1 with r-1 ≡ 0 (H1) or a
-- nonzero square (H2) mod 7.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R1

def H1 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      (r - 1) % 5 = 0 → (r - 1) % 11 = 0 → (r - 1) % 7 = 0 →
      ∃ j ≤ B, 2^j * (r-1) + 1 ∉ n.primeFactors

def H2 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    ∀ r ∈ n.primeFactors, r % 3 = 1 → ¬ ((r+1)/2).Prime →
      (r - 1) % 5 = 0 → (r - 1) % 11 = 0 →
      ((r - 1) % 7 = 1 ∨ (r - 1) % 7 = 2 ∨ (r - 1) % 7 = 4) →
      ∃ j ≤ B, 2^j * (r-1) + 1 ∉ n.primeFactors

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 E
  obtain ⟨B1, hB1⟩ := h1 E
  obtain ⟨B2, hB2⟩ := h2 E
  refine ⟨B1 + B2 + 9, ?_⟩
  intro n hn hu hc hd he r hr hm hs
  have r2 := (Nat.prime_of_mem_primeFactors hr).two_le
  have key : ∀ j p : ℕ, p.Prime → p ∣ 2^j*(r-1)+1 → 2^j*(r-1)+1 ≠ p → j ≤ B1 + B2 + 9 →
      ∃ j ≤ B1 + B2 + 9, 2^j*(r-1)+1 ∉ n.primeFactors :=
    fun j p hp hdv hne hj => ⟨j, hj, fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors h)).mp hdv).symm⟩
  by_cases h5 : (r - 1) % 5 = 0
  swap
  · have : (r-1) % 5 = 1 ∨ (r-1) % 5 = 2 ∨ (r-1) % 5 = 3 ∨ (r-1) % 5 = 4 := by omega
    rcases this with h | h | h | h
    · exact key 2 5 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 1 5 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 3 5 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 0 5 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
  by_cases h11 : (r - 1) % 11 = 0
  swap
  · have : (r-1) % 11 = 1 ∨ (r-1) % 11 = 2 ∨ (r-1) % 11 = 3 ∨ (r-1) % 11 = 4 ∨
        (r-1) % 11 = 5 ∨ (r-1) % 11 = 6 ∨ (r-1) % 11 = 7 ∨ (r-1) % 11 = 8 ∨
        (r-1) % 11 = 9 ∨ (r-1) % 11 = 10 := by omega
    rcases this with h | h | h | h | h | h | h | h | h | h
    · exact key 5 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 4 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 7 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 3 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 1 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 6 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 8 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 2 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 9 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
    · exact key 0 11 (by norm_num) (by simp only [Nat.reducePow]; omega)
        (by simp only [Nat.reducePow]; omega) (by omega)
  have : (r-1) % 7 = 0 ∨ (r-1) % 7 = 1 ∨ (r-1) % 7 = 2 ∨ (r-1) % 7 = 3 ∨
      (r-1) % 7 = 4 ∨ (r-1) % 7 = 5 ∨ (r-1) % 7 = 6 := by omega
  rcases this with h | h | h | h | h | h | h
  · obtain ⟨j, hj, hg⟩ := hB1 n hn hu hc hd he r hr hm hs h5 h11 h
    exact ⟨j, by omega, hg⟩
  · obtain ⟨j, hj, hg⟩ := hB2 n hn hu hc hd he r hr hm hs h5 h11 (Or.inl h)
    exact ⟨j, by omega, hg⟩
  · obtain ⟨j, hj, hg⟩ := hB2 n hn hu hc hd he r hr hm hs h5 h11 (Or.inr (Or.inl h))
    exact ⟨j, by omega, hg⟩
  · exact key 4 7 (by norm_num) (by simp only [Nat.reducePow]; omega)
      (by simp only [Nat.reducePow]; omega) (by omega)
  · obtain ⟨j, hj, hg⟩ := hB2 n hn hu hc hd he r hr hm hs h5 h11 (Or.inr (Or.inr h))
    exact ⟨j, by omega, hg⟩
  · exact key 5 7 (by norm_num) (by simp only [Nat.reducePow]; omega)
      (by simp only [Nat.reducePow]; omega) (by omega)
  · exact key 3 7 (by norm_num) (by simp only [Nat.reducePow]; omega)
      (by simp only [Nat.reducePow]; omega) (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H2_R1
