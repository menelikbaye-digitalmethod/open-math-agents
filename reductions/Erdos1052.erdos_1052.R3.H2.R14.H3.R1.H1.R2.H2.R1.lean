import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P →
    2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → P % 4 = 1 → 2 * P ≤ 1 + r ^ n.factorization r →
    1 ≤ a → 2 ^ a + 1 ∣ n → (∀ c : ℕ, 1 + P ≠ 2 ^ c) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ a + 1 →
      2 ^ (padicValNat 2 a + 1) ∣ q - 1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ n.factorization r →
      2 ^ (padicValNat 2 (n.factorization r) + 1) ∣ q - 1) →
    ∀ q ∈ (P ^ n.factorization P - 1).primeFactors, q ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P →
    2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → P % 4 = 1 → 2 * P ≤ 1 + r ^ n.factorization r →
    1 ≤ a → 2 ^ a + 1 ∣ n → (∀ c : ℕ, 1 + P ≠ 2 ^ c) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ a + 1 →
      2 ^ (padicValNat 2 a + 1) ∣ q - 1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ n.factorization r →
      2 ^ (padicValNat 2 (n.factorization r) + 1) ∣ q - 1) →
    ∀ q ∈ (P ^ n.factorization P + 1).primeFactors, q ≤ K

/-- The fixed-gap smooth number theorem for two integers differing by two. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ M : ℕ, ∀ x : ℕ, 2 ≤ x →
    (∀ q ∈ (x - 1).primeFactors, q ≤ B) →
    (∀ q ∈ (x + 1).primeFactors, q ≤ B) → x ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R2.H2 := by
  rintro ⟨L, left⟩ ⟨R, right⟩ gap
  obtain ⟨M, bound⟩ := gap (max L R)
  refine ⟨M + 1, ?_⟩
  intro n P r hn a hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2
  have hl := left n P r hn hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2
  have hh := right n P r hn hP h5 hmax hr h3 hlt he hev hd hm hs ha hseed hpow hcl hq hc1 hc2
  have hpos : 0 < n.factorization P := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hP)
  have hp : P ≤ P ^ n.factorization P := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < P) hpos
  have hx := bound (P ^ n.factorization P) (by omega)
    (fun q h => (hl q h).trans (le_max_left _ _))
    (fun q h => (hh q h).trans (le_max_right _ _))
  have sub : n.primeFactors ⊆ Finset.range (M + 1) := by
    intro q h
    exact Finset.mem_range.mpr (by have := hmax q h; omega)
  simpa using Finset.card_le_card sub

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R2_H2_R1
