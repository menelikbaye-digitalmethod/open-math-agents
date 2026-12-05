import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1

-- Reduction of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H1.R1.H1
-- Credit: @vantawhiteout
-- Splits the final disjunction into its two independent branches.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    ¬ 3 ∣ n → 136 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 16 = 8 → 257 ∈ S →
    (257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ↔ padicValNat 2 n % 4112 = 2056) →
    padicValNat 2 n % 4112 = 2056 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∃ z ∈ S, z < S.card + 3) →
    ¬ 3 ∣ n → 136 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 16 = 8 → 257 ∈ S →
    (257 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ↔ padicValNat 2 n % 4112 = 2056) →
    ((∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧ q % 1542 = 1027 ∧
        4111 ≤ q ∧ 257 ∣ 1 + q) ∨
      (∃ q ∈ S, q ≠ 257 ∧ 257 ∣ 1 + q ^ n.factorization q)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn S hS hcard hsmall h3 hv hm1 hm2 hex hodd hsq h16 h257 hequiv hdisj
  rcases hdisj with h2056 | hother
  · exact (hA1 n hn S hS hcard hsmall h3 hv hm1 hm2 hex hodd hsq h16 h257 hequiv h2056).trans
      (Nat.le_max_left A1 A2)
  · exact (hA2 n hn S hS hcard hsmall h3 hv hm1 hm2 hex hodd hsq h16 h257 hequiv hother).trans
      (Nat.le_max_right A1 A2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
