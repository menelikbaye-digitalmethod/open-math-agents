import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1
-- Credit: @torlakciksahin

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1

open scoped BigOperators

-- q + 1 consumes 0 of the two remaining powers of 5.
def H1 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → q < 4194305 →
    (q % 18 = 5 ∨ q % 18 = 11) →
    (∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ({2, 3, 5} : Finset ℕ)) →
    (q + 1).factorization 5 = 0 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    q ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, q} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ (((n.primeFactors.erase 2).erase 5).erase 79).erase q, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A

-- q + 1 consumes 1 of the two remaining powers of 5.
def H2 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → q < 4194305 →
    (q % 18 = 5 ∨ q % 18 = 11) →
    (∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ({2, 3, 5} : Finset ℕ)) →
    (q + 1).factorization 5 = 1 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    q ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, q} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ (((n.primeFactors.erase 2).erase 5).erase 79).erase q, (p + 1).factorization 5 ≤ 1 →
    padicValNat 2 n ≤ A

-- q + 1 consumes 2 of the two remaining powers of 5.
def H3 : Prop := ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → q < 4194305 →
    (q % 18 = 5 ∨ q % 18 = 11) →
    (∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ({2, 3, 5} : Finset ℕ)) →
    (q + 1).factorization 5 = 2 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    q ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, q} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ (((n.primeFactors.erase 2).erase 5).erase 79).erase q, (p + 1).factorization 5 ≤ 0 →
    padicValNat 2 n ≤ A

lemma residual_ledger {q n k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hqResidue : q % 18 = 5 ∨ q % 18 = 11) (hn : Erdos1052.IsUnitaryPerfect n)
    (hqn : q ∣ n) (hvaluation : (q + 1).factorization 5 = k)
    (hledger : ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79,
      (p + 1).factorization 5 ≤ 2) :
    ∑ p ∈ (((n.primeFactors.erase 2).erase 5).erase 79).erase q,
      (p + 1).factorization 5 ≤ 2 - k := by
  have hq79 : q ≠ 79 := by omega
  have hpos : 0 < n := hn.2
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hpos.ne'⟩
  have hs : q ∈ ((n.primeFactors.erase 2).erase 5).erase 79 := by
    simp [Finset.mem_erase, hq2, hq5, hq79, hmem]
  have hsum := Finset.sum_erase_add _ (fun p : ℕ => (p + 1).factorization 5) hs
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro h0 h1 h2 q hq hq2 hq5 hq3 hqUpper hqResidue hqFive hqFactors
  have hcases : (q + 1).factorization 5 = 0 ∨ (q + 1).factorization 5 = 1 ∨
      (q + 1).factorization 5 = 2 := by omega
  rcases hcases with hcase | hcase | hcase
  · obtain ⟨A, hA⟩ := h0 q hq hq2 hq5 hq3 hqUpper hqResidue hqFactors hcase
    refine ⟨A, ?_⟩
    intro n hn hRepeated hFive hTwo hLower hqn h3 h79 h157 h313 hResidues hLedger
    exact hA n hn hRepeated hFive hTwo hLower hqn h3 h79 h157 h313 hResidues
      (residual_ledger hq hq2 hq5 hqResidue hn hqn hcase hLedger)
  · obtain ⟨A, hA⟩ := h1 q hq hq2 hq5 hq3 hqUpper hqResidue hqFactors hcase
    refine ⟨A, ?_⟩
    intro n hn hRepeated hFive hTwo hLower hqn h3 h79 h157 h313 hResidues hLedger
    exact hA n hn hRepeated hFive hTwo hLower hqn h3 h79 h157 h313 hResidues
      (residual_ledger hq hq2 hq5 hqResidue hn hqn hcase hLedger)
  · obtain ⟨A, hA⟩ := h2 q hq hq2 hq5 hq3 hqUpper hqResidue hqFactors hcase
    refine ⟨A, ?_⟩
    intro n hn hRepeated hFive hTwo hLower hqn h3 h79 h157 h313 hResidues hLedger
    exact hA n hn hRepeated hFive hTwo hLower hqn h3 h79 h157 h313 hResidues
      (residual_ledger hq hq2 hq5 hqResidue hn hqn hcase hLedger)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1

