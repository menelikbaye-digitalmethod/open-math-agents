import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3

/-- Reducing the unitary divisor product modulo three forces an even odd-prime count. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → Even (padicValNat 2 n) →
    0 < padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 6 = 1) →
    Even (n.primeFactors.erase 2).card

/-- Uniform bound on the even odd-prime counts in the repeated-witness family. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
    ¬ 3 ∣ n ∧
    11 ≤ (n.primeFactors.erase 2).card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) ∧
    ∃ r ∈ n.primeFactors.erase 2,
      r % 3 = 2 ∧ Even (n.factorization r) ∧
      r ∣ 2 ^ padicValNat 2 n + 1 ∧
      r * (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n) →
    Even (n.primeFactors.erase 2).card → (n.primeFactors.erase 2).card ≤ B

/-- Fixed-component finiteness for unitary perfect numbers. -/
def H3 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ (n.primeFactors.erase 2).card = k}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H3_R4.H2 := by
  rintro parity ⟨B, bound⟩ fibers
  have cover := (Set.finite_Iic B).biUnion (fun k _ => fibers k)
  apply cover.subset
  intro n hn
  have hnBound := bound n hn
  obtain ⟨hp, he, ha, _, _, _, _, hm, _⟩ := hn
  have hk := parity n hp he (by omega) (fun p h => (hm p h).2)
  exact Set.mem_iUnion₂.mpr ⟨_, hnBound hk, hp, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R6_H3_R4_H2_R3
