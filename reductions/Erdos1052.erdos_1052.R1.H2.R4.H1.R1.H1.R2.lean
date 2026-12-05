import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R4.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R4.H1.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2

/-- Bound the number of distinct least factors of the odd cofactors at one level. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) |>.filter
      (fun p => (1 + p).factorization 2 = k)
    (S.image (fun p : ℕ => ((1 + p) / 2 ^ k).minFac)).card ≤ B

/-- Bound the multiplicity of an odd cofactor label supported repeatedly in n. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q : ℕ, 2 ≤ n.factorization q →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) |>.filter
      (fun p => (1 + p).factorization 2 = k)
    (S.filter (fun p => ((1 + p) / 2 ^ k).minFac = q)).card ≤ B

/-- A collision at a fixed level forces a repeated prime factor of n.
The cofactor one determines p uniquely. Every other label divides each
corresponding unitary divisor-sum factor. -/
def H3 : Prop :=
  ∀ n k q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) |>.filter
      (fun p => (1 + p).factorization 2 = k)
    1 < (S.filter (fun p => ((1 + p) / 2 ^ k).minFac = q)).card →
    2 ≤ n.factorization q

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1.H1 := by
  intro labels repeated collision k
  obtain ⟨D, hD⟩ := labels k
  obtain ⟨B, hB⟩ := repeated k
  refine ⟨max 1 B * D, fun n hn hns => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) |>.filter
      (fun p => (1 + p).factorization 2 = k)
  let f := fun p : ℕ => ((1 + p) / 2 ^ k).minFac
  change S.card ≤ _
  apply (Finset.card_le_mul_card_image S (max 1 B) ?_).trans
    (Nat.mul_le_mul_left _ (hD n hn hns))
  intro q _
  by_cases hs : (S.filter (fun p => f p = q)).card ≤ 1
  · exact hs.trans (le_max_left _ _)
  · exact (hB n hn hns q (collision n k q hn (lt_of_not_ge hs))).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R2
