import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R2

open Finset
open scoped Classical

/-- An odd prime of multiplicity one has a unique source in the unitary divisor product. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ r ∈ n.primeFactors, r ≠ 2 → n.factorization r = 1 →
    ∃! p : ℕ, p ∈ n.primeFactors ∧ r ∣ p ^ n.factorization p + 1

/-- Sum the private primitive prime divisors of the repeated odd components.
The coprimality condition excludes every prime supplied by any other component. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  4 ≤ S.card →
    (∑ p ∈ R, (S.filter (fun r =>
      r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p ∧
      ∀ q ∈ n.primeFactors, q ≠ p → ¬ r ∣ q ^ n.factorization q + 1)).card) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4.H1 := by
  classical
  intro unique ⟨B, bound⟩
  refine ⟨B, ?_⟩
  intro n hn S R four
  let privateSet := fun p : ℕ => S.filter (fun r =>
    r ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod r) = 2 * n.factorization p ∧
    ∀ q ∈ n.primeFactors, q ≠ p → ¬ r ∣ q ^ n.factorization q + 1)
  apply le_trans _ (bound n hn four)
  apply le_trans _ (card_biUnion_le (s := R) (t := privateSet))
  apply card_le_card
  intro r hr
  obtain ⟨hs, p, hp, hd, ho⟩ := mem_filter.mp hr
  obtain ⟨hrn, hodd, hone⟩ := mem_filter.mp hs
  obtain ⟨u, _, huniq⟩ := unique n hn r hrn hodd hone
  apply mem_biUnion.mpr
  refine ⟨p, hp, mem_filter.mpr ⟨hs, hd, ho, ?_⟩⟩
  intro q hq hne hdiv
  exact hne ((huniq q ⟨hq, hdiv⟩).trans (huniq p ⟨(mem_filter.mp hp).1, hd⟩).symm)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H1_R2
