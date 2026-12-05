import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2_H2_R1

-- Bound the number of contributing repeated prime powers.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2)).card ≤ K

-- Bound the depth of the congruence to minus one for a single such prime.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → 3 ≤ n.factorization p →
      Odd (n.factorization p) → p % 3 = 2 → (1 + p).factorization 3 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2.H2 := by
  intro ⟨K, hK⟩ ⟨D, hD⟩
  refine ⟨K * D, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p =>
    p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
    1 + p ∣ 1 + p ^ n.factorization p)
  change ∑ p ∈ S, (1 + p).factorization 3 ≤ K * D
  have hc : S.card ≤ K := by
    apply le_trans (Finset.card_le_card _) (hK n hn)
    intro p hp
    obtain ⟨hm, hne, he, ho, hr, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm, hne, he, ho, hr⟩
  calc
    _ ≤ ∑ _p ∈ S, D := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hm, hne, he, ho, hr, _⟩ := Finset.mem_filter.mp hp
      exact hD n hn p hm hne he ho hr
    _ = S.card * D := by simp
    _ ≤ K * D := Nat.mul_le_mul_right D hc

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2_H2_R1
