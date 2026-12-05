import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2_H3_R1

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      1 + p ∣ 1 + p ^ n.factorization p)).filter
      (fun p => 0 < (n.factorization p).factorization 3)).card ≤ C

def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      1 + p ∣ 1 + p ^ n.factorization p),
      (n.factorization p).factorization 3 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2.H3 := by
  intro ⟨C, hc⟩ ⟨D, hd⟩
  refine ⟨C * D, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      1 + p ∣ 1 + p ^ n.factorization p)
  let w := fun p : ℕ => (n.factorization p).factorization 3
  let T := S.filter (fun p => 0 < w p)
  change ∑ p ∈ S, w p ≤ C * D
  calc
    ∑ p ∈ S, w p = ∑ p ∈ T, w p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hpt
      by_contra h
      exact hpt (Finset.mem_filter.mpr ⟨hp, Nat.pos_of_ne_zero h⟩)
    _ ≤ ∑ _p ∈ T, D := Finset.sum_le_sum fun p hp =>
      hd n hn p (Finset.mem_filter.mp hp).1
    _ = T.card * D := by simp
    _ ≤ C * D := Nat.mul_le_mul_right D (hc n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2_H3_R1
