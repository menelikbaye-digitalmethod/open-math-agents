import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R4.H1.R3.H2.R2.H3.R2 of step Erdos1052.erdos_1052.R4.H1.R3.H2.R2.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2

def H1 : Prop :=
  ∀ p e : ℕ, p % 3 = 2 → Odd e →
    (1 + p ^ e).factorization 3 = (1 + p).factorization 3 + e.factorization 3

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      1 + p ∣ 1 + p ^ n.factorization p), (1 + p).factorization 3 ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      1 + p ∣ 1 + p ^ n.factorization p), (n.factorization p).factorization 3 ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H3 := by
  intro lift ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A + B, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p =>
      p ≠ 2 ∧ 3 ≤ n.factorization p ∧ Odd (n.factorization p) ∧ p % 3 = 2 ∧
      1 + p ∣ 1 + p ^ n.factorization p)
  have eqn : ∀ p ∈ S, (1 + p ^ n.factorization p).factorization 3 =
      (1 + p).factorization 3 + (n.factorization p).factorization 3 := by
    intro p hp
    obtain ⟨_, _, ho, hm, _⟩ := (Finset.mem_filter.mp hp).2
    exact lift p _ hm ho
  change ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 3 ≤ A + B
  rw [Finset.sum_congr rfl eqn, Finset.sum_add_distrib]
  exact Nat.add_le_add (ha n hn) (hb n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H3_R2
