import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3_H1_R1

open scoped BigOperators

-- Bound the number of odd components whose successor contains a factor of three.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => 0 < (1 + p ^ n.factorization p).factorization 3)).card ≤ C

-- Bound the multiplicity in the successor of any single prime-power component.
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3.H1 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨D + C * D, ?_⟩
  intro n hn hd ha _ hbal _ _ _ _
  let s := (n.primeFactors.erase 2).erase 3
  let v := fun p : ℕ => (1 + p ^ n.factorization p).factorization 3
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_def n Nat.prime_two]
    omega
  have hhead := hD n hn hd 2 htwo
  rw [Nat.factorization_def n Nat.prime_two] at hhead
  rw [hbal]
  apply Nat.add_le_add hhead
  calc
    ∑ p ∈ s, v p = ∑ p ∈ s.filter (fun p => 0 < v p), v p := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hout
      simp [hp] at hout
      omega
    _ ≤ ∑ _p ∈ s.filter (fun p => 0 < v p), D := by
      apply Finset.sum_le_sum
      intro p hp
      exact hD n hn hd p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
        (Finset.mem_filter.mp hp).1))
    _ ≤ C * D := by
      simpa using Nat.mul_le_mul_right D (hC n hn hd)

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3_H1_R1
