import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H2_R2

open scoped BigOperators

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤ C

def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 2 →
      ¬ 3 ^ k ∣ 1 + p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2.H2 := by
  rintro ⟨C, hC⟩ ⟨k, hk⟩
  refine ⟨C * k, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)
  have bound : ∀ p ∈ S, (1 + p).factorization 3 ≤ k := by
    intro p hp
    obtain ⟨hm, hodd, he, hr⟩ := Finset.mem_filter.mp hp
    have h := hk n hn p hm hodd he hr
    exact le_of_lt (lt_of_not_ge fun hle => h (dvd_trans (pow_dvd_pow 3 hle)
      (Nat.ordProj_dvd (1 + p) 3)))
  calc
    ∑ p ∈ S, (1 + p).factorization 3 ≤ ∑ _p ∈ S, k := Finset.sum_le_sum bound
    _ = S.card * k := by simp
    _ ≤ C * k := Nat.mul_le_mul_right k (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R2_H2_R2
