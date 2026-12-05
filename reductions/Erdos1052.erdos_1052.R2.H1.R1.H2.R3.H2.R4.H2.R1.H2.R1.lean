import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1

/-!
Fix a repeated odd prime q. In the exponent e of q in a unitary perfect
number write e = q^t u with u prime to q. Bounding t controls the length
of a q-power tower. Bounding u controls the exponent that remains in the
direct-return test p ∣ q^u + 1 for simple donors p ≡ -1 mod q.
This refines the merged repeated-core reduction by weed1231.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1

/-- Uniform control of the q-part of the exponent. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    q.Prime → q ≠ 2 → q ∣ n → 2 ≤ n.factorization q →
    ∃ t u : ℕ, t ≤ T ∧ ¬ q ∣ u ∧ n.factorization q = q ^ t * u

/-- Uniform control of its q-free part. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    q.Prime → q ≠ 2 → q ∣ n → 2 ≤ n.factorization q →
    ∀ t u : ℕ, ¬ q ∣ u → n.factorization q = q ^ t * u → u ≤ U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1.H2 := by
  intro tower core q
  obtain ⟨T, ht⟩ := tower q
  obtain ⟨U, hu⟩ := core q
  refine ⟨q ^ T * U, ?_⟩
  intro n perf four prime odd divides repeated
  obtain ⟨t, u, bound, free, eq⟩ := ht n perf four prime odd divides repeated
  have small := hu n perf four prime odd divides repeated t u free eq
  rw [eq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right prime.pos bound) small

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R1_H2_R1
