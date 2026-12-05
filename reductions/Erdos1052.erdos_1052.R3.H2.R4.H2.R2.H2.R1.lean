import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2

/-! Bound the exponent by reconstructing it from its prime powers. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2_H2_R1

/-- Only finitely many primes occur in the exponents of two. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ (padicValNat 2 n).primeFactors, p ≤ P

/-- For each fixed prime, its multiplicity in the exponents of two is bounded. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (padicValNat 2 n).factorization p ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2.H2 := by
  classical
  rintro ⟨P, hP⟩ hk
  have bounds (p : ℕ) : ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (padicValNat 2 n).factorization p ≤ k := by
    by_cases hp : p.Prime
    · exact hk p hp
    · exact ⟨0, fun n _ => by simp [Nat.factorization_eq_zero_of_not_prime _ hp]⟩
  choose k h using bounds
  let C := ∏ p ∈ Finset.Icc 1 P, p ^ k p
  refine ⟨1 + 2 ^ C, ?_⟩
  intro n hn
  let a := padicValNat 2 n
  have ha : a ≤ C := by
    by_cases hz : a = 0
    · simp [hz]
    calc
      a = ∏ p ∈ a.primeFactors, p ^ a.factorization p :=
        Nat.prod_primeFactors_pow_factorization hz
      _ ≤ ∏ p ∈ a.primeFactors, p ^ k p := by
        apply Finset.prod_le_prod'
        intro p hp
        exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos (h p n hn)
      _ ≤ C := by
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          exact Finset.mem_Icc.mpr ⟨(Nat.mem_primeFactors.mp hp).1.pos, hP n hn p hp⟩
        · intro p hp hpa
          exact one_le_pow₀ (Finset.mem_Icc.mp hp).1
  let F := 1 + 2 ^ a
  refine ⟨F, dvd_refl _, ?_, ?_⟩
  · change F ≤ F ^ 2
    simpa only [pow_two] using Nat.le_mul_self F
  · intro p hp
    exact (Nat.le_of_dvd (by dsimp [F]; positivity) (Nat.mem_primeFactors.mp hp).2.1).trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) ha) 1)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R2_H2_R1
