import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Finset

/-- The primes in `Q` for which `q + 1` has no odd prime factor, i.e. `q` is a Mersenne prime. -/
private def mersenneLike (Q : Finset ℕ) : Finset ℕ :=
  Q.filter fun q => ((q + 1).primeFactorsList.filter fun p => p != 2).length = 0

/-- The subset of the Mersenne-like primes in `Q` supplied directly by the binary seed. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉
      ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    ((mersenneLike Q).filter fun q => q ∣ 2 ^ (2 ^ k * m) + 1).card ≤ B

/-- The subset of the Mersenne-like primes in `Q` not supplied directly by the binary seed. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ (m : ℕ) (Q : Finset ℕ),
    (k = 14 ∨ 17 ≤ k) → Odd m →
    (∀ q ∈ Q, q.Prime ∧ q ∉
      ({2, 3, 5, 7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    (2 ^ (2 ^ k * m) + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (2 ^ k * m) * 10935 * (∏ q ∈ Q, q) →
    ((mersenneLike Q).filter fun q => ¬ q ∣ 2 ^ (2 ^ k * m) + 1).card ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  rintro hseed hchain k
  obtain ⟨B₁, hB₁⟩ := hseed k
  obtain ⟨B₂, hB₂⟩ := hchain k
  refine ⟨B₁ + B₂, ?_⟩
  intro m Q hk hm hprimes heq
  have h₁ := hB₁ m Q hk hm hprimes heq
  have h₂ := hB₂ m Q hk hm hprimes heq
  have hsum := Finset.card_filter_add_card_filter_not
    (s := mersenneLike Q) (p := fun q : ℕ => q ∣ 2 ^ (2 ^ k * m) + 1)
  simp only [mersenneLike] at h₁ h₂ hsum
  rw [← hsum]
  exact add_le_add h₁ h₂

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
