import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2

-- Reduction Erdos1052.erdos_1052.R5.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R5.H2.R2.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2

-- A prime square in a finite product comes from one repeated factor
-- or from two distinct factors carrying the same prime.
def H1 : Prop :=
  ∀ (s : Finset ℕ) (f : ℕ → ℕ) (q : ℕ), q.Prime → q ^ 2 ∣ ∏ p ∈ s, f p →
    (∃ p ∈ s, q ^ 2 ∣ f p) ∨
    (∃ p ∈ s, ∃ r ∈ s, p ≠ r ∧ q ∣ f p ∧ q ∣ f r)

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
      (∃ p ∈ n.primeFactors, q ^ 2 ∣ 1 + p ^ n.factorization p) →
      q ≤ 2 * padicValNat 2 n

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ n → Even (n.factorization q) →
      (∃ p ∈ n.primeFactors, ∃ r ∈ n.primeFactors, p ≠ r ∧
        q ∣ 1 + p ^ n.factorization p ∧ q ∣ 1 + r ^ n.factorization r) →
      q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2.H2 := by
  rintro hprod ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hgt _ q hq hqn he hsq _ _ _
  have hd : q ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right hsq 2
  rcases hprod n.primeFactors (fun p => 1 + p ^ n.factorization p) q hq hd with h | h
  · exact hA n hn (lt_of_le_of_lt (le_max_left _ _) hgt) q hq hqn he h
  · exact hB n hn (lt_of_le_of_lt (le_max_right _ _) hgt) q hq hqn he h

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R2
