import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2
-- Credit: @stoyanov-x

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) →
    let b := ∑ p ∈ Q, (p + 1).factorization 2
    Odd (b + 7) → (b + 7).factorization 3 = 1 →
    (∑ p ∈ Q, (p + 1).factorization 3) = 3 →
    (2 ^ (b + 7) + 1) * (∏ p ∈ Q, (p + 1)) = 2 ^ b * 243 * (∏ p ∈ Q, p) →
    Q = ∅ → b + 7 ≤ 7

def H2 : Prop :=
  ∃ B : ℕ, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ p ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) →
    let b := ∑ p ∈ Q, (p + 1).factorization 2
    Odd (b + 7) → (b + 7).factorization 3 = 1 →
    (∑ p ∈ Q, (p + 1).factorization 3) = 3 →
    (2 ^ (b + 7) + 1) * (∏ p ∈ Q, (p + 1)) = 2 ^ b * 243 * (∏ p ∈ Q, p) →
    Q ≠ ∅ → b + 7 ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  rintro h1 ⟨B, hB⟩
  refine ⟨max 7 B, ?_⟩
  intro Q hQ
  dsimp only
  intro hodd hv3 hsum heq
  by_cases h0 : Q = ∅
  · exact (h1 Q hQ hodd hv3 hsum heq h0).trans (le_max_left 7 B)
  · exact (hB Q hQ hodd hv3 hsum heq h0).trans (le_max_right 7 B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
