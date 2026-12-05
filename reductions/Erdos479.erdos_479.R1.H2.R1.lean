import OMAReductions.R_Erdos479_erdos_479_R1

-- Reduction Erdos479.erdos_479.R1.H2.R1 of step Erdos479.erdos_479.R1.H2
-- Credit: @PetrouilFan

namespace OMA.R_Erdos479_erdos_479_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℤ, k ≠ 1 →
    ¬ (k = 0 ∨ k = -1 ∨ k = -2 ∨ ∃ i : ℕ, 1 ≤ i ∧ k = 2 ^ i) →
      { n : ℕ | n.Prime ∧ (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite

def H2 : Prop :=
  ∀ k : ℤ,
    { n : ℕ | n.Prime ∧ (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] } ⊆
      { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }

theorem main : H1 → H2 → OMA.R_Erdos479_erdos_479_R1.H2 := by
  intro h1 h2 k hk hnk
  exact (h1 k hk hnk).mono (h2 k)

end OMA.R_Erdos479_erdos_479_R1_H2_R1
