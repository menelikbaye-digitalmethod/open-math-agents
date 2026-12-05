import OMAReductions.R_oeis_a071636_R1

-- Reduction oeis-a071636.R1.H2.R1 of step oeis-a071636.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a071636_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 13 ≤ k →
    ∃ a : ℕ,
      (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨
      (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 12 ≤ k →
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime

def H3 : Prop :=
  ∀ k : ℕ, 12 ≤ k →
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a071636_R1.H2 := by
  intro h1 h2 h3 n hlarge hmod
  let k := n / 24
  have hn : n = 24 * k + n % 24 := by
    dsimp [k]
    omega
  have hcases : n % 24 = 6 ∨ n % 24 = 14 ∨ n % 24 = 22 := by omega
  rcases hcases with h | h | h
  · obtain ⟨a, ⟨ha, hp, hq⟩ | ⟨ha, hp, hq⟩⟩ := h1 k (by omega)
    · exact ⟨_, _, hp, hq, by omega, by omega, by omega⟩
    · exact ⟨_, _, hp, hq, by omega, by omega, by omega⟩
  · obtain ⟨a, ha, hp, hq⟩ := h2 k (by omega)
    exact ⟨_, _, hp, hq, by omega, by omega, by omega⟩
  · obtain ⟨a, ha, hp, hq⟩ := h3 k (by omega)
    exact ⟨_, _, hp, hq, by omega, by omega, by omega⟩

end OMA.R_oeis_a071636_R1_H2_R1
