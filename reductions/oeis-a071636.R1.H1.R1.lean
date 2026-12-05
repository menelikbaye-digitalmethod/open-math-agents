import OMAReductions.R_oeis_a071636_R1

-- Reduction oeis-a071636.R1.H1.R1 of step oeis-a071636.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a071636_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n % 24 = 2 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 13 ∧ q % 24 = 13 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 24 = 10 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = n

def H3 : Prop :=
  ∀ n : ℕ, 300 < n → n % 24 = 18 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a071636_R1.H1 := by
  intro h1 h2 h3 n hlarge hmod
  have hcases : n % 24 = 2 ∨ n % 24 = 10 ∨ n % 24 = 18 := by omega
  rcases hcases with h | h | h
  · obtain ⟨p, q, hp, hq, hp24, hq24, hsum⟩ := h1 n hlarge h
    exact ⟨p, q, hp, hq, by omega, by omega, hsum⟩
  · obtain ⟨p, q, hp, hq, hp24, hq24, hsum⟩ := h2 n hlarge h
    exact ⟨p, q, hp, hq, by omega, by omega, hsum⟩
  · obtain ⟨p, q, hp, hq, hp24, hq24, hsum⟩ := h3 n hlarge h
    exact ⟨p, q, hp, hq, by omega, by omega, hsum⟩

end OMA.R_oeis_a071636_R1_H1_R1
