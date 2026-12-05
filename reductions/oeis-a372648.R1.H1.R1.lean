import OMAReductions.R_oeis_a372648_R1
import Mathlib

namespace OMA.R_oeis_a372648_R1_H1_R1

/-- The finite range 1 ≤ n ≤ 10. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 10 → ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a372648.A237196 k = n

/-- The finite range 11 ≤ n ≤ 25. -/
def H2 : Prop := ∀ n : ℕ, 11 ≤ n → n ≤ 25 → ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a372648.A237196 k = n

/-- The finite range 26 ≤ n ≤ 50. -/
def H3 : Prop := ∀ n : ℕ, 26 ≤ n → n ≤ 50 → ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a372648.A237196 k = n

/-- The finite range 51 ≤ n ≤ 100. -/
def H4 : Prop := ∀ n : ℕ, 51 ≤ n → n ≤ 100 → ∃ k : ℕ, 1 ≤ k ∧ OMA.S_oeis_a372648.A237196 k = n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a372648_R1.H1 := by
  intro h1 h2 h3 h4 n hn_le hn_ge
  rcases Nat.lt_or_ge 10 n with h10 | h10
  · rcases Nat.lt_or_ge 25 n with h25 | h25
    · rcases Nat.lt_or_ge 50 n with h50 | h50
      · exact h4 n (by omega) hn_le
      · exact h3 n (by omega) h50
    · exact h2 n (by omega) h25
  · exact h1 n hn_ge h10

end OMA.R_oeis_a372648_R1_H1_R1