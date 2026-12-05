import OMAReductions.R_oeis_a069837_R1

namespace OMA.R_oeis_a069837_R1_H2_R1

/-- The first 28 lengths in the remaining range, checked by explicit prime witnesses. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 128 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

/-- Prime-digit witnesses for lengths greater than 128. -/
def H2 : Prop :=
  ∀ n : ℕ, 128 < n → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

theorem main : H1 → H2 → OMA.R_oeis_a069837_R1.H2 := by
  intro h1 h2 n hn
  rcases le_or_gt n 128 with h | h
  · exact h1 n hn h
  · exact h2 n h

end OMA.R_oeis_a069837_R1_H2_R1
