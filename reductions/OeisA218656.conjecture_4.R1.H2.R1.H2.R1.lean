import OMAReductions.R_OeisA218656_conjecture_4_R1_H2_R1

/-!
# Reduction OeisA218656.conjecture_4.R1.H2.R1.H2.R1: even vs odd composite odd-parts

The parent asks, for every `n > 499999` with `2n+1` composite, for a coprime
endpoint pair whose 16th-power sum is free of squared primes `q ≡ 1 (mod 32)`.
That family splits into even `n` (H1) and odd `n` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1

/-- The composite-`2n+1` search for even `n > 499999`. -/
def H1 : Prop :=
  ∀ n : ℕ, 499999 < n → Even n → ¬ (2 * n + 1).Prime → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧
    x.Coprime (2 * n + 1 - x) ∧ ∀ q : ℕ, q.Prime → q % 32 = 1 →
      q ^ 2 ≤ x ^ 16 + (2 * n + 1 - x) ^ 16 → ¬ q ∣ x ^ 16 + (2 * n + 1 - x) ^ 16

/-- The composite-`2n+1` search for odd `n > 499999`. -/
def H2 : Prop :=
  ∀ n : ℕ, 499999 < n → Odd n → ¬ (2 * n + 1).Prime → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧
    x.Coprime (2 * n + 1 - x) ∧ ∀ q : ℕ, q.Prime → q % 32 = 1 →
      q ^ 2 ≤ x ^ 16 + (2 * n + 1 - x) ^ 16 → ¬ q ∣ x ^ 16 + (2 * n + 1 - x) ^ 16

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_4_R1_H2_R1.H2 := by
  intro heven hodd n hn hcomp
  rcases Nat.even_or_odd n with h | h
  · exact heven n hn h hcomp
  · exact hodd n hn h hcomp

end OMA.R_OeisA218656_conjecture_4_R1_H2_R1_H2_R1
