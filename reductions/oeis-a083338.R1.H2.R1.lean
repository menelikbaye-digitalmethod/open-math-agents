import OMAReductions.R_oeis_a083338_R1

/-!
# Reduction oeis-a083338.R1.H2.R1: residue-class split of odd ternary-Goldbach targets

The parent asks that every odd integer `n ≥ 7` is a sum of three primes. Odd
targets split into the two arithmetic progressions `n ≡ 1 (mod 4)` (H1) and
`n ≡ 3 (mod 4)` (H2), which have different admissible residue patterns for the
three summands modulo `4`.
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a083338_R1_H2_R1

/-- Odd ternary-Goldbach targets with `n ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 7 ≤ n → n % 4 = 1 →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

/-- Odd ternary-Goldbach targets with `n ≡ 3 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 7 ≤ n → n % 4 = 3 →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1.H2 := by
  intro h1 h3 n hn hn7
  have : n % 4 = 1 ∨ n % 4 = 3 := by
    have : n % 2 = 1 := Nat.odd_iff.mp hn
    omega
  rcases this with h | h
  · exact h1 n hn hn7 h
  · exact h3 n hn hn7 h

end OMA.R_oeis_a083338_R1_H2_R1
