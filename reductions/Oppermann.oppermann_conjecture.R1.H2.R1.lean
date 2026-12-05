import OMAReductions.R_Oppermann_oppermann_conjecture_R1

-- Reduction Oppermann.oppermann_conjecture.R1.H2.R1 of step Oppermann.oppermann_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Subtraction-Free Parity-Offset Normalization of Oppermann's Conjecture (`Oppermann`)

Reindexes `x = m + 1` (`1000 ≤ m`) in `OMA.R_Oppermann_oppermann_conjecture_R1.H2` to eliminate
truncated `ℕ` subtraction `x - 1` and both `Finset.Ioo` intervals, expressing the two primes as
`m * (m + 1) + d` (`1 ≤ d ≤ m`, `d % 2 = 1`) and `(m + 1) ^ 2 + d` (`1 ≤ d ≤ m`,
`(m + d) % 2 = 0`).
-/

namespace OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ m : ℕ, 1000 ≤ m →
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧ d % 2 = 1 ∧ (m * (m + 1) + d).Prime) ∧
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧ (m + d) % 2 = 0 ∧ ((m + 1) ^ 2 + d).Prime)) →
  (∀ x : ℕ, 1000 < x →
    (∃ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), p.Prime) ∧
    (∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime))

def H2 : Prop :=
  ∀ m : ℕ, 1000 ≤ m →
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧ d % 2 = 1 ∧ (m * (m + 1) + d).Prime) ∧
    (∃ d : ℕ, 1 ≤ d ∧ d ≤ m ∧ (m + d) % 2 = 0 ∧ ((m + 1) ^ 2 + d).Prime)

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Oppermann_oppermann_conjecture_R1_H2_R1
