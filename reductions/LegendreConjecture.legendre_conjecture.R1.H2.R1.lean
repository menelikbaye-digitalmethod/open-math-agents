import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1

-- Reduction LegendreConjecture.legendre_conjecture.R1.H2.R1 of step LegendreConjecture.legendre_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Odd-Parity Offset Normalization of Legendre's Conjecture (`LegendreConjecture`)

Eliminates `Set.Ioo` from `OMA.R_LegendreConjecture_legendre_conjecture_R1.H2` by writing a prime
strictly between `n ^ 2` and `(n + 1) ^ 2` as `n ^ 2 + d` with `1 ≤ d ≤ 2 * n` and the necessary
odd-parity condition `(n + d) % 2 = 1` (since every prime greater than `1000 ^ 2` is odd and
`n ^ 2 ≡ n (mod 2)`).
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 1000 < n → ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * n ∧ (n + d) % 2 = 1 ∧ (n ^ 2 + d).Prime) →
  (∀ n : ℕ, 1000 < n → ∃ p ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2), Nat.Prime p)

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 * n ∧ (n + d) % 2 = 1 ∧ (n ^ 2 + d).Prime

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1
