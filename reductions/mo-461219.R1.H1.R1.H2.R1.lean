import OMAReductions.R_mo_461219_R1_H1_R1

/-!
# Reduction mo-461219.R1.H1.R1.H2.R1: residue of even n modulo 4

The parent covers even `n ≥ 6` whose prime factors are all small relative
to their cofactors. That family splits into `n ≡ 0 (mod 4)` (H1) and
`n ≡ 2 (mod 4)` (H2).
-/

-- Credit: @josephabickel

open Finset Nat

namespace OMA.R_mo_461219_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 4 = 0 → (∀ p k : ℕ, p.Prime → n = k * p → p < 8 * k + 4) →
    (2 * n * Nat.totient n ∣
      (∑ d ∈ (2 * n - 1).divisors, d) * (∑ d ∈ (2 * n + 1).divisors, d)) →
    (2 * n - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n % 4 = 2 → (∀ p k : ℕ, p.Prime → n = k * p → p < 8 * k + 4) →
    (2 * n * Nat.totient n ∣
      (∑ d ∈ (2 * n - 1).divisors, d) * (∑ d ∈ (2 * n + 1).divisors, d)) →
    (2 * n - 1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R1_H1_R1.H2 := by
  intro h0 h2 n hn heven hsmall hdiv
  have hmod : n % 4 = 0 ∨ n % 4 = 2 := by
    have : n % 2 = 0 := Nat.even_iff.mp heven
    omega
  rcases hmod with h | h
  · exact h0 n hn h hsmall hdiv
  · exact h2 n hn h hsmall hdiv

end OMA.R_mo_461219_R1_H1_R1_H2_R1
