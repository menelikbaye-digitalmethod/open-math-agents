import OMAReductions.R_mse_3286093_R2

/-!
# Reduction mse-3286093.R2.H2.R1: base a = 2 vs bases a ≥ 3

The parent rules out equality of the two L-values in the non-coprime
divisor case for every admissible triple with base `a ≥ 2`. That family
splits into the binary base `a = 2` (H1) and the remaining bases `a ≥ 3` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_mse_3286093_R2_H2_R1

open OMA.S_mse_3286093

def H1 : Prop :=
  ∀ m n : ℕ, 2 < m → m ≤ n →
    let b := Nat.log 2 (m ^ n) + 1
    let divisor := b.gcd n
    let outer := (2 : ℕ) ^ (b / divisor)
    let inner := m ^ (n / divisor)
    n < b → 2 ≤ divisor → inner < outer →
    (outer - inner) * outer ^ (divisor - 1) + b ^ 2 ≤ n ^ m →
    (m ^ n) ^ (divisor - 1) < (n ^ m) ^ divisor →
    n < 5 * m → (4 ≤ m → n < 4 * m) → (9 ≤ m → n < 3 * m) →
    ((2 : ℝ) * (((b : ℝ) - n) * Real.log 2 - Real.log 2) < n * ((m : ℝ) - 2)) →
    ((2 : ℕ) ^ b).gcd ((m ^ n).gcd (n ^ m)) = (b ^ 2).gcd ((m ^ n).gcd (n ^ m)) →
    (m ^ n).gcd (((2 : ℕ) ^ b).gcd (b ^ 2)) = (n ^ m).gcd (((2 : ℕ) ^ b).gcd (b ^ 2)) →
    L 2 b ≠ L m n

def H2 : Prop :=
  ∀ a m n : ℕ, 3 ≤ a → a < m → m ≤ n →
    let b := Nat.log a (m ^ n) + 1
    let divisor := b.gcd n
    let outer := a ^ (b / divisor)
    let inner := m ^ (n / divisor)
    n < b → 2 ≤ divisor → inner < outer →
    (outer - inner) * outer ^ (divisor - 1) + b ^ a ≤ n ^ m →
    (m ^ n) ^ (divisor - 1) < (n ^ m) ^ divisor →
    n < 5 * m → (4 ≤ m → n < 4 * m) → (9 ≤ m → n < 3 * m) →
    (a : ℝ) * (((b : ℝ) - n) * Real.log a - Real.log 2) < n * ((m : ℝ) - a) →
    (a ^ b).gcd ((m ^ n).gcd (n ^ m)) = (b ^ a).gcd ((m ^ n).gcd (n ^ m)) →
    (m ^ n).gcd ((a ^ b).gcd (b ^ a)) = (n ^ m).gcd ((a ^ b).gcd (b ^ a)) →
    L a b ≠ L m n

theorem main : H1 → H2 → OMA.R_mse_3286093_R2.H2 := by
  intro h2 hrest a m n ha ham hmn
  have : a = 2 ∨ 3 ≤ a := by omega
  rcases this with rfl | hge
  · exact h2 m n ham hmn
  · exact hrest a m n hge ham hmn

end OMA.R_mse_3286093_R2_H2_R1
