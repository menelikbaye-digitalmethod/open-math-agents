import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3

/-!
# Reduction OeisA17666.conjecture.R1.H2.R3.H2.R1: residue of the multiperfect index

The parent excludes odd `k`-perfect numbers of even index `k ≥ 4` with at least sixteen
distinct prime factors. Even indices fall into two arithmetically distinct families:
`k ≡ 2 (mod 4)`, for which `sigma(n) = k n` is twice an odd number (so `4` does not divide
`sigma(n)`, the setting of Euler's form), and `k ≡ 0 (mod 4)`, for which `4` divides `sigma(n)`.
-/

-- Credit: @josephabickel

namespace OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1

open ArithmeticFunction

/-- Even index `k ≡ 2 (mod 4)`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 3 ≤ k → Even k → 16 ≤ n.primeFactors.card →
    k % 4 = 2 → sigma 1 n ≠ k * n

/-- Even index `k ≡ 0 (mod 4)`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → Odd n → 3 ≤ k → Even k → 16 ≤ n.primeFactors.card →
    k % 4 = 0 → sigma 1 n ≠ k * n

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R3.H2 := by
  intro h1 h2 n k hn1 hodd hk hke hω
  have hk4 : k % 4 = 0 ∨ k % 4 = 2 := by
    have : k % 2 = 0 := Nat.even_iff.mp hke
    omega
  rcases hk4 with hk0 | hk2
  · exact h2 n k hn1 hodd hk hke hω hk0
  · exact h1 n k hn1 hodd hk hke hω hk2

end OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1
