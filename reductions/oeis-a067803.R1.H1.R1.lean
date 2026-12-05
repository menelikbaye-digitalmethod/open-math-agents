import OMAReductions.R_oeis_a067803_R1

/-!
# Reduction oeis-a067803.R1.H1.R1: the class `n ≡ 1 (mod 4)` by residue modulo 8

The parent treats odd `n ≡ 1 (mod 4)` satisfying `5n+3 ≤ 2 σ(n)`. That
family splits into `n ≡ 1 (mod 8)` (H1) and `n ≡ 5 (mod 8)` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a067803_R1_H1_R1

open ArithmeticFunction

/-- The case `n ≡ 1 (mod 8)`. -/
def H1 : Prop := ∀ n : ℕ, Odd n → n % 8 = 1 → 5 * n + 3 ≤ 2 * sigma 1 n →
    sigma 1 n ≠ sigma 1 (n + 1) + n

/-- The case `n ≡ 5 (mod 8)`. -/
def H2 : Prop := ∀ n : ℕ, Odd n → n % 8 = 5 → 5 * n + 3 ≤ 2 * sigma 1 n →
    sigma 1 n ≠ sigma 1 (n + 1) + n

theorem main : H1 → H2 → OMA.R_oeis_a067803_R1.H1 := by
  intro h1 h5 n hodd hmod hsigma
  have : n % 2 = 1 := Nat.odd_iff.mp hodd
  have : n % 8 = 1 ∨ n % 8 = 5 := by omega
  rcases this with h | h
  · exact h1 n hodd h hsigma
  · exact h5 n hodd h hsigma

end OMA.R_oeis_a067803_R1_H1_R1
