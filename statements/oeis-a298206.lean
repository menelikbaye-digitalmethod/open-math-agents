import Mathlib

/-!
# Cyclotomic values in A298206

Source: https://oeis.org/A298206

The polynomial is the cyclotomic polynomial of index 18*2^n.
For n > 0 its value is divisible by neither 2 nor 3. At any
prime divisor q the base therefore has exact order 18*2^n
modulo q, giving the stated restriction on prime factors.
-/

namespace OMA.S_oeis_a298206

def value (n b : ℕ) : ℕ :=
  b ^ (6 * 2 ^ n) - b ^ (3 * 2 ^ n) + 1

def IsTerm (n b : ℕ) : Prop :=
  2 ≤ b ∧ (value n b).Prime ∧ ∀ c : ℕ, 2 ≤ c → (value n c).Prime → b ≤ c

theorem main :
    (∀ n : ℕ, Polynomial.cyclotomic (18 * 2 ^ n) ℤ =
      Polynomial.X ^ (6 * 2 ^ n) - Polynomial.X ^ (3 * 2 ^ n) + 1) ∧
    (∀ n b q : ℕ, 0 < n → 2 ≤ b → q.Prime → q ∣ value n b →
      orderOf (b : ZMod q) = 18 * 2 ^ n ∧ 18 * 2 ^ n ∣ q - 1) ∧
    IsTerm 1 3 := by
  sorry

end OMA.S_oeis_a298206
