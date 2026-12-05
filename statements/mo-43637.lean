import Mathlib

/-!
# The ABC conjecture

Source: https://en.wikipedia.org/wiki/Abc_conjecture · proposed by J. Oesterlé and D. W. Masser
(1985); discussed on MathOverflow (mo-43637).

Conjecture: for every `ε > 0` there is `κ > 0` such that for all coprime positive integers `a, b`
with `a + b = c` one has `c < κ · rad(a·b·c)^(1+ε)`, where `rad` is the product of the distinct
primes dividing its argument.

Credit: @jazspid
-/

open scoped BigOperators

namespace OMA.S_mo_43637

/-- The radical of a natural number: the product of its distinct prime factors. -/
def rad (n : ℕ) : ℕ := n.primeFactors.prod id

/-- The ABC conjecture. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∀ a b c : ℕ,
      0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < κ * (rad (a * b * c) : ℝ) ^ (1 + ε) := by
  sorry

end OMA.S_mo_43637
