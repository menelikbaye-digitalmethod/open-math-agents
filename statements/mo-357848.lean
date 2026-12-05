import Mathlib

/-!
# Representations `p = a x³ + b y³` and `3`-ranks of `y² = x³ + 9p²`

Source: https://mathoverflow.net/questions/357848
Credit: @petepp2

Let `p ≡ 2 (mod 3)` be prime and `E_p : y² = x³ + 9p²`. Assuming a weak form of BSD (parity), the
following are equivalent: the `3`-descent image has `27` elements; `rank E_p = 2`;
`p = x³ + 6y³`; `p = 2x³ + 3y³`; `p = 4x³ + 12y³`; `p = 9x³ + 18y³` (always with `x, y ∈ ℚ`).
The question asks whether the equivalence of the four representations can be proved without
assuming BSD.

We state the unconditional equivalence of the four representations.
-/

namespace OMA.S_mo_357848

/-- `p` is represented as `a x³ + b y³` with rational `x, y`. -/
def Rep (a b : ℚ) (p : ℕ) : Prop := ∃ x y : ℚ, (p : ℚ) = a * x ^ 3 + b * y ^ 3

/-- MathOverflow 357848: for primes `p ≡ 2 (mod 3)` the representations
`p = x³ + 6y³`, `p = 2x³ + 3y³`, `p = 4x³ + 12y³`, `p = 9x³ + 18y³` over `ℚ` are equivalent. -/
theorem main : ∀ p : ℕ, p.Prime → p % 3 = 2 →
    (Rep 1 6 p ↔ Rep 2 3 p) ∧ (Rep 1 6 p ↔ Rep 4 12 p) ∧ (Rep 1 6 p ↔ Rep 9 18 p) := by
  sorry

end OMA.S_mo_357848
