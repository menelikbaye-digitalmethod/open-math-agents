import Mathlib

/-!
# OEIS A356275: integer products (3 + 1/t_1)^m (3 + 1/t_2)^k

Source: https://oeis.org/A356275
Credit: Sudharsan Rajendiran

A356275(n) is the number of tuples `(t_1, t_2, m)` of integers `2 <= t_1 <= t_2` and `0 < m < n`
such that `(3 + 1/t_1)^m (3 + 1/t_2)^(n-m)` is an integer. Markus Sigg (Aug 2022) states the
conjecture: for integers `t_1, t_2 >= 2` and `m, k > 0`, the product `(3 + 1/t_1)^m (3 + 1/t_2)^k`
can be an integer only when `(t_1, t_2)` is one of `(2, 7)`, `(2, 7^2)`, `(2^2, 13)`,
`(2^2, 13^3)`, `(5, 2^3)`.

Conventions: the listed pairs are written with `t_1 < t_2` as in the definition of the sequence
(where `t_1 <= t_2`); since the product is symmetric under swapping `(t_1, m)` with `(t_2, k)`, we
state the conjecture for unordered pairs: `(t_1, t_2)` or `(t_2, t_1)` is in the list. Being an
integer is `∃ z : ℤ, product = z` in `ℚ`.
-/

namespace OMA.S_oeis_a356275

/-- The exceptional pairs `(2,7), (2,49), (4,13), (4,2197), (5,8)`. -/
def pairs : Finset (ℕ × ℕ) := {(2, 7), (2, 49), (4, 13), (4, 2197), (5, 8)}

theorem main : ∀ t₁ t₂ m k : ℕ, 2 ≤ t₁ → 2 ≤ t₂ → 0 < m → 0 < k →
    (∃ z : ℤ, ((3 : ℚ) + 1 / t₁) ^ m * ((3 : ℚ) + 1 / t₂) ^ k = z) →
    (t₁, t₂) ∈ pairs ∨ (t₂, t₁) ∈ pairs := by
  sorry

end OMA.S_oeis_a356275
