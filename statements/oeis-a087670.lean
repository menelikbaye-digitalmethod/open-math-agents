import Mathlib

/-!
# OEIS A087670: first integer in the sequence b(0) = (2n+1)/n, b(k+1) = b(k) floor(b(k))

Source: https://oeis.org/A087670
Credit: Sudharsan Rajendiran

A087670(n) (offset 1) is the first integer in the sequence defined by `b(0) = (2n+1)/n` and
`b(k+1) = b(k) * floor(b(k))` for `k ≥ 0`. The entry states the conjecture that an integer is
always reached if the initial value is at least `2`. We state it for the initial values of this
sequence, i.e. that `a(n)` is defined for every `n ≥ 1`: for every `n ≥ 1` some `b(k)` is an
integer.

Conventions: the iteration is carried out in `ℚ`, with `⌊·⌋` the integer floor; `b(k)` is an
integer when it equals the cast of some `m : ℤ`.
-/

namespace OMA.S_oeis_a087670

/-- The map `x ↦ x * floor(x)`. -/
def step (x : ℚ) : ℚ := x * ⌊x⌋

/-- `b n k`: the `k`-th term of the sequence started at `(2n+1)/n`. -/
def b (n k : ℕ) : ℚ := step^[k] ((2 * n + 1 : ℚ) / n)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, ∃ m : ℤ, b n k = m := by
  sorry

end OMA.S_oeis_a087670
