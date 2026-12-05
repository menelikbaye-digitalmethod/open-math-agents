import Mathlib

/-!
# OEIS A234604: floor of the solutions to c = exp(1 + n/c), using recursion

Source: https://oeis.org/A234604
Credit: Sudharsan Rajendiran

A234604(n) (offset 0) is defined through the recursion `c ↦ exp(1 + n/c)`: for `n ≤ 7` it is the
floor of the solution of `c = exp(1 + n/c)`, and for `n ≥ 8` the recursion oscillates between two
stable values and `a(n)` is the floor of the upper value. Jon E. Schoenfield conjectured
(Jan 11 2014, clarified by Qiyuan Gu, Sep 14 2026) that
`a(n) = floor(e^(-e^(t^2/e^t - t) t^2 + t + 1))` with `t = n/e`, for all `n > 13`.

Conventions: for `n > 13` the two values of the oscillation form a 2-cycle `l < u` of the map
`c ↦ exp(1 + n/c)`, i.e. `exp(1 + n/u) = l` and `exp(1 + n/l) = u`, and `a(n) = ⌊u⌋` (numerically
this 2-cycle is unique for each such `n`). We state: for every `n > 13` and every such 2-cycle
`0 < l < u`, `⌊u⌋` equals the floor of the conjectured expression.
-/

namespace OMA.S_oeis_a234604

/-- `t = n / e`. -/
noncomputable def t (n : ℕ) : ℝ := (n : ℝ) / Real.exp 1

/-- The conjectured value `e^(-e^(t^2/e^t - t) t^2 + t + 1)` with `t = n/e`. -/
noncomputable def F (n : ℕ) : ℝ :=
  Real.exp (-(Real.exp (t n ^ 2 / Real.exp (t n) - t n)) * t n ^ 2 + t n + 1)

theorem main :
    ∀ n : ℕ, 13 < n → ∀ l u : ℝ, 0 < l → l < u →
      Real.exp (1 + n / u) = l → Real.exp (1 + n / l) = u → ⌊u⌋ = ⌊F n⌋ := by
  sorry

end OMA.S_oeis_a234604
