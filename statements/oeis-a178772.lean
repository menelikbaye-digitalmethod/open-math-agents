import Mathlib

/-!
# Counting Fibonacci integers: the Luca–Pomerance–Wagner conjecture (A178772)

Source: https://oeis.org/A178772
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

A Fibonacci integer is a positive integer that is a quotient of products of Fibonacci numbers.
With `F(x)` the number of Fibonacci integers `≤ x`, it is known that
`exp(c √log x - (log x)^ε) < F(x) < exp(c √log x + (log x)^(1/6 + ε))` for every `ε > 0`, where
`c = 2 ζ(2) √(ζ(3) / (ζ(6) log φ))` (A275976). Luca, Pomerance and Wagner conjecture that `1/6`
can be replaced by `0`; `main` states the resulting upper bound for large `x`.

Conventions:
* `m` is a Fibonacci integer iff `m · ∏ F(t_i) = ∏ F(s_i)` for finite multisets `s, t` of
  positive indices.
* The bounds are asymptotic ("for all sufficiently large `x`"), as in the source paper.
-/

namespace OMA.S_oeis_a178772

open Filter

/-- Fibonacci integers. -/
def IsFibInt (m : ℕ) : Prop :=
  0 < m ∧ ∃ s t : Multiset ℕ, (∀ i ∈ s, 0 < i) ∧ (∀ i ∈ t, 0 < i) ∧
    m * (t.map Nat.fib).prod = (s.map Nat.fib).prod

/-- `F(x)`, the number of Fibonacci integers up to `x`. -/
noncomputable def countUpTo (x : ℝ) : ℕ := {m : ℕ | (m : ℝ) ≤ x ∧ IsFibInt m}.ncard

/-- The constant `c = 2 ζ(2) √(ζ(3) / (ζ(6) log φ))`. -/
noncomputable def c : ℝ :=
  2 * (riemannZeta 2).re *
    Real.sqrt ((riemannZeta 3).re / ((riemannZeta 6).re * Real.log Real.goldenRatio))

theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop,
      (countUpTo x : ℝ) < Real.exp (c * Real.sqrt (Real.log x) + Real.log x ^ ε) := by
  sorry

end OMA.S_oeis_a178772
