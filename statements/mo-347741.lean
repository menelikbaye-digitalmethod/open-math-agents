import Mathlib

/-!
# MathOverflow 347741: oscillation of the exponentially smoothed Möbius sum

Source: https://mathoverflow.net/questions/347741
Credit: Sudharsan Rajendiran

Let `μ` be the Möbius function and, for real `x > 0`, let
`F(x) = ∑_{n ≥ 1} μ(n) e^{-n/x}` (absolutely convergent). The question asks for a proof (or a
reference) of the claim `F(x) = Ω_±(x^{1/2})` as `x → ∞`. We state this claim.

Conventions: `Ω_±` is taken in the Hardy–Littlewood sense: `limsup F(x)/√x > 0` and
`liminf F(x)/√x < 0`, i.e. there are constants `c, c' > 0` with `F(x) > c √x` for arbitrarily
large `x` and `F(x) < -c' √x` for arbitrarily large `x`. The sum is written as a `tsum` over
`n : ℕ` with `n + 1` in place of `n`.
-/

namespace OMA.S_mo_347741

/-- The smoothed Möbius sum `F(x) = ∑_{n ≥ 1} μ(n) e^{-n/x}`. -/
noncomputable def F (x : ℝ) : ℝ :=
  ∑' n : ℕ, (ArithmeticFunction.moebius (n + 1) : ℝ) * Real.exp (-((n : ℝ) + 1) / x)

theorem main :
    (∃ c : ℝ, 0 < c ∧ ∃ᶠ x in Filter.atTop, c * Real.sqrt x < F x) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ᶠ x in Filter.atTop, F x < -(c * Real.sqrt x)) := by
  sorry

end OMA.S_mo_347741
