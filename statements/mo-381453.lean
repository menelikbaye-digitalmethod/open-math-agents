import Mathlib

/-!
# A Mertens-function sum between `ψ(x)` and `log x!`

Source: https://mathoverflow.net/questions/381453
Credit: @jarrettbranch

Let `M(x) = Σ_{i≤x} μ(i)` be the Mertens function and `ψ(x) = Σ_{i≤x} Λ(i)` the second Chebyshev
function. Based on data for `x ≤ 500000`, the asker conjectures
*`log(x!) > Σ_{i=1}^x M(⌊x/i⌋)^2 > ψ(x)` when `x > 7`*.

Conventions:
* `x` ranges over the integers `> 7`; `μ` is `ArithmeticFunction.moebius` and `Λ` is
  `ArithmeticFunction.vonMangoldt`.
* `main` states both inequalities.
-/

namespace OMA.S_mo_381453

open ArithmeticFunction

/-- The Mertens function. -/
def M (x : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 x, moebius i

/-- The conjecture of mo-381453. -/
theorem main : ∀ x : ℕ, 7 < x →
    (∑ i ∈ Finset.Icc 1 x, vonMangoldt i) < ((∑ i ∈ Finset.Icc 1 x, M (x / i) ^ 2 : ℤ) : ℝ) ∧
    ((∑ i ∈ Finset.Icc 1 x, M (x / i) ^ 2 : ℤ) : ℝ) < Real.log (x.factorial) := by
  sorry

end OMA.S_mo_381453
