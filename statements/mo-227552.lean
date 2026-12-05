import Mathlib

/-!
# Confusion regarding Riesz Function Definition

Source: https://mathoverflow.net/questions/227552
Credit: @pankajarm

What is stated: Query 1 of the question asks whether the variable x of the Riesz function
Riesz(x) = - sum_{k >= 1} (-x)^k / ((k-1)! zeta(2k)) is restricted to positive real numbers or
may be complex. `main` records the answer: the defining series converges for every complex x
(first conjunct), and the resulting function `Riesz` on the complex numbers is differentiable
everywhere, i.e. it is an entire function as the quoted definition says (second conjunct). So
the domain of x is all complex numbers.
Reading choices: the sum over k >= 1 is reindexed by k = j + 1 with j a natural number, so the
general term is (-x)^(j+1) / (j! zeta(2(j+1))) and no truncated subtraction occurs; zeta is
Mathlib's `riemannZeta` evaluated at the natural number 2(j+1) cast to the complex numbers; the
infinite sum is `tsum`, and convergence is `Summable` (unconditional, which over the complex
numbers is the same as absolute convergence).
Asks left out: Query 2 (whether the Riemann hypothesis is equivalent to the bound
Riesz(x) = O(x^e) for every e > 1/4 along real x tending to infinity) is not covered.
How it is settled: proved in the proof file: zeta(2k) >= 1 for k >= 1, so the terms are
dominated by those of an exponential series, locally uniformly in x.
-/

namespace OMA.S_mo_227552

/-- The general term of the Riesz series, with the index shifted by one. -/
noncomputable def term (x : ℂ) (j : ℕ) : ℂ :=
  (-x) ^ (j + 1) / ((j.factorial : ℂ) * riemannZeta ((2 * (j + 1) : ℕ) : ℂ))

/-- The Riesz function, as a function of a complex variable. -/
noncomputable def Riesz (x : ℂ) : ℂ := -∑' j : ℕ, term x j

theorem main : (∀ x : ℂ, Summable (term x)) ∧ Differentiable ℂ Riesz := by sorry

end OMA.S_mo_227552
