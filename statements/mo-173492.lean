import Mathlib

/-!
# Euler's value of the dilogarithm at 1/2

The question quotes Euler's evaluation `Li_2(1/2) = pi^2/12 - log(2)^2/2` (1768), and then asks
whether `Li_2(-1/2)` can be expressed by elementary functions.

Formalized here: the quoted evaluation of `Li_2(1/2)`, with the dilogarithm given by its power
series `Li_2(x) = sum_{n >= 1} x^n / n^2` (valid for `|x| <= 1`). The quoted hyperfactorial
expression for `Li_2(-1/2)` and the question about elementary closed forms are not formalized.

Source: https://mathoverflow.net/questions/173492
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_173492

/-- The dilogarithm `Li_2(x) = ∑_{n ≥ 1} x^n / n^2`, written with the index shifted by one. -/
noncomputable def Li2 (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2

theorem main : Li2 (1 / 2) = Real.pi ^ 2 / 12 - Real.log 2 ^ 2 / 2 := by sorry

end OMA.S_mo_173492
