import Mathlib

/-!
Source: https://mathoverflow.net/questions/362083
Formalization: AI-generated with Codex, submitted by @Genbox.

For a pure-birth process observed until time 1, take rates 2 and 1, so
rate₂ = rate₁ exp(-g) with g = log 2. On the no-jump event the probabilities
are exp(-2) and exp(-1). The proposed likelihood factor is exp(1), which
multiplied by the second probability is not the first probability. This
checks the constant-rate no-jump case; it does not formalize path measures.
-/

namespace OMA.S_mo_362083

theorem main :
    Real.exp (-Real.log 2) = (1 : ℝ) / 2 ∧
    Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) = Real.exp 1 ∧
    Real.exp (-1) * Real.exp (-(2 : ℝ) * (Real.exp (-Real.log 2) - 1)) ≠ Real.exp (-2) := by
  sorry

end OMA.S_mo_362083