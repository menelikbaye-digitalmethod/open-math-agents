import Mathlib

/-!
# A bounded even entire-series example
The question asks for conditions under which an alternating even power
series is bounded on the real axis. Taking c₂ₙ = 1/(2n)! gives the cosine
series, which converges to a function of absolute value at most one.

Source: https://mathoverflow.net/questions/257647
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_257647

theorem main : ∀ x : ℝ,
    HasSum (fun n : ℕ => (-1)^n * x^(2*n) / ((2*n).factorial : ℝ)) (Real.cos x) ∧
    |Real.cos x| ≤ 1 := by sorry

end OMA.S_mo_257647