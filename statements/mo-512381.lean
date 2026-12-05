import Mathlib

/-!
# An inequality for the beta function

Source: https://mathoverflow.net/questions/512381
Credit: @JeremyDevs

Question (MathOverflow 512381, 2026). Let `x ∈ [0,1]` and let `n` be an integer larger than 1.
The asker believes that
`(n+1) B(1 + n x, 1 + n(1-x)) ≤ (1-x)^n (π x / sin(π x))^n`,
where `B` is the classical Beta function (the answer at the source gives a proof).

`main` states the inequality.

Conventions:
* `B(a,b) = Γ(a) Γ(b) / Γ(a+b)` with `Real.Gamma`; here `a + b = 2 + n`.
* The statement is for `0 < x < 1`: at the endpoints the right-hand side is a `0/0` or `0 · ∞`
  expression in the source (to be read as a limit), which Lean would evaluate differently.
-/

namespace OMA.S_mo_512381

/-- For `n > 1` and `0 < x < 1`,
`(n+1) B(1 + n x, 1 + n (1-x)) ≤ (1-x)^n (π x / sin(π x))^n`. -/
theorem main : ∀ (n : ℕ) (x : ℝ), 1 < n → 0 < x → x < 1 →
    ((n : ℝ) + 1) * (Real.Gamma (1 + n * x) * Real.Gamma (1 + n * (1 - x)) / Real.Gamma (2 + n))
      ≤ (1 - x) ^ n * (Real.pi * x / Real.sin (Real.pi * x)) ^ n := by
  sorry

end OMA.S_mo_512381
