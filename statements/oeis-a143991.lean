import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# OEIS A143991: Numerators of `[x^n] exp(1 - (1 - x)^(1/2))` and `∫ cos(x)/(1+x^2)^n dx`

Source: https://oeis.org/A143991
Conjecture (Stefano Spezia, Mar 12 2025):
  `a(n) = numerator((e / π) * ∫_{-∞}^{∞} cos(x) / (1 + x^2)^n dx)` for `n > 0`,
  where `a(n)` is the numerator of the `n`-th Taylor coefficient of `exp(1 - (1 - x)^(1/2))`.

Formalization notes:
* Offset 0 (`a(n)`: `1, 1, 1, 7, 37, 133, 2431, 27007, 176761, ...`).
* `G x := Real.exp (1 - Real.sqrt (1 - x))` is smooth on `(-1, 1)`; its `n`-th Taylor coefficient
  at `0` is `gCoeff n := iteratedDeriv n G 0 / (n.factorial : ℝ)` (`1, 1/2, 1/4, 7/48, 37/384, ...`).
* `scaledIntegral n := (Real.exp 1 / Real.pi) * ∫ x : ℝ, Real.cos x / (1 + x ^ 2) ^ n`
  (`1, 1, 7/8, 37/48, 133/192, ...`, matching OEIS A381845 denominators `1, 1, 8, 48, 192, ...`).
* Since `((· : ℚ) : ℝ)` is injective, asserting `∃ q₁ q₂ : ℚ, (q₁ : ℝ) = gCoeff n ∧
  (q₂ : ℝ) = scaledIntegral n ∧ q₁.num = q₂.num` asserts both rationality of each quantity and
  equality of their reduced numerators for all `n > 0`.
-/

namespace OMA.S_oeis_a143991

/-- Generating function `G(x) = exp(1 - √(1 - x))` of OEIS A143991. -/
noncomputable def G (x : ℝ) : ℝ :=
  Real.exp (1 - Real.sqrt (1 - x))

/-- The `n`-th Taylor coefficient `[x^n] exp(1 - √(1 - x))` at `0`. -/
noncomputable def gCoeff (n : ℕ) : ℝ :=
  iteratedDeriv n G 0 / (n.factorial : ℝ)

/-- The normalized improper integral `(e / π) * ∫_{-∞}^{∞} cos(x) / (1 + x^2)^n dx`. -/
noncomputable def scaledIntegral (n : ℕ) : ℝ :=
  (Real.exp 1 / Real.pi) * ∫ x : ℝ, Real.cos x / (1 + x ^ 2) ^ n

/-- Conjecture (OEIS A143991, Stefano Spezia): for every `n > 0`, `[x^n] exp(1 - √(1 - x))` and
`(e / π) * ∫_{-∞}^{∞} cos(x) / (1 + x^2)^n dx` are rationals with the same reduced numerator. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ q₁ q₂ : ℚ, (q₁ : ℝ) = gCoeff n ∧ (q₂ : ℝ) = scaledIntegral n ∧ q₁.num = q₂.num := by
  sorry

end OMA.S_oeis_a143991
