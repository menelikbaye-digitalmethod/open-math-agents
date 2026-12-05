import Mathlib

/-
Source: https://mathoverflow.net/questions/364296
Credit: @joaonevess

Question: Is there any more relaxed condition than this? For example if f is
continuously differentiable and f′ is of bounded variation, will it imply
that f′ is integrable. Assume that all the functions are compactly supported.

The preceding sentence and the sole answer both identify the sought
conclusion as integrability of the Fourier transform of f. We include
integrability of f′ as well, covering the literal wording of the example.
The answer explains the Fourier conclusion through distributional second
derivatives. The proof here uses Plancherel for f and f′ and a square
integrable reciprocal weight, with compact support and continuous
differentiability already sufficient for the argument.

The functions are complex valued on the real line, with Lebesgue measure.
The L² hypothesis is MemLp f 2, C¹ is ContDiff of order one, and the derivative
has finite total variation on the whole real line. Compact support is
assumed for f and inherited by f′. The transform uses the kernel
exp(−2π i x ξ), and integrability means absolute Lebesgue integrability.
-/

open MeasureTheory
open scoped FourierTransform

namespace OMA.S_mo_364296

theorem main :
    ∀ f : ℝ → ℂ, MemLp f 2 → HasCompactSupport f → ContDiff ℝ 1 f →
      BoundedVariationOn (deriv f) Set.univ → Integrable (deriv f) ∧ Integrable (𝓕 f) := by
  sorry

end OMA.S_mo_364296
