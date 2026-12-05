import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# An Optimization Problem for Exponential Polynomials

Source: https://mathoverflow.net/questions/277864 (asked in August 2017).
Credit: @yhay81

Let `ω` be a primitive complex `n`-th root of unity. The question studies
`max_{f(n) ≤ ℓ ≤ g(n)} min_{0 < k ≤ n-1} |1 + ω^k + ω^{2k} + ⋯ + ω^{(ℓ-1)k}|²` and says:
"Note that the optimization simplifies to"
`max_{f(n) ≤ ℓ ≤ g(n)} min_{0 < k ≤ n-1} |sin(π ℓ k / n) / sin(π k / n)|²`.

Stated here: the identity behind that simplification, for the primitive root
`ω = exp(2π i / n)`: for `0 < k < n` and every length `ℓ`,
`|1 + ω^k + ⋯ + ω^{(ℓ-1)k}|² = (sin(π ℓ k / n) / sin(π k / n))²`. It gives the simplified form
term by term, hence for any choice of `f` and `g`. (For another primitive root
`exp(2π i m / n)` the values of `k` are permuted by `k ↦ m k mod n`; that variant is not
stated here.)

Not stated here: the asymptotic behaviour of the max-min quantity for `f(n) = log² n`,
`g(n) = √n`, and the related min-max quantity.
-/

namespace OMA.S_mo_277864

/-- `|∑_{j<ℓ} ω^{jk}|² = (sin(πℓk/n) / sin(πk/n))²` for `ω = exp(2πi/n)` and `0 < k < n`. -/
theorem main :
    ∀ n k ℓ : ℕ, 0 < k → k < n →
      ‖∑ j ∈ Finset.range ℓ, Complex.exp (2 * Real.pi * Complex.I / n) ^ (j * k)‖ ^ 2 =
        (Real.sin (Real.pi * ℓ * k / n) / Real.sin (Real.pi * k / n)) ^ 2 := by
  sorry

end OMA.S_mo_277864
