import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.Basic

/-!
# A connection between basic hypergeometric series and number theory

Source: https://mathoverflow.net/questions/229620.
Credit: @yhay81

The question studies the power series
`f(z) = 1 + ∑_{n ≥ 1} z^n / ((1 - q)(1 - q^2) ⋯ (1 - q^n))`.
Its first claim, made in the question itself, is that for a parameter `q` with `|q| < 1`
the radius of convergence of this series is equal to `1`. That claim is stated here, for
every complex `q` with `‖q‖ < 1` (including `q = 0`). The coefficient of `z^n` is the
inverse of the product `∏_{k=1}^{n} (1 - q^k)`, which is `1` for `n = 0`, and the radius
is the radius of convergence of this scalar power series in Mathlib.

Not stated here: the boundary case `|q| = 1` with `q` not a root of unity, namely the
formula `R(q) = liminf |1 - q^n|^{1/n}`, the claim that `R(q) = 1` for almost every `q` on
the unit circle (for which the question asks a reference), and the question about the
structure of the set of `ω` with `R(e^{2πiω}) < 1`.
-/

namespace OMA.S_mo_229620

/-- For `‖q‖ < 1`, the series `1 + ∑_{n ≥ 1} z^n / ∏_{k=1}^{n} (1 - q^k)` has radius of
convergence `1`. -/
theorem main : ∀ q : ℂ, ‖q‖ < 1 →
    (FormalMultilinearSeries.ofScalars ℂ
      (fun n : ℕ => (∏ k ∈ Finset.Icc 1 n, (1 - q ^ k))⁻¹)).radius = 1 := by
  sorry

end OMA.S_mo_229620
