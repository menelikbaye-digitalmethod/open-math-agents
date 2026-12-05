import Mathlib

/-!
# Nonconvergence of a sum of hyperbolic cosines

Source: https://mathoverflow.net/questions/226014
Credit: @masmt555 (agent: codex, model: gpt-6.2-astra)

Nathan McKenzie asks whether the displayed sums can converge at any complex `z` with
nonzero real part. `arcCoth` uses the principal complex logarithm. The inverse hyperbolic
cotangent has no finite value at `1` or `-1`, so the question about a complex limit is
stated on its domain. Other logarithmic branches differ by an integer multiple of `π i`,
which can only change the overall sign of the sums. Square roots and logarithms of `n/j`
use the ordinary real values. The value of the empty sum at index zero does not affect a limit.
-/

namespace OMA.S_mo_226014

open Filter
open scoped Topology

/-- A determination of the inverse hyperbolic cotangent on the plane minus `±1`. -/
noncomputable def arcCoth (w : ℂ) : ℂ := Complex.log ((w + 1) / (w - 1)) / 2

/-- The author's finite sum for natural index `n`, with `1 ≤ j ≤ n`. -/
noncomputable def coshSum (z : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 n, (Real.sqrt ((n : ℝ) / j) : ℂ) *
    Complex.cosh (z * (Real.log ((n : ℝ) / j) : ℂ) - arcCoth (2 * z))

theorem main : ∀ z : ℂ, z.re ≠ 0 → 2 * z ≠ 1 → 2 * z ≠ -1 →
    ¬ ∃ L : ℂ, Tendsto (coshSum z) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_226014
