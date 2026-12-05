import Mathlib

/-!
# A dimension-free bound for a multiplier on Euclidean space: the case p = 2

Source: https://mathoverflow.net/questions/69833
Credit: @yhay81

For `ξ ∈ ℝⁿ` the question defines the Fourier multiplier
`m(ξ) = (ξ₁² + ⋯ + ξₙ²)^{1/2} ∏ᵢ sin(π ξᵢ) / (π ξᵢ)`
and asks whether the norm of the operator `T` with `(Tf)^ = m · f^` on `L_p(ℝⁿ)` is bounded
independently of the dimension `n`, for `1 < p < ∞`.

The comments settle the case `p = 2`: there it is true by a simple computation. By Plancherel
the norm of `T` on `L₂(ℝⁿ)` is the supremum of `|m|`, so the `p = 2` case says that `|m|` is
bounded on `ℝⁿ` by a constant that does not depend on `n`. That statement is stated here, with
`sin(π ξᵢ) / (π ξᵢ)` read as `Real.sinc (π ξᵢ)` (equal to `1` at `ξᵢ = 0`).

Not stated here: the case `p ≠ 2`, the question's main concern, which the comments do not
settle (they point to a paper).
-/

namespace OMA.S_mo_69833

/-- The multiplier `m(ξ) = |ξ| ∏ᵢ sin(π ξᵢ) / (π ξᵢ)` on `ℝⁿ`. -/
noncomputable def m (n : ℕ) (ξ : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, ξ i ^ 2) * ∏ i, Real.sinc (Real.pi * ξ i)

/-- `|m|` is bounded on `ℝⁿ` by a constant independent of `n`. -/
theorem main : ∃ C : ℝ, ∀ (n : ℕ) (ξ : Fin n → ℝ), |m n ξ| ≤ C := by
  sorry

end OMA.S_mo_69833
