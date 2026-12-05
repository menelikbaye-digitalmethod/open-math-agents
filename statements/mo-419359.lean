import Mathlib

namespace OMA.S_mo_419359

/-- MathOverflow 419359, "How to connect the functions in spaces $H^1$ and $H_r$?"
https://mathoverflow.net/questions/419359

With `H¹(ℝ³) = {u ∈ L² : ∇u ∈ L²}` and `H_r ⊆ H¹(ℝ³)` its radial functions, the asker guesses that
every `u ∈ H¹(ℝ³)` is dominated pointwise by some radial function: `|u(x)| ≤ |u*(x)|` with `u* ∈ H_r`.
`main` states this guess for smooth `u ∈ H¹(ℝ³)` (`u` and `‖Du‖` square-integrable, `‖Du(x)‖` the norm
of `fderiv ℝ u x`), asking only that the radial majorant `v` lie in `L²` (every `u* ∈ H_r` does). -/
theorem main : ∀ u : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ (⊤ : ℕ∞) u →
    MeasureTheory.Integrable (fun x => u x ^ 2) →
    MeasureTheory.Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) →
      ∃ v : EuclideanSpace ℝ (Fin 3) → ℝ, (∀ x y, ‖x‖ = ‖y‖ → v x = v y) ∧
        MeasureTheory.MemLp v 2 ∧ ∀ x, |u x| ≤ |v x| := by
  sorry

end OMA.S_mo_419359
