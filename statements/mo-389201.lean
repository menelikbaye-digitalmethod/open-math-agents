import Mathlib

/-!
# Reversed Bernstein (Bohr-Favard) inequality on the 1-dimensional torus

Source: https://mathoverflow.net/questions/389201

Let `𝕋 = ℝ / ℤ` be the one-dimensional torus, represented by `1`-periodic functions on `ℝ`.
Assume `f` has vanishing Fourier coefficients `f̂(j) = 0` for all `|j| < n` (`n ≥ 1`). The
question asks whether for all `1 ≤ p ≤ ∞` there exists a constant `C > 0` independent of `n`, `p`,
and `f` such that `‖f'‖_p ≥ C * n * ‖f‖_p`.

We state the affirmative answer (the Bohr-Favard inequality) for `1`-periodic `C^1` functions
`f : ℝ → ℂ` using `MeasureTheory.eLpNorm` on `Set.Ioo (0 : ℝ) 1` for all `p : ℝ≥0∞` with `1 ≤ p`
(covering both finite `1 ≤ p < ∞` and `p = ⊤`).
-/

namespace OMA.S_mo_389201

open MeasureTheory
open scoped ENNReal

/-- Reversed Bernstein (Bohr-Favard) inequality on `ℝ / ℤ`: there is a universal constant `C > 0`
such that every `1`-periodic `C^1` function `f : ℝ → ℂ` with `f̂(j) = 0` for `|j| < n` (`n ≥ 1`)
satisfies `C * n * ‖f‖_p ≤ ‖f'‖_p` for all `1 ≤ p ≤ ∞`. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℝ → ℂ),
        Function.Periodic f 1 → ContDiff ℝ 1 f →
        (∀ j : ℤ, j.natAbs < n →
          ∫ x in (0 : ℝ)..1, f x * Complex.exp (-2 * Real.pi * Complex.I * j * x) = 0) →
        ENNReal.ofReal (C * n) * eLpNorm f p (volume.restrict (Set.Ioo 0 1)) ≤
          eLpNorm (deriv f) p (volume.restrict (Set.Ioo 0 1)) := by
  sorry

end OMA.S_mo_389201
