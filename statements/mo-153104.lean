import Mathlib

/-!
# Proving convergence of certain Mellin transforms

Source: https://mathoverflow.net/questions/153104 (JmsNxn, 29 December 2013).
Credit: @Andyi955

Let `φ : ℂ → ℂ` be holomorphic on the open vertical strip `{s : ℂ | a < s.re ∧ s.re < b}` and
satisfy an exponential growth bound `‖φ s‖ ≤ C * Real.exp (α * |s.im|)` on that strip, where
`α < π / 2` is strictly below the vertical exponential decay rate of `Complex.Gamma`.
For any `c ∈ (a, b)`, consider the inverse Mellin transform
`f(x) = mellinInv c (fun s => Complex.Gamma s * φ s) x`, i.e.,
`(2 * π)⁻¹ • ∫ y : ℝ, (x : ℂ) ^ (-(c + y * I)) * (Complex.Gamma (c + y * I) * φ (c + y * I))`.

The question asks whether the Mellin transform of `f` converges absolutely throughout the strip,
namely `∫ x in Set.Ioi (0 : ℝ), ‖f x‖ * x ^ (σ - 1) < ∞` (formalized as `IntegrableOn` on
`Set.Ioi 0`) for every `σ` with `a < σ < b`.

Conventions and faithful clarifications of minor slips in the source post:
* The source wrote `φ(σ ± i y) ≤ C e^{α |y|}` for a complex holomorphic function `φ`, which is
  formalized as `‖φ s‖ ≤ C * Real.exp (α * |s.im|)`.
* The source wrote `α < π` while explaining that this is chosen because the Gamma function decays
  exponentially along vertical lines; by Stirling's asymptotic, `|Γ(σ + i y)|` decays at rate
  `π / 2` (`exp(-(π / 2) * |y|)`), not `π`, so the corrected threshold `α < π / 2` is used so
  that the inverse Mellin integral defining `f` genuinely converges.
* The open vertical strip `{s : ℂ | a < s.re ∧ s.re < b}` is required to avoid the poles
  `0, -1, -2, ...` of `Complex.Gamma` (`∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b)`, which holds
  in particular whenever `0 ≤ a < b`), since otherwise `Γ(s) φ(s)` can have poles inside the strip
  and even for `φ = 1` (`f(x) = exp(-x)`) the Mellin integral diverges for `σ ≤ 0`.
* `mellinInv` from `Mathlib.Analysis.MellinTransform` parameterizes the vertical contour
  `s = c + i y` (`ds = i dy`), matching `(1 / (2 π i)) ∫_{c - i ∞}^{c + i ∞} Γ(s) φ(s) x^{-s} ds`.
-/

namespace OMA.S_mo_153104

open MeasureTheory Set

/-- The open vertical strip `{s : ℂ | a < s.re ∧ s.re < b}`. -/
def verticalStrip (a b : ℝ) : Set ℂ :=
  {s : ℂ | a < s.re ∧ s.re < b}

/-- For any holomorphic `φ` on a pole-free open vertical strip `(a, b)` satisfying
`‖φ s‖ ≤ C * exp (α * |s.im|)` with `α < π / 2`, the inverse Mellin transform
`f(x) = mellinInv c (fun s => Complex.Gamma s * φ s) x` has an absolutely convergent Mellin
integral `∫₀^∞ ‖f x‖ * x ^ (σ - 1) dx < ∞` for every `σ ∈ (a, b)`. -/
theorem main :
    ∀ (a b α C : ℝ) (φ : ℂ → ℂ),
      a < b →
      (∀ n : ℕ, ¬ (a < -(n : ℝ) ∧ -(n : ℝ) < b)) →
      α < Real.pi / 2 →
      DifferentiableOn ℂ φ (verticalStrip a b) →
      (∀ s ∈ verticalStrip a b, ‖φ s‖ ≤ C * Real.exp (α * |s.im|)) →
      ∀ c : ℝ, a < c → c < b →
      ∀ σ : ℝ, a < σ → σ < b →
        IntegrableOn
          (fun x : ℝ => ‖mellinInv c (fun s => Complex.Gamma s * φ s) x‖ * x ^ (σ - 1))
          (Ioi 0) volume := by
  sorry

end OMA.S_mo_153104
