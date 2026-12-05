import Mathlib

/-!
# On the logarithmic derivative of an analytic function

Source: https://mathoverflow.net/questions/360112
Credit: @jaredwilder

The asker: let `f` be analytic in the closed unit disc, `f ≠ 0` on `|z| ≤ 1`, `|f|` attaining its
maximum on the unit circle at `z₀ = e^{iθ₀}`, with `e^{iθ₀} f'(e^{iθ₀}) / f(e^{iθ₀}) ≥ 0` and
`Re (e^{iθ} f'(e^{iθ}) / f(e^{iθ})) ≤ M` for every real `θ` and a fixed `M > 0`.
Asked: does `|f'(e^{iθ})| ≤ M |f(e^{iθ₀})|` follow (for every real `θ`)?

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- Analytic in the closed unit disc: complex differentiable on an open disc of some radius `R > 1`.
- `|f|` attains its maximum on the unit circle at `e^{iθ₀}`: `|f(e^{iθ})| ≤ |f(e^{iθ₀})|` for all real `θ`.
- `e^{iθ₀} f'/f ≥ 0` for a complex number: its imaginary part is `0` and its real part is `≥ 0`.
- `f'` is `deriv f`; `e^{iθ}` is `Complex.exp (θ * I)`, written `E θ`.
- The asked inequality is claimed for every real `θ`, with the same `M` as in the hypothesis.
-/

namespace OMA.S_mo_360112

/-- The point `e^{iθ}` of the unit circle. -/
noncomputable def E (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- The asker's hoped-for inequality `|f'(e^{iθ})| ≤ M |f(e^{iθ₀})|` under the stated conditions. -/
theorem main :
    ∀ (f : ℂ → ℂ) (θ₀ M : ℝ),
      (∃ R : ℝ, 1 < R ∧ DifferentiableOn ℂ f (Metric.ball 0 R)) →
      (∀ z : ℂ, ‖z‖ ≤ 1 → f z ≠ 0) →
      (∀ θ : ℝ, ‖f (E θ)‖ ≤ ‖f (E θ₀)‖) →
      0 < M →
      (E θ₀ * deriv f (E θ₀) / f (E θ₀)).im = 0 →
      0 ≤ (E θ₀ * deriv f (E θ₀) / f (E θ₀)).re →
      (∀ θ : ℝ, (E θ * deriv f (E θ) / f (E θ)).re ≤ M) →
      ∀ θ : ℝ, ‖deriv f (E θ)‖ ≤ M * ‖f (E θ₀)‖ := by
  sorry

end OMA.S_mo_360112
