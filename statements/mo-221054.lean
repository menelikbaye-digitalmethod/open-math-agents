import Mathlib

/-!
# Small circles around the branch points `±ia` of `log(z² + a²)`

Source: https://mathoverflow.net/questions/221054

Question (MathOverflow 221054, 2015, titled: Can one integrate around a branch-cut?). For `a > 0`
take `log(z² + a²)` with branch cuts running from `ia` up and from `-ia` down the imaginary axis,
and integrate `z tanh(π z) log(z² + a²) dz` over small circles `z = ±ia + ε e^{iφ}` around the two
branch points without crossing the cuts. The asker first wonders whether the integral around one
branch point tends to `0` as `ε → 0`, and then, as a fallback ('or at least'), whether, by a
symmetry or parity argument, the sum of the integrals around the two branch points `±ia`, both
traversed clockwise, tends to `0`:

`lim_{ε→0} [ (∫_{φ₁=π/2}^{-π} + ∫_{φ₁=π}^{π/2}) F(z₁) dz₁ + (∫_{φ₂=π}^{-π/2} + ∫_{φ₂=-π/2}^{-π}) F(z₂) dz₂ ] = 0`,

with `F(z) = z tanh(π z) log(z² + a²)`, `z₁ = ia + ε e^{iφ₁}`, `z₂ = -ia + ε e^{iφ₂}`.
`main` is exactly this second claim, for every `a > 0`.

Conventions and reading choices.
* `log` is the principal branch `Complex.log`. Then `z ↦ log (z² + a²)` is cut exactly where
  `z² + a² ∈ (-∞, 0]`, i.e. along `{iy : |y| ≥ a}`: the two rays from `±ia` away from the origin,
  as in the question. `tanh` is `Complex.tanh`; it has poles at `i(k + 1/2)`, `k ∈ ℤ`.
* `arcIntegral f c ε φ₀ φ₁` is `∫_{φ=φ₀}^{φ=φ₁} f(z) dz` with `z = c + ε e^{iφ}` and
  `dz = i ε e^{iφ} dφ`, written as a Lean interval integral in `φ`. Orientation is that of the
  limits, so `φ₀ > φ₁` is a clockwise arc. The six limits of the question are copied verbatim.
* `main` is stated for every real `a > 0` (no extra hypothesis), and `ε → 0` is the limit from
  the right, `ε > 0` being the radius. The branch points `±ia` are the centers of the circles
  `z₁`, `z₂`.
* Lean integrals of non-integrable functions are `0`. This only concerns the exceptional radii
  `ε = |a - (k + 1/2)|`, for which the circle runs through a pole of `tanh`; for all small
  `ε > 0` the integrands are bounded and measurable, so nothing is lost in the limit `ε → 0⁺`.
* For `a ∈ {1/2, 3/2, …}` the pole of `tanh` sits at the branch point, and then the integral
  around a single branch point does not tend to `0` (it diverges like `2a log ε`). The first
  claim of the question (one circle only) is therefore false for these `a` (for all other `a > 0`
  the integrand is `O(|log ε|)` on a circle of length `2π ε`, so that integral does tend to `0`),
  and it is not what `main` asserts. The claim of `main`, for the sum around both branch points,
  is unaffected and is stated for all `a > 0`.
* The text of the question available to us is cut off in the middle of the second displayed
  formula, after its last integral. The right-hand side `0` is taken from the prose, which asks for
  the sum of the two circle integrals to be zero.
-/

namespace OMA.S_mo_221054

open Filter Topology

/-- The integrand `F(z) = z · tanh(π z) · log(z² + a²)` of the question, with the principal
branch `Complex.log` (cut along `{iy : |y| ≥ a}`). -/
noncomputable def integrand (a : ℝ) (z : ℂ) : ℂ :=
  z * Complex.tanh (Real.pi * z) * Complex.log (z ^ 2 + (a : ℂ) ^ 2)

/-- `arcIntegral f c ε φ₀ φ₁` is `∫_{φ=φ₀}^{φ=φ₁} f(z) dz` along the circle `z = c + ε e^{iφ}`,
where `dz = i ε e^{iφ} dφ`. -/
noncomputable def arcIntegral (f : ℂ → ℂ) (c : ℂ) (ε φ₀ φ₁ : ℝ) : ℂ :=
  ∫ φ in φ₀..φ₁,
    f (c + ε * Complex.exp (φ * Complex.I)) * (ε * Complex.exp (φ * Complex.I) * Complex.I)

/-- For every `a > 0`, the sum of the four arc integrals of `z tanh(π z) log(z² + a²)` around the
branch points `ia` (arcs `π/2 → -π` and `π → π/2`) and `-ia` (arcs `π → -π/2` and `-π/2 → -π`)
tends to `0` as `ε → 0⁺`. -/
theorem main : ∀ a : ℝ, 0 < a →
    Tendsto
      (fun ε : ℝ =>
        (arcIntegral (integrand a) (a * Complex.I) ε (Real.pi / 2) (-Real.pi)
          + arcIntegral (integrand a) (a * Complex.I) ε Real.pi (Real.pi / 2))
        + (arcIntegral (integrand a) (-(a * Complex.I)) ε Real.pi (-(Real.pi / 2))
          + arcIntegral (integrand a) (-(a * Complex.I)) ε (-(Real.pi / 2)) (-Real.pi)))
      (𝓝[>] 0) (𝓝 0) := by
  sorry

end OMA.S_mo_221054
