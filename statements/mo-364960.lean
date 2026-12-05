import Mathlib

/-!
# Independent inner functions on the unit disk

Source: https://mathoverflow.net/questions/364960

Question: let `𝔻` be the open unit disk and let `φ : 𝔻 → 𝔻` be an inner function with `φ(0) = 0`.
Can there be another inner function `ψ : 𝔻 → 𝔻` with `ψ(0) = 0` and `⟨φⁿ, ψᵐ⟩ = 0` for all
`n, m ≥ 1`, where `⟨·, ·⟩` is the inner product of the Hardy space `H²(𝔻)`? For `φ(z) = z` there
is no such `ψ` (the condition would say that no `ψᵐ` has a Taylor coefficient of positive index),
so the question is whether such a pair `φ, ψ` exists at all. `main` states that it does.

Since `φ(0) = ψ(0) = 0`, the condition says exactly that the boundary values of `φ` and `ψ`, as
random variables on the unit circle with normalized arc length, are independent, which explains
the title.

Conventions:
* An inner function is holomorphic on `𝔻`, maps `𝔻` into `𝔻`, and has radial limits of modulus `1`
  at almost every point `e^{iθ}` of the unit circle (radial limits of bounded holomorphic functions
  exist almost everywhere by Fatou's theorem).
* The inner product of `f, g ∈ H²(𝔻)` is
  `⟨f, g⟩ = lim_{r → 1⁻} (2π)⁻¹ ∫₀^{2π} f(re^{iθ}) conj(g(re^{iθ})) dθ`; the limit exists for
  bounded holomorphic `f` and `g`, such as `φⁿ` and `ψᵐ`. The question writes a supremum over `r`,
  which agrees with this limit when `f = g` (the integral is then nondecreasing in `r`). The factor
  `(2π)⁻¹` does not affect vanishing and is dropped.
* `ℕ` in the question means the positive integers, since `⟨φ⁰, ψ⁰⟩ = ⟨1, 1⟩ = 1`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_364960

open Filter Topology

/-- `φ` is an inner function on the unit disk: holomorphic on `𝔻`, mapping `𝔻` into `𝔻`, with
radial limits of modulus `1` at almost every point `e^{iθ}` of the unit circle. -/
def IsInner (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball 0 1) ∧ Set.MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) ∧
    ∀ᵐ θ : ℝ, ∃ w : ℂ, ‖w‖ = 1 ∧
      Tendsto (fun r : ℝ => φ ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (𝓝[<] 1) (𝓝 w)

/-- `f` and `g` are orthogonal in `H²(𝔻)`: `∫₀^{2π} f(re^{iθ}) conj(g(re^{iθ})) dθ → 0` as
`r → 1⁻`. -/
def HardyOrthogonal (f g : ℂ → ℂ) : Prop :=
  Tendsto (fun r : ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        starRingEnd ℂ (g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) (𝓝[<] 1) (𝓝 0)

theorem main :
    ∃ φ ψ : ℂ → ℂ, IsInner φ ∧ IsInner ψ ∧ φ 0 = 0 ∧ ψ 0 = 0 ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → HardyOrthogonal (fun z => φ z ^ n) (fun z => ψ z ^ m) := by
  sorry

end OMA.S_mo_364960
