import Mathlib

/-!
# Real-analytic five-parameter family with prescribed zeros, derivatives, and convexity

Source: https://mathoverflow.net/questions/358395

Constructs an explicit five-parameter family of real-analytic functions `f p a₀ a₁ b₀ b₁ : ℝ → ℝ`
parametrized by `p ∈ (0, 1)` and `a₀, a₁, b₀, b₁ > 0` such that:
* `f` vanishes at `0`, `p`, and `1`;
* `f` is convex on `[0, p]` and concave on `[p, 1]`;
* `-f'(0) = a₀`, `-f'(1) = a₁`, `f''(0) = b₀`, and `-f''(1) = b₁`;
* `f` depends continuously on `(p, a₀, a₁, b₀, b₁, x)` on `(0, 1) × (0, ∞)⁴ × ℝ`.
-/

namespace OMA.S_mo_358395

/-- Existence of a five-parameter real-analytic family of functions on `ℝ` vanishing at `0, p, 1`,
convex on `[0, p]` and concave on `[p, 1]`, with independently prescribed positive values of
`-f'(0)`, `-f'(1)`, `f''(0)`, `-f''(1)` and continuous parameter dependence. -/
theorem main :
    ∃ f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ p a₀ a₁ b₀ b₁ : ℝ,
        0 < p → p < 1 → 0 < a₀ → 0 < a₁ → 0 < b₀ → 0 < b₁ →
          AnalyticOnNhd ℝ (f p a₀ a₁ b₀ b₁) Set.univ ∧
          f p a₀ a₁ b₀ b₁ 0 = 0 ∧
          f p a₀ a₁ b₀ b₁ p = 0 ∧
          f p a₀ a₁ b₀ b₁ 1 = 0 ∧
          ConvexOn ℝ (Set.Icc 0 p) (f p a₀ a₁ b₀ b₁) ∧
          ConcaveOn ℝ (Set.Icc p 1) (f p a₀ a₁ b₀ b₁) ∧
          deriv (f p a₀ a₁ b₀ b₁) 0 = -a₀ ∧
          deriv (f p a₀ a₁ b₀ b₁) 1 = -a₁ ∧
          deriv (deriv (f p a₀ a₁ b₀ b₁)) 0 = b₀ ∧
          deriv (deriv (f p a₀ a₁ b₀ b₁)) 1 = -b₁) ∧
      ContinuousOn
        (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
          f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ
          Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  sorry

end OMA.S_mo_358395
