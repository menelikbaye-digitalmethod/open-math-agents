import Mathlib

/-! # Comparing diffusion processes in different metrics
Source: https://mathoverflow.net/questions/434817

Generator obstruction, on the same real line with constant Riemannian metrics
`a dx²` and `c dx²`: the Brownian backward generator for `a dx²` is
`f''/(2*a)`. A change of drift adds `b(x) f'(x)` to the generator.
Already within this family no two different metrics permit the proposed representation.
-/
namespace OMA.S_mo_434817

open scoped ContDiff

theorem main : ∀ a c : ℝ, 0 < a → 0 < c → a ≠ c →
    ¬ ∃ b : ℝ → ℝ, ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → ∀ x : ℝ,
      deriv (deriv f) x / (2*c) = deriv (deriv f) x / (2*a) + b x * deriv f x := by sorry

end OMA.S_mo_434817
