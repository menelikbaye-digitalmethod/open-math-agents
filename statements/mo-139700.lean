import Mathlib

/-!
# Maximum points of a sum of squared cosines on the torus

The question considers `P(θ) = sum_{i<j} (1 + cos(θ_i - θ_j))^2` on the `n`-torus and
states that "one can simply show that the global maximum is `θ = (θ, θ, ..., θ)` for all `θ`";
the open part of the question is about local maxima.

This file formalizes only the stated global-maximum fact, for every `n`: for every constant
point `(c, ..., c)` and every `θ ∈ ℝ^n` we have `P(θ) ≤ P(c, ..., c)`, and equality holds
exactly when all the differences `θ_i - θ_j` lie in `2π ℤ` (that is, exactly when `θ` is
a constant point of the torus `(ℝ/2πℤ)^n`). The sum over `i < j` is the sum over the pairs
of `Fin n × Fin n` with `i < j`.

Source: https://mathoverflow.net/questions/139700
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_139700

/-- `P(θ) = ∑_{i<j} (1 + cos(θ_i - θ_j))^2`. -/
noncomputable def P {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    (1 + Real.cos (θ p.1 - θ p.2)) ^ 2

theorem main : ∀ (n : ℕ) (θ : Fin n → ℝ) (c : ℝ),
    P θ ≤ P (fun _ : Fin n => c) ∧
      (P θ = P (fun _ : Fin n => c) ↔
        ∀ i j : Fin n, ∃ k : ℤ, θ i - θ j = 2 * Real.pi * k) := by sorry

end OMA.S_mo_139700
