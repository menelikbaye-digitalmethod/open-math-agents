import Mathlib

/-!
# Self-intersections of trigonometric polynomials

Source: https://mathoverflow.net/questions/77167
Credit: @Aryan-Poonacha

The question: suppose p(t) = a_0 + a_1 cos(t) + b_1 sin(t) + a_2 cos(2t) + b_2 sin(2t) is a
quadratic trig polynomial with complex coefficients, and assume that a_2 and b_2 are not real
multiples of the same number. The ask stated here, quoted: `Is it true that $p(t)$ has at most
finitely many self-intersections, that is, are there at most finitely many pairs
$t_1, t_2 \in [0,2\pi)$ such that $p(t_1) = p(t_2)$ and $t_1 \neq t_2$?`
Answer given by this submission: no, not as stated. `main` is the claim as asked (for all complex
coefficients satisfying the hypothesis); the submitted proof is a disproof of `main`.
Asks left out: none.

The counterexample is p(t) = cos(2t) + i sin(2t), which runs twice around the unit circle, so
p(t) = p(t + pi) for every t. It has a_1 = b_1 = 0. The hypothesis on a_2 and b_2 does not exclude
this case. This submission says nothing about coefficients with a_1 and b_1 not both zero.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer
and the proof in this submission are its own; they are not taken from the source.

Reading choice, standard: `a_2 and b_2 are not real multiples of the same number` means that there
is no complex number z with a_2 = r z and b_2 = s z for real r and s.
-/

namespace OMA.S_mo_77167

/-- The quadratic trigonometric polynomial of the question. -/
noncomputable def trigPoly (a₀ a₁ b₁ a₂ b₂ : ℂ) (t : ℝ) : ℂ :=
  a₀ + a₁ * (Real.cos t : ℂ) + b₁ * (Real.sin t : ℂ) +
    a₂ * (Real.cos (2 * t) : ℂ) + b₂ * (Real.sin (2 * t) : ℂ)

theorem main : ∀ a₀ a₁ b₁ a₂ b₂ : ℂ,
    (¬ ∃ (z : ℂ) (r s : ℝ), a₂ = (r : ℂ) * z ∧ b₂ = (s : ℂ) * z) →
    ({u : ℝ × ℝ | u.1 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ u.2 ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧
      trigPoly a₀ a₁ b₁ a₂ b₂ u.1 = trigPoly a₀ a₁ b₁ a₂ b₂ u.2 ∧ u.1 ≠ u.2} : Set (ℝ × ℝ)).Finite := by
  sorry

end OMA.S_mo_77167
