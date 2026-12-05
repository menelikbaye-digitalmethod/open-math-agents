import Mathlib

/-!
# The parameter `T_q` of the free boundary harmonic annuli (Lemma 5.1)

Source: arXiv:2103.15204, Mikhail Karpukhin and Antoine Métras, "Laplace and Steklov extremal
metrics via n-harmonic maps", Section 5, Lemma 5.1.

This file formalizes a PROVEN result of the paper (Lemma 5.1, proved in the paper), not the
catalogue's open conjecture. The catalogue sentence is: "As an example, we construct a family of
free boundary harmonic annuli in the three-dimensional ball and conjecture that they correspond to
metrics maximizing the first Steklov eigenvalue in their respective conformal classes."

Context (verbatim). "The left hand side is decreasing from +∞ at T = 0 to 0 at T = +∞ while the
right hand side is increasing on R+ . Hence the equation has a unique solution Tq where q = ρ1/ρ2
(the fact that the solution depends only on this ratio can be seen be rewriting
4ρ1ρ2/(ρ1+ρ2)² = 4q/(1+q)²)."
The equation for `Tq`, as rewritten in the proof of the lemma (verbatim, (5.2)):
"Tq = (1 + q)²/(2q) · ( coth(Tq) + ( coth(Tq)² − 4q/(1 + q)² )^{1/2} )".

Lemma 5.1 (verbatim). "Tq is decreasing for q ∈ (0, 1] and increasing for q ∈ [1, +∞), with a
minimum at q = 1. Furthermore, for all q > 0,
(1 + q)²/(2q) < (1 + q)²/(2q) · coth(Tq) < Tq < (1 + q)²/q
and
Tq > q + 1/q."

Translation choices:
* `coth T` is written `Real.cosh T / Real.sinh T`, and `x^{1/2}` is `Real.sqrt x`. For `T > 0`
  and `q > 0` the radicand `coth(T)² − 4q/(1+q)²` is strictly positive (`coth T > 1` and
  `4q/(1+q)² ≤ 1`), so `Real.sqrt` is never applied to a negative number here.
* `Tq` is "the" positive solution of (5.2). The formalization states existence of a positive
  solution for every `q > 0` (first conjunct) and proves every other claim for ALL positive
  solutions of (5.2), which is stronger than for one chosen solution. (Uniqueness, asserted in the
  context paragraph rather than in the lemma, is not needed for this.)
* "decreasing for q ∈ (0, 1]" is strict: `0 < q₁ < q₂ ≤ 1` implies `T_{q₂} < T_{q₁}`;
  "increasing for q ∈ [1, +∞)" is strict: `1 ≤ q₁ < q₂` implies `T_{q₁} < T_{q₂}`. "with a
  minimum at q = 1" follows from these two (take `q₂ = 1`, respectively `q₁ = 1`).
* The four bounds are stated strictly, exactly as in the paper.
-/

namespace OMA.S_arxiv_2103_15204

/-- Lemma 5.1 of arXiv:2103.15204 (with existence of `Tq`). -/
theorem main : (∀ q : ℝ, 0 < q → ∃ T : ℝ, 0 < T ∧
      T = (1 + q)^2 / (2*q) * (Real.cosh T / Real.sinh T +
        √((Real.cosh T / Real.sinh T)^2 - 4*q/(1 + q)^2))) ∧
    (∀ q₁ q₂ T₁ T₂ : ℝ, 0 < q₁ → q₁ < q₂ → 0 < T₁ → 0 < T₂ →
      T₁ = (1 + q₁)^2 / (2*q₁) * (Real.cosh T₁ / Real.sinh T₁ +
        √((Real.cosh T₁ / Real.sinh T₁)^2 - 4*q₁/(1 + q₁)^2)) →
      T₂ = (1 + q₂)^2 / (2*q₂) * (Real.cosh T₂ / Real.sinh T₂ +
        √((Real.cosh T₂ / Real.sinh T₂)^2 - 4*q₂/(1 + q₂)^2)) →
      (q₂ ≤ 1 → T₂ < T₁) ∧ (1 ≤ q₁ → T₁ < T₂)) ∧
    (∀ q T : ℝ, 0 < q → 0 < T →
      T = (1 + q)^2 / (2*q) * (Real.cosh T / Real.sinh T +
        √((Real.cosh T / Real.sinh T)^2 - 4*q/(1 + q)^2)) →
      (1 + q)^2 / (2*q) < (1 + q)^2 / (2*q) * (Real.cosh T / Real.sinh T) ∧
      (1 + q)^2 / (2*q) * (Real.cosh T / Real.sinh T) < T ∧
      T < (1 + q)^2 / q ∧ q + 1/q < T) := by
  sorry

end OMA.S_arxiv_2103_15204
