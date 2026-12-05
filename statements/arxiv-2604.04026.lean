import Mathlib

/-!
# The combined optimality certificate for optimal triangles of `xy` (Theorem 5.13)

Source: arXiv:2604.04026, Robert Burlacu, Lukas Hager and Robert Hildebrand, "Optimal
triangulations for piecewise linear approximations of non-convex variable products",
Theorem 5.13 ("Combined certificate", `thm:combined`, Section 5 "Solving the optimal triangle
problem").

This file formalizes a PROVEN result of the paper (Theorem 5.13, the analytic core of its optimal
triangle theorem), not the catalogue's open question. The catalogue sentence is: "We conjecture
that this optimality extends to all continuous triangulations, not just those based on
parallelograms." That conjecture remains open.

Theorem 5.13 (verbatim). "The gap G := 1024σ²/27 − 4A² satisfies G ≥ 0 on the full feasible set
of (reduced)."

The reduced problem (verbatim, Lemma 5.5(iii)):
  "max_{a_i ∈ [0,√σ], k_i ∈ box (eq:box)} 4A² = (k₁ + k₂ − k₃)² − 4k₁k₂."
The box and its endpoints (verbatim): "P₁₂ := (a₁ + a₂)², P₁₃ := (a₁ + a₃)², Q := (b₂ + b₃)²,
P₂₃ := (a₂ + a₃)², where b_i = √(σ − a_i²)"; "k₁ ∈ [0, P₁₂], k₂ ∈ [0, P₁₃], k₃ ∈ [−Q, P₂₃]."
Here σ = E_max − E_min > 0 is the width of the error interval and a₁, a₂, a₃ are the slack
variables, "the only free deviation variables are a₁, a₂, a₃ ∈ [0, √σ]".

Translation: all variables are real; `G ≥ 0` is stated on the whole feasible set (every
`a_i ∈ [0, √σ]` and every `k` in the box), with `b_i = √(σ − a_i²)` as in the paper.
-/

namespace OMA.S_arxiv_2604_04026

open Real

theorem main : ∀ σ : ℝ, 0 < σ → ∀ a₁ a₂ a₃ k₁ k₂ k₃ : ℝ,
    a₁ ∈ Set.Icc 0 √σ → a₂ ∈ Set.Icc 0 √σ → a₃ ∈ Set.Icc 0 √σ →
    k₁ ∈ Set.Icc 0 ((a₁ + a₂) ^ 2) →
    k₂ ∈ Set.Icc 0 ((a₁ + a₃) ^ 2) →
    k₃ ∈ Set.Icc (-((√(σ - a₂ ^ 2) + √(σ - a₃ ^ 2)) ^ 2)) ((a₂ + a₃) ^ 2) →
    0 ≤ 1024 * σ ^ 2 / 27 - ((k₁ + k₂ - k₃) ^ 2 - 4 * k₁ * k₂) := by
  sorry

end OMA.S_arxiv_2604_04026
