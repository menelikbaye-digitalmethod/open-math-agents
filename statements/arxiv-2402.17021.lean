import Mathlib

/-!
# Boundary-rate parametrizations for weakly asymmetric exclusion

Zoe Himwich, *Convergence of the open WASEP stationary measure without
Liggett's condition*, Section 1.2, equivalence of (1.3) and (1.4).
https://arxiv.org/abs/2402.17021

The two roots κ⁺ and κ⁻ encode each pair of open ASEP boundary rates.
The four scaling relations of Assumption 1.1(2) are equivalent to
the four explicit rate formulas, at any 0 < q < 1, including the
weak asymmetry value of q for each positive system size.
-/

namespace OMA.S_arxiv_2402_17021

noncomputable def kappa (sign q x y : ℝ) : ℝ :=
  let s := 1 - q - x + y
  (s + sign * Real.sqrt (s ^ 2 + 4 * x * y)) / (2 * x)

theorem main : ∀ (q u v w r α β γ δ : ℝ),
    0 < q → q < 1 → 0 < u + v → 0 < w → 0 < r →
    0 < α → 0 < β → 0 ≤ γ → 0 ≤ δ →
    ((kappa 1 q β δ = q ^ v ∧ kappa (-1) q β δ = -q ^ w ∧
      kappa 1 q α γ = q ^ u ∧ kappa (-1) q α γ = -q ^ r) ↔
    (α = (1 - q) / ((1 - q ^ r) * (1 + q ^ u)) ∧
      β = (1 - q) / ((1 - q ^ w) * (1 + q ^ v)) ∧
      γ = q ^ (u + r) * (1 - q) / ((1 - q ^ r) * (1 + q ^ u)) ∧
      δ = q ^ (v + w) * (1 - q) / ((1 - q ^ w) * (1 + q ^ v)))) := by
  sorry

end OMA.S_arxiv_2402_17021
