import Mathlib

/-!
Source: https://mathoverflow.net/questions/115751
Credit: @joaonevess

The question asks: I tried to figure out another equal QPP, which adds fewer new
constraints, but nothing came across my mind. Is there another way?

Rudi's answer gives the quadratic objective ∑ᵢ uᵢ² with the sole new family
√aᵢ Fᵢ(x) ≤ uᵢ, one scalar linear inequality per term instead of the two
families in the question. Here QPP means quadratic programming problem.
The variables x are real vectors with d coordinates, A has m rows, and
A x ≤ b is componentwise. The index i runs from 0 through n. The coefficients
aᵢ are strictly positive and F is a real linear map. The size comparison in
the question motivates reducing the constraint count and needs no numerical
threshold. Equality of the problems is expressed by equality of their feasible
objective sublevels after projecting away u, for every x and real bound z.
This also covers infeasible problems and preserves the objective at each feasible x.
-/

namespace OMA.S_mo_115751

open BigOperators

theorem main : ∀ (n d m : ℕ) (a : Fin (n + 1) → ℝ), (∀ i, 0 < a i) →
    ∀ (F : (Fin d → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))
      (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (x : Fin d → ℝ) (z : ℝ),
      ((∀ j, (A.mulVec x) j ≤ b j) ∧ ∑ i, a i * (max (F x i) 0) ^ 2 ≤ z) ↔
        ∃ u : Fin (n + 1) → ℝ, (∀ j, (A.mulVec x) j ≤ b j) ∧
          (∀ i, Real.sqrt (a i) * F x i ≤ u i) ∧ ∑ i, (u i) ^ 2 ≤ z := by
  sorry

end OMA.S_mo_115751
