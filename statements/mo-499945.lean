import Mathlib

/-!
# Linear independence of compositions with a generic polynomial

Source: https://mathoverflow.net/questions/499945
Credit: @petepp2

For all `k, d ≥ 1`, are there `r ≥ 1` and a nonempty Zariski-open set `U ⊆ ℝ^{r+1}` such that the
following holds? For every polynomial `σ ∈ ℝ[t]` of degree `r` with coefficient vector in `U`, and
all pairwise distinct non-constant `p₁, …, p_k ∈ ℝ[x₁, …, x_d]`, the compositions
`σ(p₁), …, σ(p_k)` are linearly independent over `ℝ`.

A nonempty Zariski-open set contains the non-vanishing locus of a nonzero polynomial, which is how we
encode `U`. We state the positive answer.
-/

namespace OMA.S_mo_499945

open Polynomial in
/-- MathOverflow 499945: compositions with a generic polynomial of suitable degree are linearly
independent. -/
theorem main : ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ p : Fin k → MvPolynomial (Fin d) ℝ, Function.Injective p → (∀ i, (p i).totalDegree ≠ 0) →
        LinearIndependent ℝ fun i => aeval (p i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ)) := by
  sorry

end OMA.S_mo_499945
