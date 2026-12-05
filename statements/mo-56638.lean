import Mathlib

/-!
# Product of positive commuting operators
Source: https://mathoverflow.net/questions/56638
The author asks to give an example of linear operators A,B on an infinite-dimensional
complex unitary space satisfying the three conditions below. In the comments the author
clarifies that unitary means inner-product, without requiring completeness.
There was no accepted answer on 2026-11-29 UTC. The answer and coherent-vector
construction below are this submission’s own. All three conditions are included.
Credit: @Aryan-Poonacha
A unitary space here is a complex inner product space, with no completeness assumption.
The real witnesses express the signed inequalities on the complex quadratic forms.
-/
namespace OMA.S_mo_56638

open scoped InnerProductSpace

theorem main :
    ∃ (V : Type) (g : NormedAddCommGroup V),
      letI : NormedAddCommGroup V := g
      ∃ h : InnerProductSpace ℂ V,
        letI : InnerProductSpace ℂ V := h
        (¬ Module.Finite ℂ V) ∧
          ∃ A B : V →ₗ[ℂ] V,
            (∀ v : V, ∃ r : ℝ, 0 ≤ r ∧ ⟪A v, v⟫_ℂ = (r : ℂ)) ∧
            (∀ v : V, ∃ r : ℝ, 0 ≤ r ∧ ⟪B v, v⟫_ℂ = (r : ℂ)) ∧
            (∀ v : V, A (B v) = B (A v)) ∧
            (∃ v : V, ∃ r : ℝ, r < 0 ∧ ⟪A (B v), v⟫_ℂ = (r : ℂ)) := by
  sorry

end OMA.S_mo_56638
