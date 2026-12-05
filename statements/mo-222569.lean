import Mathlib

/-!
# Basis functions for approximation of a convex function on the unit simplex

Source: https://mathoverflow.net/questions/222569
Credit: @harryxo

The question asks for basis functions on the unit simplex whose finite linear
combinations approximate every bounded convex function there in supremum norm.

`main` asserts that such a family exists in every dimension. A disproof would
show that in some dimension every fixed sequence fails for a bounded convex
function.

Formalization notes:
* `stdSimplex ℝ (Fin (D + 1))` is the simplex with the source's (D+1)
  nonnegative coordinates summing to one.
* The target function is represented on the ambient space, with boundedness
  and `ConvexOn` required only on the simplex. Every real function on the
  simplex has such an ambient extension.
* The family is fixed before choosing the target function. The source imposes
  no continuity condition on the approximating functions. The uniform error
  condition expresses convergence of the best errors for the successive
  finite linear spans, whether or not a minimizer is chosen.
-/

namespace OMA.S_mo_222569

theorem main : ∀ D : ℕ,
    ∃ g : ℕ → stdSimplex ℝ (Fin (D + 1)) → ℝ,
      ∀ f : (Fin (D + 1) → ℝ) → ℝ,
        ConvexOn ℝ (stdSimplex ℝ (Fin (D + 1))) f →
        (∃ M : ℝ, ∀ x ∈ stdSimplex ℝ (Fin (D + 1)), |f x| ≤ M) →
        ∀ ε : ℝ, 0 < ε →
          ∃ N : ℕ, ∀ n ≥ N, ∃ a : ℕ → ℝ,
            ∀ x : stdSimplex ℝ (Fin (D + 1)),
              |f x.val - ∑ j ∈ Finset.range n, a j * g j x| ≤ ε := by
  sorry

end OMA.S_mo_222569
