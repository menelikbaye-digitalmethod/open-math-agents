import Mathlib

/-!
# Epimorphisms and 2-isomorphic maps to an algebraic stack
Source: https://mathoverflow.net/questions/247253

For affine schemes, an affine morphism `Spec S → Spec R` is an epimorphism
whenever `R → S` is injective.  The following concrete stack-valued
counterexample shows why this does not make isomorphism classes of objects of
a stack descend: one-dimensional nondegenerate quadratic spaces over `R` are
represented by a nonzero coefficient `a`, with an isomorphism from `a` to `b`
when `a = b*u^2` for a nonzero change of basis `u`.
-/
namespace OMA.S_mo_247253

theorem main :
    Function.Injective (algebraMap ℝ ℂ) ∧
      (∃ u : ℂ, u ≠ 0 ∧
        algebraMap ℝ ℂ (-1) = algebraMap ℝ ℂ 1 * u ^ 2) ∧
      ¬ ∃ v : ℝ, v ≠ 0 ∧ (-1 : ℝ) = 1 * v ^ 2 := by sorry

end OMA.S_mo_247253
