import Mathlib

/-!
# Basic norm inequalities for stochastic extragradient analysis

Eduard Gorbunov, Hugo Berard, Gauthier Gidel, and Nicolas Loizou,
*Stochastic Extragradient: General Analysis and Improved Rates*, Appendix C.1,
equations (19)–(21).
https://arxiv.org/abs/2111.08611

In real Euclidean space, the squared norm of a sum is bounded by the number of
summands times the sum of their squared norms. The appendix also gives a lower
bound for the squared norm of a two-vector sum and the polarization identity
using the squared norm of the difference.
-/

open scoped BigOperators RealInnerProductSpace

namespace OMA.S_arxiv_2111_08611

theorem main : ∀ {d n : ℕ}, 1 ≤ n →
    ∀ (v : Fin n → EuclideanSpace ℝ (Fin d)) (a b : EuclideanSpace ℝ (Fin d)),
    ‖∑ i, v i‖ ^ 2 ≤ (n : ℝ) * (∑ i, ‖v i‖ ^ 2) ∧
      ‖a + b‖ ^ 2 ≥ (1 / 2 : ℝ) * ‖a‖ ^ 2 - ‖b‖ ^ 2 ∧
      2 * ⟪a, b⟫ = ‖a‖ ^ 2 + ‖b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  sorry

end OMA.S_arxiv_2111_08611
