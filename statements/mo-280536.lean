import Mathlib

/-!
# Polynomial blocks with robust zeros

Source: https://mathoverflow.net/questions/280536
Credit: @harryxo

The question asks how to construct the polynomial blocks in the cited paper's
argument, in particular how the uniform perturbation bound in condition (2)
can be arranged jointly with the coefficient and tail bounds in (1) and (3).

Formalization notes:
* The question's arbitrary sequence `a` is a function from naturals to naturals.
* The support condition expresses the displayed block of powers from
  `b k + 1` through `b (k + 1)`. The block endpoints increase strictly,
  as in the construction of the increasing degrees `4 * b k`.
* The coefficient norm is the sum of the absolute values of all nonzero coefficients.
* A perturbation is a real function continuous on the open unit interval.
  Its supremum bound is written pointwise on that interval. The number of
  zeros uses extended cardinality, which also covers an infinite zero set.
* The strict tail bound uses the convergent series of positive budgets
  indexed from `n + 1` onward.
-/

namespace OMA.S_mo_280536

open Set

theorem main : ∀ a : ℕ → ℕ,
    ∃ (b : ℕ → ℕ) (ε η : ℕ → ℝ) (p : ℕ → Polynomial ℝ),
      StrictMono b ∧
      (∀ k, 0 < ε k ∧ 0 < η k) ∧
      (∀ k, ∀ j ∈ (p k).support, b k < j ∧ j ≤ b (k + 1)) ∧
      (∀ k, ∑ j ∈ (p k).support, |(p k).coeff j| ≤ ε k) ∧
      (∀ (k : ℕ) (r : ℝ → ℝ), ContinuousOn r (Ioo 0 1) →
        (∀ t ∈ Ioo 0 1, |r t| ≤ η k) →
        (a (4 * b k) : ℕ∞) ≤ {t ∈ Ioo (0 : ℝ) 1 | (p k).eval t + r t = 0}.encard) ∧
      Summable ε ∧
      (∀ n, (∑' j : ℕ, ε (n + 1 + j)) < η n) := by
  sorry

end OMA.S_mo_280536
