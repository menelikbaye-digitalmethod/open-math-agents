import Mathlib

/-!
Source: https://mathoverflow.net/questions/249995
Credit: @joaonevess

Let P₁, …, Pₘ be points in ℝⁿ with all pair distances less than 1, and let
pᵢⱼ be nonnegative weights on ordered pairs summing to 1. Suppose ε > 0 and
the total weight of pairs at distance greater than ε is less than ε.

Is there a way to choose ε′ and δ and cluster these points into groups
satisfying these three conditions?

• ε′ and δ only depend on ε, not on n,m. As ε goes to 0, ε′ and δ go to 0 also.
• Any two points in the same group have distance less than ε′.
• The total probability of pairs of points from different groups is less than δ.

The only posted answer, in its first part, refutes this with a cube and mass
on edges. The proof scales the cube to Euclidean diameter 1/2 to meet the
strict diameter bound, and uses the uniform law on ordered adjacent pairs.

EuclideanSpace is ℝⁿ with the ℓ² metric. Fin m indexes the given points and
provides labels for the at most m nonempty groups of any partition. The
functions radius and cut are chosen before the instance and tend to zero
from positive ε. The two event probabilities are finite sums of the weights
over the indicated pairs, preserving the strict inequalities in the question.
-/

namespace OMA.S_mo_249995

open Filter Topology

theorem main :
    ∃ radius cut : ℝ → ℝ,
      Tendsto radius (𝓝[>] 0) (𝓝 0) ∧ Tendsto cut (𝓝[>] 0) (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (P : Fin m → EuclideanSpace ℝ (Fin n))
          (p : Fin m → Fin m → ℝ),
          (∀ i j, dist (P i) (P j) < 1) →
          (∀ i j, 0 ≤ p i j) →
          (∑ i, ∑ j, p i j) = 1 →
          (∑ i, ∑ j, if ε < dist (P i) (P j) then p i j else 0) < ε →
          ∃ group : Fin m → Fin m,
            (∀ i j, group i = group j → dist (P i) (P j) < radius ε) ∧
            (∑ i, ∑ j, if group i ≠ group j then p i j else 0) < cut ε := by sorry
end OMA.S_mo_249995
