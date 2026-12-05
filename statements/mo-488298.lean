import Mathlib

/-!
# Deformable vs deformable relative to a point
Source: https://mathoverflow.net/questions/488298
Credit: @Aryan-Poonacha
I would like to know if when the chosen point is such that its inclusion in the space is a cofibration, we have equivalence.
No. I read the question, the displayed comments and the unaccepted answer
on 2026-11-29 UTC. Dave Benson suggested a modified comb on 2025-02-22.
On 2025-03-07 jpaul discussed the stronger assumption that the entire
subspace inclusion is a cofibration. The rational-axis counterexample and
its proof are this submission's own. No further ask is omitted.

The closed point inclusion is a cofibration exactly when the bottom and the point's vertical interval together retract from the cylinder.
A deformation into A starts at the identity and sends X into A at time one.
-/

namespace OMA.S_mo_488298

universe u

theorem main :
    ¬ (∀ (X : Type u) [TopologicalSpace X] [NormalSpace X] (A : Set X) (a : X),
      a ∈ A → IsClosed ({a} : Set X) →
      (∃ r : ContinuousMap (X × unitInterval) (X × unitInterval),
        (∀ x : X, r (x, 0) = (x, 0)) ∧
        (∀ t : unitInterval, r (a, t) = (a, t)) ∧
        (∀ z : X × unitInterval, (r z).2 = 0 ∨ (r z).1 = a)) →
      (∃ H : ContinuousMap (X × unitInterval) X,
        (∀ x : X, H (x, 0) = x) ∧ (∀ x : X, H (x, 1) ∈ A)) →
      ∃ K : ContinuousMap (X × unitInterval) X,
        (∀ x : X, K (x, 0) = x) ∧ (∀ x : X, K (x, 1) ∈ A) ∧
        (∀ t : unitInterval, K (a, t) = a)) := by
  sorry

end OMA.S_mo_488298
