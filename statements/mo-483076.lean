import Mathlib

/-!
# Helly number of closed unit balls in Euclidean space

Source: https://mathoverflow.net/questions/483076

The least positive Helly number is d + 1. Subfamilies of size at most k
are used so the definition also applies to families with fewer than k balls.
-/

namespace OMA.S_mo_483076

def unitBallHelly (d k : ℕ) : Prop :=
  ∀ (ι : Type) (centers : ι → EuclideanSpace ℝ (Fin d)),
    (∀ s : Finset ι, s.card ≤ k →
      ∃ x, ∀ i ∈ s, dist x (centers i) ≤ 1) →
    ∃ x, ∀ i, dist x (centers i) ≤ 1

theorem main : ∀ d k : ℕ, 0 < k → (unitBallHelly d k ↔ d + 1 ≤ k) := by
  sorry

end OMA.S_mo_483076
