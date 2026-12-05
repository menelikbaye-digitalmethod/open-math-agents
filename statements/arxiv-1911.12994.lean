import Mathlib

/-!
# Lower semicontinuity of the first conjugate time

Ivan Beschastnyi, Ugo Boscain, and Mario Sigalotti,
*An obstruction to small-time controllability of the bilinear Schrödinger equation*,
Corollary 3.2 in Section 3.2.
https://arxiv.org/abs/1911.12994

The caustic is the zero set of the continuous Jacobian of the projected flow.
At time zero the projected flow is the identity, so its Jacobian is one. We
express the corollary directly in terms of this Jacobian. The first zero time
is positive and lower semicontinuous, and has a positive lower bound on each
compact set of initial points.
-/

namespace OMA.S_arxiv_1911_12994

open scoped NNReal ENNReal

noncomputable def firstZero {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 => (t : ℝ≥0∞)) '' {t | J (x, t) = 0})

theorem main : ∀ {M : Type*} [TopologicalSpace M] (J : M × ℝ≥0 → ℝ),
    Continuous J → (∀ x, J (x, 0) = 1) →
    (∀ x, 0 < firstZero J x) ∧ LowerSemicontinuous (firstZero J) ∧
      ∀ K : Set M, IsCompact K → ∃ ε : ℝ≥0, 0 < ε ∧
        ∀ x ∈ K, (ε : ℝ≥0∞) ≤ firstZero J x := by
  sorry

end OMA.S_arxiv_1911_12994
