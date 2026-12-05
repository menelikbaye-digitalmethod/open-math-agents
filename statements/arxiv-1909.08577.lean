import Mathlib

namespace OMA.S_arxiv_1909_08577

/-- Alexandre Tchernev, *Dynamical systems on chain complexes and canonical
minimal resolutions* (https://arxiv.org/abs/1909.08577), Proposition 2.7(c–e).
In the endomorphism ring of a chain complex, the displayed normalization of
a homotopy produces a partial splitting whenever either inner-inverse
identity holds. It produces a splitting when the differential is preserved
and fixes a homotopy that is already a partial splitting. -/
theorem main :
    ∀ (R : Type*) [Ring R] (d D : R), d * d = 0 →
      (d * D * d = d ∨ D * d * D = D) →
      let V := D * d * D * (1 - D * d)
      V * V = 0 ∧ V * d * V = V ∧
        (d * D * d = d → d * V * d = d) ∧
        (D * D = 0 → D * d * D = D → V = D) := by
  sorry

end OMA.S_arxiv_1909_08577
