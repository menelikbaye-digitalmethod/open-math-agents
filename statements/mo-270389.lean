import Mathlib

/-!
# On the global, smooth isometric embedding of a torus into $\mathbb{R}^3$

Source: https://mathoverflow.net/questions/270389
Credit: @Aryan-Poonacha
Is there any smooth, or at least $C^2$, global isometric embedding of the flat torus into $\mathbb{R}^3$?
No. I read the question and the displayed comments on 2026-11-29 UTC.
There was no accepted answer. Ayan gives the answer and the elliptic-point
argument in the question (2017-05-22). Only the Lean formalization
of this argument is this submission's own. Question 2 about sufficiency
of positive curvature somewhere for a prescribed metric is omitted.
A flat torus is the Euclidean plane modulo a full lattice L(ℤ²).
A map on the cover descends to an injection exactly when its equal values
are the lattice equivalences. The compact quotient makes this an embedding.
The norm equality is the isometry condition on tangent vectors.
-/

namespace OMA.S_mo_270389

theorem main : ∀ (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)),
    ¬ ∃ F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 2 F ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), F x = F y ↔
        ∀ i : Fin 2, ∃ k : ℤ, (L.symm (x - y)) i = (k : ℝ)) ∧
      (∀ x v : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ F x v‖ = ‖v‖) := by
  sorry

end OMA.S_mo_270389
