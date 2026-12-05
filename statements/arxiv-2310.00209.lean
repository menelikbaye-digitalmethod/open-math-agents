import Mathlib

/-!
# Spatial constancy of pressure on an entropy-wave interface

Wei Wang, Zhifei Zhang, and Wenbin Zhao, *Nonlinear stability of entropy
waves for the Euler equations*, Section 3.4, equations (3.15)–(3.19).
https://arxiv.org/abs/2310.00209

At any fixed time, represent interface traces in horizontal coordinates
on the universal cover of the two-dimensional torus. Equality of the
pressure traces and the tangential pressure forces, together with the
density jump, implies that the trace derivative vanishes. Consequently
the common pressure trace is spatially constant.
-/

namespace OMA.S_arxiv_2310_00209

theorem main :
    ∀ (pPlus pMinus rhoPlus rhoMinus : ℝ × ℝ → ℝ),
    Differentiable ℝ pPlus →
    (∀ x, pPlus x = pMinus x) →
    (∀ x, 0 < rhoPlus x ∧ 0 < rhoMinus x ∧ rhoPlus x ≠ rhoMinus x) →
    (∀ x v, fderiv ℝ pPlus x v / rhoPlus x = fderiv ℝ pMinus x v / rhoMinus x) →
    (∀ x, fderiv ℝ pPlus x = 0) ∧
      (∃ q : ℝ, ∀ x, pPlus x = q ∧ pMinus x = q) := by
  sorry

end OMA.S_arxiv_2310_00209
