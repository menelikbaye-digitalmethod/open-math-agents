import Mathlib

/-!
# Sectional curvature of an invariant Weyl connection

Tomasz Dudek and Aleksy Tralle, *On non-positive Weyl connections on Lie
groups*, Proposition 3, equation (1).
https://arxiv.org/abs/2607.17210

The curvature tensors and the Nomizu function are evaluated on the metric Lie
algebra at the identity. The directional Weyl tensor is expressed using the
tensor identity cited in the proof of Proposition 3. Contracting it on a unit
orthogonal pair gives the sectional curvature in equation (1).
-/

namespace OMA.S_arxiv_2607_17210

open scoped InnerProductSpace

noncomputable def directionalCurvature {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : V → V → V → V) (α : V → V → V)
    (E X Y Z : V) : V :=
  R X Y Z + ⟪Z, E⟫_ℝ • (⟪Y, E⟫_ℝ • X - ⟪X, E⟫_ℝ • Y) +
    (⟪Z, Y⟫_ℝ * ⟪X, E⟫_ℝ - ⟪Z, X⟫_ℝ * ⟪Y, E⟫_ℝ) • E +
    ⟪E, E⟫_ℝ • (⟪Z, X⟫_ℝ • Y - ⟪Z, Y⟫_ℝ • X) +
    ⟪Z, α X E⟫_ℝ • Y - ⟪Z, α Y E⟫_ℝ • X +
    ⟪Z, X⟫_ℝ • α Y E - ⟪Z, Y⟫_ℝ • α X E

theorem main : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V → V → V → V) (α : V → V → V) (E X Y : V)
    (hX : ⟪X, X⟫_ℝ = 1) (hY : ⟪Y, Y⟫_ℝ = 1) (hXY : ⟪X, Y⟫_ℝ = 0),
    ⟪directionalCurvature R α E X Y Y, X⟫_ℝ =
      ⟪R X Y Y, X⟫_ℝ + ⟪Y, E⟫_ℝ ^ 2 + ⟪X, E⟫_ℝ ^ 2 -
        ⟪E, E⟫_ℝ - ⟪Y, α Y E⟫_ℝ - ⟪α X E, X⟫_ℝ := by
  sorry

end OMA.S_arxiv_2607_17210
