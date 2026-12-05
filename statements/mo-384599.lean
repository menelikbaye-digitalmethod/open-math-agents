import Mathlib

/-! # Continuity of weak solution of elliptic PDE
Source: https://mathoverflow.net/questions/384599

Use the energy Hilbert space (Dirichlet energy inner product with the essential boundary condition imposed) and the bounded load functional. Measure the distance between conforming trial spaces by the operator norm of the difference of their energy-orthogonal projections (gap metric).
-/
namespace OMA.S_mo_384599

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : H →L[ℝ] ℝ),
    ∃ u : (V : Submodule ℝ H) → [FiniteDimensional ℝ V] → H,
      (∀ (V : Submodule ℝ H) [FiniteDimensional ℝ V],
        u V ∈ V ∧ (∀ v ∈ V, inner ℝ (u V) v = F v) ∧
        ∀ w ∈ V, (∀ v ∈ V, inner ℝ w v = F v) → w = u V) ∧
      ∀ (V W : Submodule ℝ H) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W],
        ‖u V - u W‖ ≤ ‖V.starProjection - W.starProjection‖ * ‖F‖ := by
  sorry

end OMA.S_mo_384599
