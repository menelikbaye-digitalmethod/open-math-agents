import Mathlib

open Filter MeasureTheory
open scoped ContDiff NNReal

namespace OMA.S_mo_392619

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- At each boundary point a rigid coordinate chart makes the domain a local
strict subgraph of a Lipschitz function. -/
def HasLipschitzBoundary (Ω : Set Plane) : Prop :=
  ∀ p ∈ frontier Ω,
    ∃ (r : ℝ) (chart : AffineIsometryEquiv ℝ Plane Plane)
      (L : ℝ≥0) (h : ℝ → ℝ),
      0 < r ∧ LipschitzWith L h ∧
        ∀ x ∈ Metric.ball p r, x ∈ Ω ↔ chart x 1 < h (chart x 0)

def IsSmoothTest (Ω : Set Plane) (u : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω

noncomputable def rayleighQuotient (u : Plane → ℝ) : ℝ :=
  (∫ x, ‖fderiv ℝ u x‖ ^ 2) / (∫ x, (u x) ^ 2)

/-- The Dirichlet eigenvalues in increasing order with multiplicity, indexed
from zero. The min–max formulation uses compactly supported smooth functions,
which are dense in the Dirichlet form domain H¹₀(Ω). -/
noncomputable def dirichletEigenvalue (Ω : Set Plane) (k : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ V : Submodule ℝ (Plane → ℝ),
    Module.finrank ℝ V = k + 1 ∧ (∀ u ∈ V, IsSmoothTest Ω u) ∧
      t = sSup (rayleighQuotient '' {u ∈ (V : Set (Plane → ℝ)) | u ≠ 0})}

/-- MathOverflow 392619. If a Lipschitz planar domain has discrete
Dirichlet spectrum, must its consecutive gaps be unbounded? Discreteness
is expressed by divergence of the variational eigenvalues. -/
theorem main :
    ∀ Ω : Set Plane, IsOpen Ω → IsConnected Ω → HasLipschitzBoundary Ω →
      Tendsto (dirichletEigenvalue Ω) atTop atTop → ∀ N : ℝ, 0 < N →
        ∃ k : ℕ, N < dirichletEigenvalue Ω (k + 1) - dirichletEigenvalue Ω k := by
  sorry

end OMA.S_mo_392619
