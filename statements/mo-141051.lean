import Mathlib

namespace OMA.S_mo_141051

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

abbrev Mat (p : ℕ) := Matrix (Fin p) (Fin p) ℝ
abbrev PD (p : ℕ) := {A : Fin p → Fin p → ℝ // (Matrix.of A).PosDef}

noncomputable def probe {p k : ℕ} (c : Fin k → Fin p) (T : Mat k) (A : PD p) : ℝ :=
  (((Matrix.of A.val).submatrix c c) * T).trace

def MatrixGamma {p : ℕ} (μ : Measure (PD p)) (α β : ℝ) (S : Mat p) : Prop :=
  ∀ (k : ℕ) (c : Fin k → Fin p) (T : Mat k), T.IsSymm →
    0 ∈ interior (integrableExpSet (probe c T) μ) ∧
    cgf (probe c T) μ =ᶠ[𝓝 0] fun t =>
      -α * Real.log ((1 - (β * t) • (S.submatrix c c * T)).det)

theorem main : ∀ (p : ℕ), 0 < p → ∀ (α β : ℝ) (S : Mat p),
    ((p : ℝ) - 1) / 2 < α → 0 < β → S.PosDef →
    ∀ (μ : Measure (PD p)), IsProbabilityMeasure μ → MatrixGamma μ α β S →
    ∀ i j : Fin p,
      (∫ A, A.val i j ∂μ) = α * β * S i j ∧
      variance (fun A : PD p => A.val i j) μ =
        α * β ^ 2 / 2 * (S i i * S j j + (S i j) ^ 2) := by
  sorry

end OMA.S_mo_141051
