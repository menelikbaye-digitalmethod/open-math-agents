import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1 of step NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1
-- Credit: @Oceanswave

/-!
# Nonzero-Data and Discrete Exhaustion Reduction of Leray–Kato Local Theory

Eliminates trivial zero initial data (`u₀ = 0`, which admits the explicit global zero solution)
from `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1`, discretizes the continuous
sub-interval exhaustion `T' < T` to rational endpoints `T * (k + 1) / (k + 2)`, replaces real
Sobolev bounds `ENNReal.ofReal C` by integer bounds `(C : ℝ≥0∞)`, and reduces real blow-up
thresholds `M : ℝ` to natural numbers `k : ℕ`.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

def H1 : Prop :=
  (∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → (∃ x : ℝ³, u₀ x ≠ 0) →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖) →
  (∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) ∧
      ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖)

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ → (∃ x : ℝ³, u₀ x ≠ 0) →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1
