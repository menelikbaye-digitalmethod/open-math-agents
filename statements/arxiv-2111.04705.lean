import Mathlib

/-!
# Invariance of the two-sample rank statistic under pooled centering

Marc Hallin and Gilles Mordant, *On the Finite-Sample Performance of Measure
Transportation-Based Multivariate Rank Tests*, Section 2.3.2, equations (2)
and (3) and the equivalent contrast immediately following them.
https://arxiv.org/abs/2111.04705

The difference of two group mean scores and the first group mean score
centered by the pooled mean give the same covariance-standardized quadratic
statistic with exact covariance. A grid assignment is represented by its permutation of labeled
grid points, allowing repeated grid values.
-/

namespace OMA.S_arxiv_2111_04705

open MeasureTheory ProbabilityTheory

abbrev GridIndex (n₁ n₂ : ℕ) := Fin n₁ ⊕ Fin n₂

noncomputable def groupDifference {n₁ n₂ d : ℕ} {Ω : Type*}
    (score : GridIndex n₁ n₂ → Fin d → ℝ) (assignment : Ω → Equiv.Perm (GridIndex n₁ n₂))
    (ω : Ω) (k : Fin d) : ℝ :=
  (∑ i : Fin n₁, score (assignment ω (Sum.inl i)) k) / n₁ -
    (∑ i : Fin n₂, score (assignment ω (Sum.inr i)) k) / n₂

noncomputable def pooledContrast {n₁ n₂ d : ℕ} {Ω : Type*}
    (score : GridIndex n₁ n₂ → Fin d → ℝ) (assignment : Ω → Equiv.Perm (GridIndex n₁ n₂))
    (ω : Ω) (k : Fin d) : ℝ :=
  (∑ i : Fin n₁, score (assignment ω (Sum.inl i)) k) / n₁ -
    (∑ i, score i k) / ((n₁ : ℝ) + n₂)

noncomputable def scoreCovariance {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => covariance (fun ω => D ω i) (fun ω => D ω j) μ

noncomputable def statistic {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → Fin d → ℝ) (ω : Ω) : ℝ :=
  dotProduct (D ω) ((scoreCovariance μ D)⁻¹.mulVec (D ω))

theorem main : ∀ (n₁ n₂ d : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (score : GridIndex n₁ n₂ → Fin d → ℝ)
    (assignment : Ω → Equiv.Perm (GridIndex n₁ n₂)),
    0 < n₁ → 0 < n₂ →
    IsUnit (scoreCovariance μ (groupDifference score assignment)).det →
    ∀ ω, statistic μ (groupDifference score assignment) ω =
      statistic μ (pooledContrast score assignment) ω := by
  sorry

end OMA.S_arxiv_2111_04705
