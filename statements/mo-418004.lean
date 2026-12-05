import Mathlib

namespace OMA.S_mo_418004

def HasBoundedVariation (d : ℕ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  MeasureTheory.LocallyIntegrable f MeasureTheory.volume ∧
  ∃ M : ℝ, ∀ φ : (Fin d → ℝ) → (Fin d → ℝ),
    ContDiff ℝ 1 φ →
    HasCompactSupport φ →
    (∀ x, ∑ i : Fin d, (φ x i) ^ 2 ≤ 1) →
    |∫ x, f x * ∑ i : Fin d, fderiv ℝ φ x (Pi.single i (1 : ℝ)) i| ≤ M

def UniformlyElliptic (d : ℕ) (C : ℝ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < C ∧ ∀ x ξ : Fin d → ℝ,
    dotProduct ξ ((σ x * (σ x).transpose).mulVec ξ) ≥ C * dotProduct ξ ξ

def IsLocallyLipschitz (d : ℕ) (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ i j : Fin d, ∀ x : Fin d → ℝ,
    ∃ U ∈ nhds x, ∃ K : NNReal, LipschitzOnWith K (fun y => σ y i j) U

theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ),
      (∀ i j : Fin d, HasBoundedVariation d (fun x => σ x i j)) →
      (∃ C : ℝ, UniformlyElliptic d C σ) →
      ∃ (c : ℝ) (σn : ℕ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ),
        (∀ n, IsLocallyLipschitz d (σn n)) ∧
        (∀ n, UniformlyElliptic d c (σn n)) ∧
        Filter.Tendsto
          (fun n => MeasureTheory.volume {x : Fin d → ℝ | σn n x ≠ σ x})
          Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_418004
