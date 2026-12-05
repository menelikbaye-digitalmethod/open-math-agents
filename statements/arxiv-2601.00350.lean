import Mathlib

namespace OMA.S_arxiv_2601_00350

open MeasureTheory
open scoped NNReal

/-- At each cell the effort is cumulative. Each time slice uses the available budget. -/
def admissible {X : Type} (cost : (X → ℝ≥0) → ℝ≥0 → Prop)
    (E : ℝ≥0 → ℝ≥0) (φ : X → ℝ≥0 → ℝ≥0) : Prop :=
  (∀ x, Monotone (φ x)) ∧ ∀ t, cost (fun x => φ x t) (E t)

/-- The plan is chosen before the unknown stationary location is revealed.
Its true detection probability must attain the optimum at each elapsed time. -/
def search (X : Type) (cost : (X → ℝ≥0) → ℝ≥0 → Prop) : Prop :=
  ∀ (E : ℝ≥0 → ℝ≥0) (d : X → ℝ≥0 → ℝ),
    Monotone E → (∀ t, 0 < t → 0 < E t) →
    (∀ x u, d x u ∈ Set.Icc 0 1) →
    ∃ ψ, admissible cost E ψ ∧ ∀ x t φ, admissible cost E φ →
      d x (φ x t) ≤ d x (ψ x t)

def cellCost {X : Type} (f : X → ℝ≥0) (b : ℝ≥0) : Prop :=
  Summable (fun x => (f x : ℝ)) ∧ ∑' x, (f x : ℝ) = (b : ℝ)

def densityCost {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ≥0) (b : ℝ≥0) : Prop :=
  Integrable (fun x => (f x : ℝ)) μ ∧ ∫ x, (f x : ℝ) ∂μ = (b : ℝ)

/-- Discrete possibility areas carry counting cost. Continuous areas carry Lebesgue cost
on the support of the nondegenerate target law with a density. -/
theorem main :
    (∀ X : Type, Countable X → Nontrivial X → search X cellCost) ∧
    (∀ (n : ℕ) (_ : 0 < n) (π : Measure (Fin n → ℝ)), IsProbabilityMeasure π →
      Measure.AbsolutelyContinuous π volume → ¬ π.support.Countable →
      search π.support (densityCost (Measure.comap ((↑) : π.support → (Fin n → ℝ)) volume))) := by
  sorry

end OMA.S_arxiv_2601_00350
