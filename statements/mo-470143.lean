import Mathlib

/-! Source: https://mathoverflow.net/questions/470143 -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace OMA.S_mo_470143

/-- The partial sum after k steps of a sample of n independent increments. -/
noncomputable def position {n : ℕ} (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, if h : i < n then w ⟨i, h⟩ else 0

/-- Survival through step k, as an event in the first n increments. -/
def survives {n : ℕ} (k : ℕ) : Set (Fin n → ℝ) :=
  {w | ∀ j, 0 < j → j ≤ k → |position w j| ≤ Real.sqrt j}

/-- Both probabilities use the same finite product of the common step law. -/
noncomputable def loss (μ : Measure ℝ) (n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n => μ)).real (survives (n - 1)) -
    (Measure.pi (fun _ : Fin n => μ)).real (survives n)

/-- For each bounded symmetric step law of mean zero and variance 1/2,
is there an eventually positive lower bound tending to zero on the exit masses? -/
theorem main : ∀ (μ : Measure ℝ), IsProbabilityMeasure μ →
    Measure.map (fun x : ℝ => -x) μ = μ →
    (∀ᵐ x ∂μ, |x| ≤ 1) →
    (∫ x, x ∂μ) = 0 →
    (∫ x, x ^ 2 ∂μ) = 1 / 2 →
    ∃ (g : ℕ → ℝ) (n₀ : ℕ), Tendsto g atTop (𝓝 0) ∧
      ∀ n ≥ n₀, 0 < g n ∧ g n ≤ loss μ n := by sorry

end OMA.S_mo_470143
