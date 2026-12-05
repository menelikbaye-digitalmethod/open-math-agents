import Mathlib

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace OMA.S_arxiv_2611_14091

noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

local instance (d : ℕ) : MeasurableSpace (Mat d) := borel (Mat d)

def IsUnitary {d : ℕ} (U : Mat d) : Prop :=
  U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1

def IsHaarLaw (d : ℕ) (μ : Measure (Mat d)) : Prop :=
  IsProbabilityMeasure μ ∧ μ {U | IsUnitary U} = 1 ∧
    ∀ V : Mat d, IsUnitary V → Measure.map (fun U => V * U) μ = μ

def drift (d : ℕ) : Mat d :=
  Complex.I • Matrix.diagonal (fun j : Fin d =>
    ((Real.rpow (j.val + 1 : ℝ) (3 / 2 : ℝ) : ℝ) : ℂ))

open Classical in
def treeWeight {d : ℕ} (A : Mat d) (G : SimpleGraph (Fin d)) : ℝ≥0∞ :=
  ∑ j, ∑ k ∈ Finset.univ.filter (fun k => j < k ∧ G.Adj j k),
    (ENNReal.ofReal ‖A j k‖)⁻¹

def minimumWeight {d : ℕ} (U : Mat d) : ℝ≥0∞ :=
  ⨅ G : {G : SimpleGraph (Fin d) // G.IsTree},
    treeWeight (U.conjTranspose * drift d * U) G.val

def expectedMinimumWeight (d : ℕ) (μ : Measure (Mat d)) : ℝ≥0∞ :=
  ∫⁻ U, minimumWeight U ∂μ

/-- Conjecture 2 of https://arxiv.org/abs/2611.14091v2. -/
theorem main :
    ∀ μ : (d : ℕ) → Measure (Mat d),
      (∀ d, 0 < d → IsHaarLaw d (μ d)) →
      ∃ α : ℝ, 0 < α ∧
        (∀ᶠ d in atTop, expectedMinimumWeight d (μ d) < ⊤) ∧
        Tendsto (fun d : ℕ => Real.sqrt (Real.log (d : ℝ)) *
          (expectedMinimumWeight d (μ d)).toReal) atTop (𝓝 α) := by
  sorry

end

end OMA.S_arxiv_2611_14091
