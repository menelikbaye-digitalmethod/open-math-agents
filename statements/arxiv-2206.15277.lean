import Mathlib

namespace OMA.S_arxiv_2206_15277

abbrev FourDimensionalLp (p : ENNReal) := PiLp p (fun _ : Fin 4 => ℝ)

/-- Theorem 1.1 on reducing the diameter of bounded sets in dimension four. -/
theorem main :
    ∀ (p : ENNReal) [Fact (1 ≤ p)] (X : Set (FourDimensionalLp p)),
      Bornology.IsBounded X →
      X.Subsingleton ∨
        ∃ parts : Fin 16 → Set (FourDimensionalLp p),
          (⋃ i, parts i) = X ∧ ∀ i, Metric.diam (parts i) < Metric.diam X := by
  sorry

end OMA.S_arxiv_2206_15277
