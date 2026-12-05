import Mathlib

/-! Source: https://mathoverflow.net/questions/420681 -/

namespace OMA.S_mo_420681

open Set MeasureTheory

/-- The topological disjoint union of a countable Borel partition of the real line has a continuous Borel isomorphism to the real line. -/
theorem main : ∀ (s : ℕ → Set ℝ), (∀ i, MeasurableSet (s i)) →
  Pairwise (fun i j => Disjoint (s i) (s j)) → (⋃ i, s i) = univ →
  ∃ e : (Σ i, s i) ≃ᵐ ℝ, Continuous e := by sorry

end OMA.S_mo_420681
