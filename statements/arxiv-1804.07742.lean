import Mathlib

namespace OMA.S_arxiv_1804_07742

open MeasureTheory

/-- A smooth bounded probability density with a unique global maximizer. -/
structure Density where
  pdf : ℝ → ℝ
  mode : ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) pdf
  nonnegative : ∀ y, 0 ≤ pdf y
  bounded : ∃ C, ∀ y, pdf y ≤ C
  mass : ∫ y, pdf y = 1
  unique_peak : ∀ y, y ≠ mode → pdf y < pdf mode

/-- No finite-dimensional identifiable property of smooth bounded real probability densities determines the unique mode (Dearborn and Frongillo, Theorem 1). -/
theorem main :
    ∀ k : ℕ, ¬ ∃ (report : Density → (Fin k → ℝ)) (link : (Fin k → ℝ) → ℝ)
      (V : (Fin k → ℝ) → ℝ → Fin k → ℝ),
      (∀ P, link (report P) = P.mode) ∧
      (∀ (P : Density) r j, Integrable (fun y => P.pdf y * V r y j)) ∧
      (∀ (P : Density) r, report P = r ↔ ∀ j, (∫ y, P.pdf y * V r y j) = 0) := by sorry

end OMA.S_arxiv_1804_07742
