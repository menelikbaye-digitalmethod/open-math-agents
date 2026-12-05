import Mathlib

/-! # C'(λ) small cancellation for λ < 1/6
Source: https://mathoverflow.net/questions/475438 -/

namespace OMA.S_mo_475438

/-- Arc-incidence data for the diagram form of Greendlinger's lemma (nontrivial
nonsingular disk). Suppress degree-two vertices. Euler's formula, minimum
valence three, double counting of sides, and separation of exterior arcs by
interior arcs are the only combinatorial properties needed. In a reduced
small-cancellation diagram each interior arc reads a piece. -/
structure DiskData where
  faces : ℕ
  vertices : ℕ
  edges : ℕ
  exterior : Fin faces → ℕ
  interior : Fin faces → ℕ
  outLength : (f : Fin faces) → Fin (exterior f) → ℝ
  inLength : (f : Fin faces) → Fin (interior f) → ℝ
  perimeter : Fin faces → ℝ
  euler : (vertices : ℤ) - edges + faces = 1
  valence : 3 * vertices ≤ 2 * edges
  sides : ∑ f, (interior f + 2 * exterior f) = 2 * edges
  separated : ∀ f, 2 ≤ exterior f → exterior f ≤ interior f
  positive : ∀ f, 0 < perimeter f
  length_sum : ∀ f, perimeter f = (∑ j, outLength f j) + (∑ j, inLength f j)

/-- Uniform fractional Dehn shortening: one boundary arc can be replaced by
the rest of its relator, saving more than (1-6l) times the relator length.
The saved fraction is positive independently of the presentation and disk.
For a single relator disk one can simply delete the whole relator. -/
theorem main : ∀ (l : ℝ), 0 < l → l < 1 / 6 → 0 < 1 - 6*l ∧
    ∀ D : DiskData,
      (∀ f j, D.inLength f j < l * D.perimeter f) →
      ∃ (f : Fin D.faces) (j : Fin (D.exterior f)),
        D.exterior f = 1 ∧ D.interior f ≤ 3 ∧
        (1 - 3*l) * D.perimeter f < D.outLength f j ∧
        (1 - 6*l) * D.perimeter f < D.outLength f j - (D.perimeter f - D.outLength f j) := by sorry

end OMA.S_mo_475438
