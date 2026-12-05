import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2607_10971

abbrev Point (q : ℕ) := (Fin (2 * q) → ℝ) × ℝ
abbrev LatticePoint (q : ℕ) := (Fin (2 * q) → ℤ) × ℤ

def gaugeFourth {q : ℕ} (x : Point q) : ℝ :=
  (∑ i, (x.1 i) ^ 2) ^ 2 + x.2 ^ 2

noncomputable def latticeCount (q : ℕ) (t : ℝ) : ℕ :=
  {z : LatticePoint q | gaugeFourth (q := q) (fun i => (z.1 i : ℝ), (z.2 : ℝ)) ≤ t ^ 4}.ncard

noncomputable def unitBallVolume (q : ℕ) : ℝ :=
  (MeasureTheory.volume {x : Point q | gaugeFourth x ≤ 1}).toReal

noncomputable def discrepancy (q : ℕ) (t : ℝ) : ℝ :=
  (latticeCount q t : ℝ) - unitBallVolume q * t ^ (2 * q + 2)

def AdmissibleExponent (q : ℕ) (κ : ℝ) : Prop :=
  ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧
    ∀ t : ℝ, T ≤ t → |discrepancy q t| ≤ C * t ^ κ

/-- Gath's optimal discrepancy exponent for the Cygan–Korányi lattice-point problem. -/
theorem main :
    ∀ q : ℕ, 3 ≤ q →
      IsGLB {κ : ℝ | AdmissibleExponent q κ} (2 * (q : ℝ) - 1) := by
  sorry

end OMA.S_arxiv_2607_10971
