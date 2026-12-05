import Mathlib

/-! Source: https://mathoverflow.net/questions/423694
Formalization credit: @brownjasonlee. The prediction is tested against
normalized tilted Haar measure on the actual unitary group. The quantitative
lower bound on the error applies at every size, including any sequence with
a fixed gap between two prescribed row sums. The occupied columns may be
any subset, in particular the first N columns of the question. -/
namespace OMA.S_mo_423694
open MeasureTheory Matrix
noncomputable section
abbrev U (L : ℕ) := Matrix.unitaryGroup (Fin L) ℂ
local instance (L : ℕ) : MeasurableSpace (U L) := borel _
def occupancy {L} (J : Finset (Fin L)) (A : U L) (i : Fin L) : ℝ :=
  ∑ j ∈ J, ‖(A.val i j)‖^2
def density {L} (J : Finset (Fin L)) (ω : Fin L → ℝ) (A : U L) : ℝ :=
  Real.exp (-(∑ i, ω i * occupancy J A i))
def mean {L} (P : Measure (U L)) (J : Finset (Fin L)) (ω : Fin L → ℝ) (i : Fin L) : ℝ :=
  (∫ A, occupancy J A i * density J ω A ∂P) / ∫ A, density J ω A ∂P
def proposed (L : ℕ) (p t : ℝ) : ℝ := L * (t-p) / ((1-t)*t)

theorem main : ∀ (L : ℕ) (P : Measure (U L)) [IsProbabilityMeasure P] [P.IsMulLeftInvariant]
    (J : Finset (Fin L)),
    (∀ (ω : Fin L → ℝ) (i j : Fin L), ω i ≤ ω j → mean P J ω j ≤ mean P J ω i) ∧
    (∀ (t : Fin L → ℝ) (i j : Fin L),
      let p := (J.card:ℝ)/L
      let ω := fun k => proposed L p (t k)
      0 < p → p < 1 → 0 < t i → t i < t j → t j < 1 →
      t j-t i ≤ |mean P J ω i-t i| + |mean P J ω j-t j|) := by sorry
end
end OMA.S_mo_423694
