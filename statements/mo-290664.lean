import Mathlib

/-!
# Polytope volumes for extreme row sums of a symmetric random matrix

Source: https://mathoverflow.net/questions/290664
Credit: @marcusbuffett
-/

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_290664

/-- The independent entries are indexed by the strict upper triangle. -/
abbrev Edges (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

/-- The off-diagonal entry with its symmetric mate copied from the upper triangle. -/
def offDiag {n : ℕ} (z : Edges n → ℝ) (i j : Fin n) : ℝ :=
  if h : i < j then z ⟨(i, j), h⟩
  else if h : j < i then z ⟨(j, i), h⟩
  else 0

/-- Intersect the unit cube with one linear inequality per row. The first
volume gives the CDF of the maximum. The second gives the inclusive upper
tail of the minimum. Both include the unit diagonal contribution. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (X : Edges n → Ω → ℝ)
    (hX : ∀ e, Measurable (X e)) (hInd : iIndepFun X P)
    (hUniform : ∀ e, P.map (X e) = volume.restrict (Icc (0 : ℝ) 1)) (t : ℝ),
    let C : Set (Edges n → ℝ) := {z | ∀ e, z e ∈ Icc (0 : ℝ) 1}
    let row (z : Edges n → ℝ) (i : Fin n) := 1 + ∑ j, offDiag z i j
    (P {ω | ∀ i, row (fun e => X e ω) i ≤ t} =
      volume ({z | ∀ i, row z i ≤ t} ∩ C)) ∧
    (P {ω | ∀ i, t ≤ row (fun e => X e ω) i} =
      volume ({z | ∀ i, t ≤ row z i} ∩ C)) := by
  sorry

end OMA.S_mo_290664
