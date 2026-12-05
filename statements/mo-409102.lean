import Mathlib
/-! # Projection onto level set of convex functional
https://mathoverflow.net/questions/409102

Value-oracle lower bound, even at input zero, level zero and error tolerance one.
`query` chooses the next evaluation point from the preceding exact answers;
`readout` may even use the entire infinite answer sequence.
-/
namespace OMA.S_mo_409102
open MeasureTheory Set
abbrev H {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) := Lp ℝ 2 μ

def Admissible {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → WithTop ℝ) : Prop :=
  (∃ b : ℝ, ∀ x, (b : WithTop ℝ) ≤ F x) ∧
  Convex ℝ {p : E × ℝ | F p.1 ≤ (p.2 : WithTop ℝ)} ∧ LowerSemicontinuous F ∧
  (∃ x, F x ≠ ⊤) ∧ (∃ x, F x = ⊤) ∧ ({x | F x ≤ (0 : ℝ)} : Set E).Nonempty

def history {E : Type*} (query : List (WithTop ℝ) → E) (F : E → WithTop ℝ) : ℕ → List (WithTop ℝ)
  | 0 => []
  | n+1 => history query F n ++ [F (query (history query F n))]

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (query : List (WithTop ℝ) → H μ) (readout : (ℕ → List (WithTop ℝ)) → H μ),
    ∃ F : H μ → WithTop ℝ, Admissible F ∧ ∃ p : H μ,
      F p ≤ (0 : ℝ) ∧ (∀ x, F x ≤ (0 : ℝ) → ‖p‖ ^ 2 ≤ ‖x‖ ^ 2) ∧
      1 < dist (readout (history query F)) p := by sorry
end OMA.S_mo_409102
