import Mathlib

/-! Source: https://mathoverflow.net/questions/320767 -/

namespace OMA.S_mo_320767

abbrev Input := ℝ × ℝ
abbrev Weight := Input →L[ℝ] Input

def relu (x : Input) : Input := (max 0 x.1, max 0 x.2)

noncomputable def symmetricError (W η : Weight) (x : Input) : ℝ :=
  (‖relu ((W + η) x) - relu (W x)‖ + ‖relu ((W - η) x) - relu (W x)‖) / 2

/-- Two centered, two-point noise laws at the same prescribed operator norm
can produce different expected output errors in the same ReLU network. -/
theorem main : ∃ (W η₁ η₂ : Weight) (x : Input),
    ‖W‖ = 1 ∧ ‖x‖ = 1 ∧ ‖η₁‖ = ‖W‖ / 10 ∧ ‖η₂‖ = ‖W‖ / 10 ∧
      symmetricError W η₁ x = 1 / 10 ∧ symmetricError W η₂ x = 0 := by sorry

end OMA.S_mo_320767
