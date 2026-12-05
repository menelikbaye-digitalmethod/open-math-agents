import Mathlib
/-! # A question on the paper of Łaba and Wolff
https://mathoverflow.net/questions/270727
Change of variables back from normalized cube coordinates in spacetime: physical superlevel measure has the positive Jacobian factor, although preimages have its inverse. -/
namespace OMA.S_mo_270727
open MeasureTheory
open scoped Pointwise
abbrev Space (d : ℕ) := Fin (d+1) → ℝ
theorem main : ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∀ (b : Space d) (S Q : Set (Space d)) (f : Space d → ℂ) (t : ℝ),
    let a := fun x : Space d => b + Real.sqrt δ • x
    let J := ENNReal.ofReal ((Real.sqrt δ)^(d+1))
    volume (a '' S) = J * volume S ∧
    volume (a ⁻¹' S) = ENNReal.ofReal (((Real.sqrt δ)^(d+1))⁻¹) * volume S ∧
    volume {y ∈ a '' Q | t < ‖f y‖} = J * volume {x ∈ Q | t < ‖f (a x)‖} := by sorry
end OMA.S_mo_270727
