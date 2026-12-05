import Mathlib
/-!
# A circle example for two Hodge stars
On the circle, take g=dx², h=e^{2 sin x}dx² and the g-harmonic
0-form ω=1. Then *h(*g ω)=e^{−sin x}; it is not closed because its
derivative at zero is −1. The theorem verifies the periodic conformal
factor and this derivative, refuting the proposed closedness implication.
Source: https://mathoverflow.net/questions/301974
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_301974

theorem main :
  (∀ x : ℝ, 0 < Real.exp (2*Real.sin x)) ∧
  (∀ x : ℝ, Real.exp (2*Real.sin (x+2*Real.pi)) = Real.exp (2*Real.sin x)) ∧
  HasDerivAt (fun x : ℝ => Real.exp (-Real.sin x)) (-1) 0 ∧
  (∀ x : ℝ, HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 x) := by sorry
end OMA.S_mo_301974