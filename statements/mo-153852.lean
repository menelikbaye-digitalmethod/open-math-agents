import Mathlib

/-!
# Analytic contraction of the Stone-Čech compactification of `ℂ`

Source: https://mathoverflow.net/questions/153852
Credit: @ssepic

Let `S` be the Stone-Čech compactification of `ℂ`. Any meromorphic function
`f : ℂ → ℂℙ¹` extends (continuously) to `S`. The question: do the meromorphic functions
separate the points of `S`? We state the affirmative answer (the source allows that the
answer may depend on set theory; the second question, "what is `S/∼`", is not a yes/no
claim and is not stated).

Conventions:
* `ℂℙ¹` is the Riemann sphere `OnePoint ℂ` (compact Hausdorff), `∞` its point at infinity.
* A meromorphic function `f : ℂ → ℂℙ¹` is a holomorphic map to the Riemann sphere: near
  every point `z` it is given by a function `h` analytic at `z`, either as `f = h` (when
  `f z ≠ ∞`) or as `f = 1 / h` (when `f z = ∞`, with `1/0 = ∞`). This includes the constant
  `∞`. Such a map is continuous.
* The extension to `S = StoneCech ℂ` is `stoneCechExtend`, the unique continuous extension.
-/

namespace OMA.S_mo_153852

open Filter Topology OnePoint

/-- `f : ℂ → ℂℙ¹` is meromorphic (holomorphic into the Riemann sphere), written locally as
`h` or `1/h` with `h` analytic. -/
def IsMeromorphicSphere (f : ℂ → OnePoint ℂ) : Prop :=
  ∀ z : ℂ,
    (f z ≠ ∞ → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ ∀ᶠ w in 𝓝 z, f w = (h w : OnePoint ℂ)) ∧
    (f z = ∞ → ∃ h : ℂ → ℂ, AnalyticAt ℂ h z ∧ h z = 0 ∧
      ∀ᶠ w in 𝓝 z, (h w = 0 → f w = ∞) ∧ (h w ≠ 0 → f w = ((h w)⁻¹ : ℂ)))

/-- The meromorphic functions on `ℂ`, extended to the Stone-Čech compactification,
separate its points. -/
theorem main :
    ∀ p q : StoneCech ℂ, p ≠ q →
      ∃ (f : ℂ → OnePoint ℂ) (hf : Continuous f), IsMeromorphicSphere f ∧
        stoneCechExtend hf p ≠ stoneCechExtend hf q := by
  sorry

end OMA.S_mo_153852
