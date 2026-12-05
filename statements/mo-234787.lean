import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Uniform

/-!
# Limit (convergence) of stopping times

Source: https://mathoverflow.net/questions/234787
Credit: @yhay81

The question asks whether a weak limit `τ` of stopping times of the natural filtration of a
continuous semimartingale `B` is again a stopping time. The answer first argued that
`g(τ ∧ t)` is independent of `σ(B_s - B_t, s > t)`, "which should make it `F_t`-measurable".
A comment shows that this step needs justification with a finite example: toss two fair
dice, let `X₁, X₂` be the numbers shown and `Y` the indicator that `X₁ + X₂` is even, and take
`F = σ(X₁, X₂)`. Then (i) `X₁` and `X₂` are independent, (ii) `Y` is `F`-measurable, (iii) `Y`
is independent of `X₂`, but (iv) `Y` is not `σ(X₁)`-measurable.

Stated here is that example. The sample space is `Fin 6 × Fin 6` with the uniform probability
measure (the faces are numbered `0, …, 5` instead of `1, …, 6`, which does not change the
parity of the sum), `X₁` and `X₂` are the two coordinates, and `Y` is the Boolean "the sum is
even". `σ(X₁, X₂)` and `σ(X₁)` are the pulled-back σ-algebras `MeasurableSpace.comap`.

Not stated here: the question about stopping times, and the answer's later argument for
Brownian motion.
-/

namespace OMA.S_mo_234787

open MeasureTheory ProbabilityTheory

/-- The outcomes of two dice. -/
abbrev Ω : Type := Fin 6 × Fin 6

/-- The uniform probability measure on the `36` outcomes. -/
noncomputable def P : Measure Ω := (PMF.uniformOfFintype Ω).toMeasure

/-- The number shown by the first die. -/
def X₁ (ω : Ω) : Fin 6 := ω.1

/-- The number shown by the second die. -/
def X₂ (ω : Ω) : Fin 6 := ω.2

/-- The indicator that the sum of the two numbers is even. -/
def Y (ω : Ω) : Bool := decide (Even (ω.1.val + ω.2.val))

theorem main :
    IsProbabilityMeasure P ∧ IndepFun X₁ X₂ P ∧
      Measurable[MeasurableSpace.comap (fun ω => (X₁ ω, X₂ ω)) inferInstance] Y ∧
      IndepFun Y X₂ P ∧ ¬ Measurable[MeasurableSpace.comap X₁ inferInstance] Y := by
  sorry

end OMA.S_mo_234787
