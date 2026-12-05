import Mathlib

/-!
# Mean square derivatives and modifications

Source: https://mathoverflow.net/questions/382002
Credit: @Aryan-Poonacha

The source: `X` is a stochastic process on `ℝ`, and `X'` is a mean square derivative of `X`:
`lim_{h → 0} E[((X(t+h) - X(t))/h - X'(t))²] = 0` for every `t`. Let `Y` be a modification of
`X` and `Y'` a mean square derivative of `Y`. The question: is `Y'` a modification of `X'`, or
even indistinguishable from it? (The answer: a modification, yes; indistinguishable, not in
general.)

Conventions taken here (the standard definitions):
* a stochastic process on `ℝ` is a family `t ↦ X t` of real random variables (measurable maps)
  on a probability space `(Ω, P)`;
* `Y` is a modification of `X` when `P(X t ≠ Y t) = 0` for every `t`;
* `X` and `Y` are indistinguishable when almost surely `X t = Y t` for all `t` simultaneously;
* the expectation of the nonnegative square is taken in `[0, ∞]`, and `h → 0` means `h ≠ 0`.

The opening question (is `Y'` related to `X'` in some way) has no precise content beyond the two
precise questions, which are both stated: `main` says that the first has answer yes and the
second has answer no.
-/

namespace OMA.S_mo_382002

open MeasureTheory Filter Topology

/-- `X` is a stochastic process: every `X t` is a random variable. -/
def IsProcess {Ω : Type} [MeasurableSpace Ω] (X : ℝ → Ω → ℝ) : Prop :=
  ∀ t, Measurable (X t)

/-- `Y` is a modification of `X`: `P(X t ≠ Y t) = 0` for every `t`. -/
def IsModification {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X Y : ℝ → Ω → ℝ) : Prop :=
  ∀ t, X t =ᵐ[P] Y t

/-- `X` and `Y` are indistinguishable: almost surely `X t = Y t` for all `t`. -/
def Indistinguishable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X Y : ℝ → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω

/-- `D` is a mean square derivative of `X`. -/
def IsMSDerivative {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X D : ℝ → Ω → ℝ) : Prop :=
  ∀ t, Tendsto (fun h : ℝ => ∫⁻ ω, ENNReal.ofReal (((X (t + h) ω - X t ω) / h - D t ω) ^ 2) ∂P)
    (𝓝[≠] 0) (𝓝 0)

/-- The first question: is `Y'` always a modification of `X'`? -/
def ModificationClaim : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y X' Y' : ℝ → Ω → ℝ), IsProcess X → IsProcess Y → IsProcess X' → IsProcess Y' →
    IsModification P X Y → IsMSDerivative P X X' → IsMSDerivative P Y Y' →
    IsModification P X' Y'

/-- The second question: is `Y'` always indistinguishable from `X'`? -/
def IndistinguishableClaim : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y X' Y' : ℝ → Ω → ℝ), IsProcess X → IsProcess Y → IsProcess X' → IsProcess Y' →
    IsModification P X Y → IsMSDerivative P X X' → IsMSDerivative P Y Y' →
    Indistinguishable P X' Y'

/-- `Y'` is always a modification of `X'`, but not always indistinguishable from it. -/
theorem main : ModificationClaim ∧ ¬ IndistinguishableClaim := by
  sorry

end OMA.S_mo_382002
