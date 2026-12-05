import Mathlib

/-!
# Smoothing properties of convolutions of P¹(ℝ) by SL(2, ℝ)

Source: https://mathoverflow.net/questions/300289
Credit: @LewisCrabtree

Consider the projective (Möbius) action of `SL(2, ℝ)` on `P¹(ℝ)`. Call a Borel probability
measure `μ` on `SL(2, ℝ)` smoothing if for every `α ∈ P¹(ℝ)`, the convolution `μ * δ_α`
(the law of `A · α` for `A ~ μ`) is absolutely continuous with respect to Lebesgue measure on
`P¹(ℝ)`. Let `μ̄` denote the law of `A⁻¹` when `A ~ μ`.
Question: If `μ` is smoothing, does it follow that `μ̄` is also smoothing?

This is the only ask. There are no posted answers and no comments (checked on 2026-11-29).

Translation notes:
* Following the source's parametrization, `P¹(ℝ)` is represented as the one-point compactification
  `OnePoint ℝ ≅ ℝ ∪ {∞}` with its Borel σ-algebra, and `SL(2, ℝ)` is
  `Matrix.SpecialLinearGroup (Fin 2) ℝ` with its Borel σ-algebra.
* The Möbius action `mobiusAction A α` sends `x ∈ ℝ` to `(a x + b) / (c x + d)` (or `∞` if
  `c x + d = 0`) and `∞` to `a / c` (or `∞` if `c = 0`), which coincides with the projective
  action on `P¹(ℝ)` via `x ↔ [x : 1]` and `∞ ↔ [1 : 0]`.
* `lebesgueP1` is the pushforward of Lebesgue measure `volume` on `ℝ` along `OnePoint.some`.
  Under stereographic parametrization `θ ↦ tan θ` from `(-π/2, π/2)` onto `ℝ`, the Jacobian
  `sec² θ` is smooth and strictly positive everywhere while `{∞}` is a singleton, so `lebesgueP1`
  has the exact same null sets (hence the exact same absolute continuity relation `≪`) as
  normalized arc-length Lebesgue measure on `P¹(ℝ)`.
* `main` states the affirmative answer to the question.
-/

namespace OMA.S_mo_300289

open MeasureTheory

/-- The special linear group `SL(2, ℝ)`. -/
abbrev SL2R : Type := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Real projective space `P¹(ℝ)`, parametrized as the one-point compactification `ℝ ∪ {∞}`. -/
abbrev P1R : Type := OnePoint ℝ

instance : MeasurableSpace SL2R := borel SL2R
instance : MeasurableSpace P1R := borel P1R

/-- Standard Lebesgue measure class on `P¹(ℝ) ≅ ℝ ∪ {∞}`: pushforward of Lebesgue measure on `ℝ`
(giving `{∞}` measure `0`; it has the exact same null sets as arc-length measure on `P¹(ℝ)`). -/
noncomputable def lebesgueP1 : Measure P1R :=
  Measure.map (OnePoint.some : ℝ → P1R) volume

/-- The Möbius action of `SL(2, ℝ)` on `P¹(ℝ) ≅ ℝ ∪ {∞}`. -/
noncomputable def mobiusAction (A : SL2R) (α : P1R) : P1R :=
  let a := A.1 0 0
  let b := A.1 0 1
  let c := A.1 1 0
  let d := A.1 1 1
  match α with
  | OnePoint.infty => if c = 0 then OnePoint.infty else OnePoint.some (a / c)
  | OnePoint.some x =>
      if c * x + d = 0 then OnePoint.infty else OnePoint.some ((a * x + b) / (c * x + d))

/-- The convolution `μ * δ_α`: law of `A · α` when `A` has law `μ`. -/
noncomputable def convDirac (μ : Measure SL2R) (α : P1R) : Measure P1R :=
  Measure.map (fun A => mobiusAction A α) μ

/-- The inverse law `μ̄`: law of `A⁻¹` when `A` has law `μ`. -/
noncomputable def invMeasure (μ : Measure SL2R) : Measure SL2R :=
  Measure.map Inv.inv μ

/-- `μ` is smoothing if `μ * δ_α` is absolutely continuous with respect to Lebesgue measure on
`P¹(ℝ)` for every `α ∈ P¹(ℝ)`. -/
def IsSmoothing (μ : Measure SL2R) : Prop :=
  ∀ α : P1R, convDirac μ α ≪ lebesgueP1

theorem main :
    ∀ (μ : Measure SL2R) [IsProbabilityMeasure μ],
      IsSmoothing μ → IsSmoothing (invMeasure μ) := by
  sorry

end OMA.S_mo_300289
