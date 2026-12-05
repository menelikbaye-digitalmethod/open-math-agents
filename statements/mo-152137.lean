import Mathlib

/-!
# MathOverflow 152137: Modification of stochastic processes vs. generalized stochastic processes

Source: https://mathoverflow.net/questions/152137
Credit: @YevhenDiachenko0

The question asks whether there is a link (an equivalence?) between `Y` being a modification of
`X` (for every `t`, `P(X_t = Y_t) = 1`) and `X = Y` as generalized stochastic processes, i.e.
`P {ω | ∀ φ ∈ 𝒟, ⟨X, φ⟩ = ⟨Y, φ⟩} = 1` with `⟨X, φ⟩ = ∫ X_t φ(t) dt`.
Conventions: processes are real valued, indexed by `t ∈ ℝ^d` (modelled as `Fin d → ℝ` with
Lebesgue measure `volume`), on an arbitrary probability space `(Ω, P)`; as the asker requires for a
classical process to define a generalized one, they are jointly measurable in `(ω, t)` with locally
integrable paths. `𝒟` is the space of `C^∞` compactly supported real test functions.
The statement settles the question in three parts: (1) a modification is always equal to the process
as a generalized process; (2) the converse (hence the equivalence) fails in general; (3) the converse
does hold when all paths of `X` and `Y` are continuous.
-/

namespace OMA.S_mo_152137

open MeasureTheory

/-- `Y` is a modification of `X`: for every `t`, `P (X_t = Y_t) = 1`. -/
def IsModification {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X Y : Ω → (Fin d → ℝ) → ℝ) : Prop :=
  ∀ t : Fin d → ℝ, P {ω | X ω t = Y ω t} = 1

/-- The pairing `⟨X(ω), φ⟩ = ∫ X_t(ω) φ(t) dt` (Lebesgue measure on `ℝ^d`). -/
noncomputable def pairing {Ω : Type} {d : ℕ} (X : Ω → (Fin d → ℝ) → ℝ) (ω : Ω)
    (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  ∫ t, X ω t * φ t

/-- `X = Y` as generalized stochastic processes:
`P {ω | ∀ φ ∈ 𝒟(ℝ^d), ⟨X, φ⟩ = ⟨Y, φ⟩} = 1`, where `𝒟(ℝ^d)` is the space of smooth (`C^∞`)
compactly supported real test functions. -/
def GenEq {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (X Y : Ω → (Fin d → ℝ) → ℝ) : Prop :=
  P {ω | ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      pairing X ω φ = pairing Y ω φ} = 1

/-- A classical process that defines a generalized one: jointly measurable in `(ω, t)`,
with locally integrable paths. -/
def Admissible {Ω : Type} [MeasurableSpace Ω] {d : ℕ} (X : Ω → (Fin d → ℝ) → ℝ) : Prop :=
  Measurable (Function.uncurry X) ∧ ∀ ω, LocallyIntegrable (X ω)

theorem main :
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
        (X Y : Ω → (Fin d → ℝ) → ℝ), Admissible X → Admissible Y →
        IsModification P X Y → GenEq P X Y) ∧
    ¬ (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
        (X Y : Ω → (Fin d → ℝ) → ℝ), Admissible X → Admissible Y →
        GenEq P X Y → IsModification P X Y) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
        (X Y : Ω → (Fin d → ℝ) → ℝ), Admissible X → Admissible Y →
        (∀ ω, Continuous (X ω)) → (∀ ω, Continuous (Y ω)) →
        GenEq P X Y → IsModification P X Y) := by
  sorry

end OMA.S_mo_152137
