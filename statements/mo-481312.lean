import Mathlib

/-!
# Generic points of an invariant measure of a minimal system: `F_σ` but not `G_δ`

Source: https://mathoverflow.net/questions/481312

Question: a topological dynamical system is a compact metric space `X` with a continuous map
`T : X → X`; it is minimal when `X` is the only nonempty closed set `A ⊆ X` with `T(A) ⊆ A`. For a
`T`-invariant Borel probability measure `μ`, a point `x` is generic for `μ` when
`(1/N) ∑_{n<N} f(Tⁿx) → ∫ f dμ` for every continuous `f : X → ℝ`. The set `Gen(μ)` of generic
points is always `F_σδ`. Minimal systems are known in which `Gen(μ)` is `Π⁰₃`-complete, or is
`Δ⁰₃` but neither `G_δ` nor `F_σ`; if `Gen(μ)` is `G_δ`, then `Gen(μ) = X`. There is also a
transitive (not minimal) system with an invariant measure whose `Gen(μ)` is `F_σ` but not `G_δ`.
Is there a minimal system with an invariant measure `μ` such that `Gen(μ)` is `F_σ` but not
`G_δ`? `main` states that there is.

Conventions:
* `X` is a compact metric space with its Borel σ-algebra, `T` is continuous, and invariance of `μ`
  is `T_* μ = μ` (`Measure.map T μ = μ`).
* `F_σ` means a countable union of closed sets; `G_δ` is Mathlib's `IsGδ` (a countable
  intersection of open sets).
* `X` is taken in `Type`; every compact metric space has an isometric copy there.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_481312

open MeasureTheory Filter Topology

/-- The system `(X, T)` is minimal: `X` is the only nonempty closed set `A` with `T(A) ⊆ A`. -/
def IsMinimalSystem {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ A : Set X, IsClosed A → A.Nonempty → T '' A ⊆ A → A = Set.univ

/-- The set `Gen(μ)` of points generic for `μ`: for every continuous `f : X → ℝ`, the averages
`(1/N) ∑_{n<N} f(Tⁿx)` converge to `∫ f dμ`. -/
def genericPoints {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (T : X → X)
    (μ : Measure X) : Set X :=
  {x | ∀ f : C(X, ℝ),
    Tendsto (fun N : ℕ => birkhoffAverage ℝ T (fun y => f y) N x) atTop (𝓝 (∫ y, f y ∂μ))}

/-- `s` is an `F_σ` set: a countable union of closed sets. -/
def IsFSigma {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

theorem main :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X → X) (μ : Measure X), Continuous T ∧ IsMinimalSystem T ∧
        IsProbabilityMeasure μ ∧ μ.map T = μ ∧ IsFSigma (genericPoints T μ) ∧
          ¬ IsGδ (genericPoints T μ) := by
  sorry

end OMA.S_mo_481312
