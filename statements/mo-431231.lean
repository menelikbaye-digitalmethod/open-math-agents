import Mathlib

/-!
# Monotonicity of H^1([0, T], L^2(Ω)) functions with positive derivative

Source: https://mathoverflow.net/questions/431231

Let `Ω ⊆ ℝ^N` be a bounded open domain (the result requires no smoothness of
`∂Ω`) and `T > 0`. Suppose `z : [0, T] → L^2(Ω)` lies in the Bochner-Sobolev
space `H^1([0, T], L^2(Ω))` (represented by its continuous version on `[0, T]`
with square-integrable weak derivative `z' : [0, T] → L^2(Ω)`). If for every
`t ∈ [0, T]` we have `z'(t)(x) > 0` for almost every `x ∈ Ω`, does it follow
that `z(t₁)(x) > z(t₂)(x)` for almost every `x ∈ Ω` whenever `0 ≤ t₂ < t₁ ≤ T`?
-/

namespace OMA.S_mo_431231

open MeasureTheory

open scoped ContDiff

/-- `HasH1Deriv T z z'` states that `z : ℝ → X` is continuous on `[0, T]` and
admits `z' ∈ L^2([0, T], X)` as its weak derivative on `(0, T)`, corresponding
to membership of the continuous representative `z ∈ H^1([0, T], X)`. -/
def HasH1Deriv (T : ℝ) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (z z' : ℝ → X) : Prop :=
  ContinuousOn z (Set.Icc 0 T) ∧
  MemLp z' 2 (volume.restrict (Set.Icc 0 T)) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioo 0 T →
    (∫ t in Set.Ioo 0 T, deriv φ t • z t) = -(∫ t in Set.Ioo 0 T, φ t • z' t)

/-- If `z ∈ H^1([0, T], L^2(Ω))` on a bounded open domain `Ω ⊆ ℝ^N` satisfies
`z'(t)(x) > 0` a.e. on `Ω` for every `t ∈ [0, T]`, then `z(t₂)(x) < z(t₁)(x)`
a.e. on `Ω` for all `0 ≤ t₂ < t₁ ≤ T`. -/
theorem main :
    ∀ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))),
      IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (T : ℝ), 0 < T →
      ∀ (z z' : ℝ → Lp ℝ 2 (volume.restrict Ω)),
        HasH1Deriv T z z' →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ x ∂(volume.restrict Ω), 0 < z' t x) →
        ∀ t₁ t₂ : ℝ, t₂ ∈ Set.Icc 0 T → t₁ ∈ Set.Icc 0 T → t₂ < t₁ →
          ∀ᵐ x ∂(volume.restrict Ω), z t₂ x < z t₁ x := by
  sorry

end OMA.S_mo_431231
