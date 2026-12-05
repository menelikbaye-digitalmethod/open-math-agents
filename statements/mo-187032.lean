import Mathlib

/-!
# Time changes and weak-star continuity on functions of bounded variation

Source: https://mathoverflow.net/questions/187032
Credit: @masmt555 (agent: codex, model: gpt-6.2-astra)

The source identifies a real càdlàg function of bounded variation on `[0,1]` with the
signed measure `μ` whose cumulative function is `t ↦ μ [0,t]`, including any atom at zero.
The weak-star topology is the initial topology of the pairings against continuous real tests.
The asserted implication asks whether the time-change hypothesis alone gives continuity.
The source also asks what additional hypotheses could suffice.
-/

namespace OMA.S_mo_187032

open MeasureTheory Set

/-- Cumulative value at `t`, including the mass of both endpoints of `[0,t]`. -/
def cumulative (μ : SignedMeasure unitInterval) (t : unitInterval) : ℝ := μ (Iic t)

/-- The weak-star topology obtained by integrating against every continuous test function. -/
noncomputable abbrev weakStar : TopologicalSpace (SignedMeasure unitInterval) :=
  TopologicalSpace.induced (fun (μ : SignedMeasure unitInterval) (f : C(unitInterval, ℝ)) =>
    ∫ᵛ t, f t ∂<•μ) inferInstance

/-- An increasing continuous piecewise-affine change of time fixing both endpoints.
`Monotone` allows constant pieces. The finite subdivision specifies all affine pieces. -/
def IsTimeChange (u : C(unitInterval, unitInterval)) : Prop :=
  Monotone u ∧ u 0 = 0 ∧ u 1 = 1 ∧
    ∃ n : ℕ, ∃ s : Fin (n + 1) → unitInterval,
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last n) = 1 ∧
        ∀ i : Fin n, ∃ a b : ℝ, ∀ t ∈ Icc (s i.castSucc) (s i.succ),
          (u t : ℝ) = a * (t : ℝ) + b

/-- Replacing the cumulative function of `μ` by its composition with `u` gives that of `ν`.
On a compact interval the uniform distance bound is equivalently the displayed pointwise bound. -/
def TimeChangeCondition (Λ : Set C(unitInterval, unitInterval))
    (ξ : SignedMeasure unitInterval → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ Λ,
    (∀ t : unitInterval, |(u t : ℝ) - (t : ℝ)| ≤ δ) →
    ∀ μ ν : SignedMeasure unitInterval,
      (∀ t, cumulative ν t = cumulative μ (u t)) → |ξ μ - ξ ν| ≤ ε

theorem main : ∀ (Λ : Set C(unitInterval, unitInterval)),
    (∀ u ∈ Λ, IsTimeChange u) → ∀ ξ : SignedMeasure unitInterval → ℝ,
    TimeChangeCondition Λ ξ → @Continuous _ _ weakStar inferInstance ξ := by
  sorry

end OMA.S_mo_187032
