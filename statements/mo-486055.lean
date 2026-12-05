import Mathlib

/-!
# Borel measurable functions on a perfect measure space are Bochner measurable

Source: https://mathoverflow.net/questions/486055

Claim (as stated in the question): given a perfect measure space `(Ω, 𝓕, μ)`, a Banach
space `Y` and a function `f : Ω → Y`, if `f` is Borel measurable then `f` is Bochner
measurable. By the Pettis measurability theorem, for a Borel measurable `f` this means
that `f` is almost surely separably valued. Bochner measurability is formalized as
`AEStronglyMeasurable f μ`.

Formalization choices.
* `Y` is a real Banach space with its Borel σ-algebra.
* A measure `μ` is perfect if for every measurable `g : Ω → ℝ` and every set `A ⊆ ℝ`
  with `g ⁻¹' A` measurable, there is a Borel set `B ⊆ A` with
  `μ (g ⁻¹' A \ g ⁻¹' B) = 0`.
* No further hypotheses (for example finiteness or probability) are placed on `μ`.

Credit: @max-otc
-/
-- Credit: @max-otc

namespace OMA.S_mo_486055

open MeasureTheory

/-- A measure is perfect if every real-valued measurable image of a measurable set
is inner-approximated by Borel sets up to a null set. -/
def IsPerfect {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∀ g : Ω → ℝ, Measurable g → ∀ A : Set ℝ, MeasurableSet (g ⁻¹' A) →
    ∃ B : Set ℝ, MeasurableSet B ∧ B ⊆ A ∧ μ (g ⁻¹' A \ g ⁻¹' B) = 0

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsPerfect μ →
      ∀ (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
        [MeasurableSpace Y] [BorelSpace Y] (f : Ω → Y),
        Measurable f → AEStronglyMeasurable f μ := by
  sorry

end OMA.S_mo_486055
