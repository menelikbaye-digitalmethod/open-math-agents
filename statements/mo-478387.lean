import Mathlib

/-!
# MathOverflow 478387: Surjectivity of kernel operator with kernel in $L^1(\nu \times \mu)$

Source: https://mathoverflow.net/questions/478387
Credit: @YevhenDiachenko0

The post takes two finite, non discrete measures `μ` (on `X`) and `ν` (on `Y`), a kernel `k` that is
integrable on the product, and the operator `T : L¹(ν) → L¹(μ)`, `(T g)(x) = ∫ g(y) k(x, y) ν(dy)`,
assumed bounded, and asks whether `T` can be surjective (for `L²` kernels it cannot, being compact).
We state the existence of such data with `T` surjective. Conventions: non discrete is taken in the
strongest sense, the measures are nonzero and atomless (`Atomless` below), so the witness also
serves weaker readings such as not finitely supported; `k : X × Y → ℝ` is integrable for
`μ.prod ν` (the post writes the product in the other order, integrability does not depend on it);
`T` is a continuous linear map between the `Lp ℝ 1` spaces which, for every `g`, agrees `μ`-almost
everywhere with the kernel formula, and the integrand `y ↦ g y * k (x, y)` is required to be
`ν`-integrable for `μ`-almost every `x`, so the Bochner integral in the formula is a true integral.
-/

namespace OMA.S_mo_478387

open MeasureTheory

/-- A measure is atomless: every measurable set of positive measure has a measurable subset of
strictly smaller positive measure. -/
def Atomless {X : Type} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ s, MeasurableSet s → 0 < μ s → ∃ t, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s

theorem main :
    ∃ (X Y : Type) (_ : MeasurableSpace X) (_ : MeasurableSpace Y)
      (μ : Measure X) (ν : Measure Y) (_ : IsFiniteMeasure μ) (_ : IsFiniteMeasure ν)
      (k : X × Y → ℝ),
      μ ≠ 0 ∧ ν ≠ 0 ∧ Atomless μ ∧ Atomless ν ∧ Integrable k (μ.prod ν) ∧
      ∃ T : Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ,
        (∀ g : Lp ℝ 1 ν, (∀ᵐ x ∂μ, Integrable (fun y => g y * k (x, y)) ν) ∧
            (T g : X → ℝ) =ᵐ[μ] fun x => ∫ y, g y * k (x, y) ∂ν) ∧
        Function.Surjective T := by
  sorry

end OMA.S_mo_478387
