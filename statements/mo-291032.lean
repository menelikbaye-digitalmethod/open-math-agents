import Mathlib

/-! # What is a Hilbertian stack?
Source: https://mathoverflow.net/questions/291032 -/

namespace OMA.S_mo_291032
open MeasureTheory

/-- A measurable field of separable complex Hilbert spaces in the ambient-space
model: the fiber at `x` is the range of the orthogonal projection `P x`.
Measurability is tested on constant vectors. Sections are realized as ambient-valued
functions fixed fiberwise by `P`. -/
structure HilbertianField (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace H] where
  P : X → H →L[ℂ] H
  idempotent : ∀ x v, P x (P x v) = P x v
  symmetric : ∀ x v w, inner ℂ (P x v) w = inner ℂ v (P x w)
  measurable_apply : ∀ v, Measurable fun x => P x v

/-- The direct integral consists of the square-integrable measurable sections,
identified almost everywhere. In the ambient `L²` realization it is a closed
linear subspace, hence itself a Hilbert space with the integrated inner product. -/
theorem main :
    ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X)
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
      (F : HilbertianField X H),
    ∃ S : Submodule ℂ (Lp H 2 μ), IsClosed (S : Set (Lp H 2 μ)) ∧
      (∀ f : Lp H 2 μ, f ∈ S ↔ ∀ᵐ x ∂μ, F.P x (f x) = f x) ∧
      (∀ f g : S, inner ℂ f g = ∫ x, inner ℂ ((f : Lp H 2 μ) x) ((g : Lp H 2 μ) x) ∂μ) := by sorry

end OMA.S_mo_291032
