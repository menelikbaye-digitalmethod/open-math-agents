import Mathlib

/-! # Question about the characteristics of semimartingales
https://mathoverflow.net/questions/203524

The proof needs only the normalization at zero of the first characteristic.
We generalize over the class of eligible laws (in particular it may be the
canonical martingale laws) and over drift versions satisfying that normalization.
-/
namespace OMA.S_mo_203524
open MeasureTheory Filter Set
abbrev Time := Set.Icc (0 : ℝ) 1
abbrev Path := {x : Time → ℝ // (∀ t, ContinuousWithinAt x (Ici t) t) ∧
  ∀ t, ∃ l : ℝ, Tendsto x (nhdsWithin t (Iio t)) (nhds l)}
instance pathMeas : MeasurableSpace Path := ⨆ t : Time, MeasurableSpace.comap (fun x : Path => x.val t) inferInstance
abbrev Law := ProbabilityMeasure Path

theorem main : ∀ (τ : TopologicalSpace Law) (M : Set Law)
    (B : Law → Time → Path → ℝ) (ε : ℝ), 0 < ε →
    (∀ P ∈ M, ∀ᵐ x ∂(P : Measure Path), B P 0 x = 0) →
    @IsClosed Law τ {P ∈ M | ∀ᵐ x ∂(P : Measure Path), ∀ t, ε ≤ B P t x} := by sorry
end OMA.S_mo_203524
