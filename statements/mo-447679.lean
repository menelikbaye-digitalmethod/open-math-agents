import Mathlib

/-!
# MathOverflow 447679

Source: https://mathoverflow.net/questions/447679

If `K` is a compact convex set in a locally convex topological vector
space, is there a Choquet simplex `Δ` and a continuous affine map
`f : Δ → K` sending the extreme points of `Δ` homeomorphically to the
extreme points of `K`?
-/

open MeasureTheory Set

namespace OMA.S_mo_447679

/-- `x` is the barycenter of `μ` in the weak sense: every continuous
linear functional recovers `φ x` as the integral of `φ` against `μ`. -/
def HasBarycenter {E : Type}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [MeasurableSpace E]
    (μ : Measure E) (x : E) : Prop :=
  ∀ (φ : StrongDual ℝ E),
    Integrable (fun y => φ y) μ ∧ ∫ y, φ y ∂μ = φ x

/-- A Borel probability measure is supported on the extreme points of `K`
in the sense that it is concentrated on every closed set containing them. -/
def IsSupportedOnExtreme {E : Type}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [SMul ℝ E]
    [MeasurableSpace E] (μ : Measure E) (K : Set E) : Prop :=
  ∀ (C : Set E), IsClosed C → K.extremePoints ℝ ⊆ C → μ C = 1

/-- A compact convex set is a Choquet simplex if every point is the
barycenter of a unique probability measure supported on the extreme points. -/
def IsChoquetSimplex {E : Type}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] [MeasurableSpace E]
    (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧
    ∀ x ∈ K, ∃! μ : Measure E,
      IsProbabilityMeasure μ ∧
      HasBarycenter μ x ∧
      IsSupportedOnExtreme μ K

theorem main :
    ∀ (E : Type)
      [AddCommGroup E] [Module ℝ E]
      [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
      [T2Space E] [LocallyConvexSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E]
      (K : Set E),
      IsCompact K →
      Convex ℝ K →
      ∃ (F : Type)
        (_ : AddCommGroup F) (_ : Module ℝ F)
        (_ : TopologicalSpace F) (_ : IsTopologicalAddGroup F)
        (_ : ContinuousSMul ℝ F) (_ : T2Space F)
        (_ : LocallyConvexSpace ℝ F)
        (_ : MeasurableSpace F) (_ : BorelSpace F)
        (Δ : Set F) (_ : IsChoquetSimplex Δ)
        (f : F →ᴬ[ℝ] E),
        MapsTo f Δ K ∧
          Nonempty
            { e : Δ.extremePoints ℝ ≃ₜ K.extremePoints ℝ //
              ∀ x : Δ.extremePoints ℝ, f x.1 = (e x).1 } := by
  sorry

end OMA.S_mo_447679
