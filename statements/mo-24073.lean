import Mathlib

namespace OMA.S_mo_24073

open Set Filter Topology MeasureTheory

/-- The norm before passing to the weak topology. -/
noncomputable def originalNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : WeakSpace ℝ E) : ℝ := ‖(toWeakSpace ℝ E).symm x‖

/-- Each point has a relatively weak neighborhood on which the norm is bounded. -/
def LocallyNormBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Y : Set (WeakSpace ℝ E)) : Prop :=
  ∀ y : Y, ∃ R : ℝ, ∀ᶠ z : Y in 𝓝 y, originalNorm z.val ≤ R

/-- Sequential lower semicontinuity expressed by sequential closedness of all sublevels. -/
def SeqLSC {X : Type*} [TopologicalSpace X] (F : X → ℝ) : Prop :=
  ∀ a : ℝ, IsSeqClosed {x | F x ≤ a}

/-- The Sobolev application uses the isometric first-jet map J(u) = (u, Du)
into L², with the Euclidean norm on the combined value and gradient. -/
noncomputable def integralEnergy {E V Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace Ω]
    (μ : Measure Ω) (J : E →ₗᵢ[ℝ] Lp V 2 μ) (Y : Set (WeakSpace ℝ E))
    (f : Ω → V → ℝ) (u : Y) : ℝ :=
  ∫ x, f x (J ((toWeakSpace ℝ E).symm u.val) x) ∂μ

/-- A relative weak metrizability criterion, a criterion for upgrading sequential
lower semicontinuity, and its integral-functional consequence under quadratic growth.
The domain Y may be the whole space or an arbitrary subset. -/
theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] (Y : Set (WeakSpace ℝ E)),
    (TopologicalSpace.MetrizableSpace Y ↔ LocallyNormBounded Y) ∧
    (∀ F : Y → ℝ, (LocallyNormBounded Y ∨
        ∀ a : ℝ, ∃ R : ℝ, ∀ u : Y, F u ≤ a → originalNorm u.val ≤ R) →
      (LowerSemicontinuous F ↔ SeqLSC F)) ∧
    (∀ (Ω V : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
        [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (J : E →ₗᵢ[ℝ] Lp V 2 μ) (f : Ω → V → ℝ),
      (∀ u : Y, Integrable (fun x ↦ f x (J ((toWeakSpace ℝ E).symm u.val) x)) μ) →
      (∃ c b : ℝ, 0 < c ∧ ∀ᵐ x ∂μ, ∀ v : V, c * ‖v‖ ^ 2 - b ≤ f x v) →
      (LowerSemicontinuous (integralEnergy μ J Y f) ↔ SeqLSC (integralEnergy μ J Y f))) := by sorry

end OMA.S_mo_24073
