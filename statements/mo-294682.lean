import Mathlib

/-!
# Properness of the squared fibre norm over a compact base

Source: https://mathoverflow.net/questions/294682

The squared norm is proper on every closed subset of a finite-dimensional vector
bundle with a continuous fibre inner product over a compact Hausdorff base.
A Hermitian metric on the dual complex line gives such a real inner product.
A Zariski-closed subset is closed in the analytic topology, so the theorem
applies to the subset in the question, including for a nonstandard fibre metric.
-/

open Bundle

namespace OMA.S_mo_294682

theorem main : ∀ (B F : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : B → Type) [TopologicalSpace (TotalSpace F E)] [∀ b, NormedAddCommGroup (E b)]
    [∀ b, InnerProductSpace ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    [IsContinuousRiemannianBundle F E] (S : Set (TotalSpace F E)), IsClosed S →
    IsProperMap (fun z : S => ‖z.1.2‖ ^ 2) := by
  sorry

end OMA.S_mo_294682
