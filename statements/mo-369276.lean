import Mathlib
/-! # Alfsen–Shultz: state space depends only on the Jordan structure
https://mathoverflow.net/questions/369276

Use the real-functional model of states (restriction to the self-adjoint part), with the topology of pointwise convergence. -/
namespace OMA.S_mo_369276
variable (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
def States := {f : selfAdjoint A → ℝ // IsLinearMap ℝ f ∧ f 1 = 1 ∧ ∀ x : selfAdjoint A, 0 ≤ (x : A) → 0 ≤ f x}
instance : TopologicalSpace (States A) := inferInstanceAs (TopologicalSpace (Subtype _))
def square (x : selfAdjoint A) : selfAdjoint A := ⟨x.val ^ 2, x.property.pow 2⟩
theorem main : ∀ (B : Type*) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (e : selfAdjoint A ≃ₗ[ℝ] selfAdjoint B), e 1 = 1 → (∀ x, e (square A x) = square B (e x)) → ∃ h : States B ≃ₜ States A, ∀ f x, (h f).val x = f.val (e x) := by sorry
end OMA.S_mo_369276
