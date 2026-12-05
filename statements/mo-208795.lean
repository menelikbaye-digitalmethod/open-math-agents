import Mathlib

namespace OMA.S_mo_208795

open Set
open scoped unitInterval

/-- The real space of continuously differentiable functions on the closed unit
interval, with its norm inherited from the space of continuous functions. -/
def cOne : Submodule ℝ C(I, ℝ) where
  carrier := {f | ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc 0 1) ∧ ∀ x : I, g x = f x}
  zero_mem' := ⟨0, contDiffOn_const, fun _ => rfl⟩
  add_mem' := by
    rintro f h ⟨g, hg, eg⟩ ⟨k, hk, ek⟩
    exact ⟨g + k, hg.add hk, fun x => congrArg₂ (· + ·) (eg x) (ek x)⟩
  smul_mem' := by
    rintro a f ⟨g, hg, eg⟩
    exact ⟨a • g, hg.const_smul a, fun x => congrArg (a • ·) (eg x)⟩

/-- The proposed example answers Q1. The second conjunct gives a general
obstruction to sigma-compactness using a continuous linear map from a Banach space. -/
theorem main :
    (TopologicalSpace.SeparableSpace cOne ∧
    (∃ A : ℕ → Set cOne, (∀ n, IsClosed (A n) ∧ TotallyBounded (A n)) ∧
      ⋃ n, A n = univ) ∧
    ¬ SigmaCompactSpace cOne) ∧
    (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] (V : Submodule ℝ F) (T : E →L[ℝ] F),
      (∀ x, T x ∈ V) → (∃ y ∈ closure (T '' Metric.closedBall 0 1), y ∉ V) →
        ¬ SigmaCompactSpace V) := by
  sorry

end OMA.S_mo_208795
