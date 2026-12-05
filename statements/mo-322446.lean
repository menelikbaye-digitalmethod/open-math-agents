import Mathlib

namespace OMA.S_mo_322446

/-- Let Φ be the real flow exp(tX) of the vector field. Its pullback action has
an entire extension on a dense complex linear domain of continuous functions.
Evaluation at z = it defines exp(itX) on that same domain for every real t.
The construction applies to every continuous flow on a compact space. -/
theorem main : ∀ (M : Type*) [TopologicalSpace M] [CompactSpace M] (Φ : Flow ℝ M),
    ∃ D : Submodule ℂ C(M, ℂ), Dense (D : Set C(M, ℂ)) ∧
      ∃ U : ℂ → D →ₗ[ℂ] D,
        (∀ f : D, U 0 f = f) ∧
        (∀ (z w : ℂ) (f : D), U (z + w) f = U z (U w f)) ∧
        (∀ f : D, Differentiable ℂ (fun z ↦ (U z f : C(M, ℂ)))) ∧
        (∀ (t : ℝ) (f : D) (x : M), (U (t : ℂ) f : C(M, ℂ)) x = (f : C(M, ℂ)) (Φ t x)) := by
  sorry

end OMA.S_mo_322446
