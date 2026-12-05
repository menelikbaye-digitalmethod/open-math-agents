import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Norm density of evaluations on weak-star continuous bilinear forms

Source: kiliroy, https://mathoverflow.net/questions/479774 (CC BY-SA 4.0).
Use the concrete two-space question. The space M is the span of the continuous restrictions to the product of the two weak-star dual balls. These restrictions already form a linear subspace. Its norm is the supremum norm inherited from C(K).
-/

namespace OMA.S_mo_479774

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Ball (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  {v : WeakDual ℝ V // ‖WeakDual.toStrongDual v‖ ≤ 1}

abbrev K := Ball E × Ball F

noncomputable def forms : Submodule ℝ C(K E F, ℝ) :=
  Submodule.span ℝ {f | ∃ B : WeakDual ℝ E →ₗ[ℝ] WeakDual ℝ F →ₗ[ℝ] ℝ,
    ∀ z : K E F, f z = B z.1.val z.2.val}

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F],
    ∀ φ : forms E F →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ n : ℕ, ∃ z : Fin n → K E F, ∃ c : Fin n → ℝ,
      ∀ f : forms E F, (∀ w : K E F, |f.val w| ≤ 1) →
        |φ f - ∑ i, c i * f.val (z i)| < ε := by
  sorry

end OMA.S_mo_479774
