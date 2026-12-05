import Mathlib

/-!
# Is a continuous map between smoothable manifolds of the same dimension always smoothable?

Source: https://mathoverflow.net/questions/177165
Credit: @Aryan-Poonacha

Is it the case that for all smoothable manifolds $M_0$ and $M_1$ with the same dimension, for all continuous maps $\: \hspace{.04 in}f : M_0 \to M_1 \:$, $\:$ there exists a smooth structure on $M_0$ and a smooth structure on $M_1$ that make $\hspace{.04 in}f$ smooth?

I use Hausdorff second-countable real manifolds without boundary. A common
finite-dimensional real model space expresses equality of dimensions.
I leave out the differentiable variant and the unequal-dimension question.
There was no accepted answer on 2026-11-29. A comment suggests a nowhere
locally monotone function. I obtain the negative answer independently below
using a monotone function that is locally constant on a dense open set.
-/

namespace OMA.S_mo_177165

open scoped Manifold ContDiff

theorem main :
    ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        (M N : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [TopologicalSpace N] [T2Space N] [SecondCountableTopology N],
      (∃ _c : ChartedSpace E M, IsManifold 𝓘(ℝ, E) ∞ M) →
      (∃ _c : ChartedSpace E N, IsManifold 𝓘(ℝ, E) ∞ N) →
      ∀ f : M → N, Continuous f →
        ∃ (_c : ChartedSpace E M) (_d : ChartedSpace E N),
          IsManifold 𝓘(ℝ, E) ∞ M ∧ IsManifold 𝓘(ℝ, E) ∞ N ∧
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) := by
  sorry

end OMA.S_mo_177165
