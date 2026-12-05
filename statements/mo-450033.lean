import Mathlib

/-!
# Infinite jets of point-stabilizing diffeomorphisms

Source: https://mathoverflow.net/questions/450033
Credit: @futurum-dev

Does the infinite jet group at a point coincide, via the jet map, with the group
of smooth diffeomorphisms fixing that point? In particular, the question asks
whether the intersection of the kernels of all finite-order jet maps is trivial.

`main` states the negative answer: a smooth diffeomorphism fixing a point need
not be the identity even if its derivatives in a chart agree with those of the
identity there in every order. The groups in the question use all smooth
diffeomorphisms, independently of the chosen (possibly indefinite) metric.
The counterexample lives on the ordinary Euclidean plane.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_450033

theorem main : ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (p : M) (f : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M M ∞), f p = p →
    (∀ n : ℕ, iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p f)
        (extChartAt 𝓘(ℝ, E) p p) =
      iteratedFDeriv ℝ n (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) p id)
        (extChartAt 𝓘(ℝ, E) p p)) →
    ∀ q : M, f q = q := by
  sorry

end OMA.S_mo_450033
