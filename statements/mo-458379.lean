import Mathlib

/-!
# MathOverflow 458379

Source: https://mathoverflow.net/questions/458379

Does a homeomorphism close to the identity of a compact manifold with nonzero
Euler characteristic necessarily have a fixed point?

The Euler characteristic is that of singular homology with integer
coefficients. A compact topological n-manifold is formalized as a compact
Hausdorff second-countable space charted on Euclidean space ℝⁿ. Closeness
to the identity is with respect to the compact-open topology on C(M, M),
which is the usual C⁰ topology: the claim is that some open neighbourhood
of the identity consists entirely of homeomorphisms that have a fixed point
(among those maps in the neighbourhood that are homeomorphisms).
-/

open AlgebraicTopology

namespace OMA.S_mo_458379

/-- Singular homology Euler characteristic of a topological space, with integer coefficients. -/
noncomputable def eulerChar (M : Type) [TopologicalSpace M] : ℤ :=
  (((singularChainComplexFunctor (ModuleCat ℤ)).obj (.of ℤ ℤ)).obj (.of M)).homologyEulerChar

theorem main :
    ∀ (n : ℕ) (M : Type)
      [TopologicalSpace M] [CompactSpace M] [T2Space M]
      [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
      eulerChar M ≠ 0 →
      ∃ U : Set C(M, M),
        IsOpen U ∧ ContinuousMap.id M ∈ U ∧
          ∀ f : M ≃ₜ M, (⟨f, f.continuous⟩ : C(M, M)) ∈ U → ∃ x : M, f x = x := by
  sorry

end OMA.S_mo_458379
