import Mathlib

/-!
# MathOverflow 248720

Source: https://mathoverflow.net/questions/248720

Let `G` be a Lie group acting smoothly and freely on a smooth manifold `M`.
If the quotient space `M/G` is a topological manifold, is
`dim(M/G) = dim M - dim G`?

A finite-dimensional smooth real manifold is formalized as a Hausdorff
second-countable `C^∞` manifold modeled on Euclidean space `ℝ^n`. A Lie group
is a group with a compatible smooth manifold structure. The action is smooth
in the usual sense that `G × M → M` is `C^∞`, and free means that the only
group element fixing any point is the identity. The quotient is the orbit
space with the quotient topology, and is a topological manifold if it is
Hausdorff, second-countable, and charted on some Euclidean space `ℝ^q`.
-/

open scoped Manifold ContDiff
open MulAction

namespace OMA.S_mo_248720

theorem main :
    ∀ (g m q : ℕ) (G M : Type)
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace (EuclideanSpace ℝ (Fin g)) G] [IsManifold (𝓡 g) ∞ G]
      [LieGroup (𝓡 g) ∞ G]
      [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
      [MulAction G M] [ContMDiffSMul (𝓡 g) (𝓡 m) ∞ G M],
      (∀ (γ : G) (x : M), γ • x = x → γ = 1) →
      T2Space (orbitRel.Quotient G M) →
      SecondCountableTopology (orbitRel.Quotient G M) →
      ChartedSpace (EuclideanSpace ℝ (Fin q)) (orbitRel.Quotient G M) →
      q + g = m := by
  sorry

end OMA.S_mo_248720
