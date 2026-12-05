import Mathlib

/-!
# Are two homotopic principal bundles isomorphic?

Source: https://mathoverflow.net/questions/459722 (Zhiqiang, 4 December 2023)
Credit: @sobrien032

Question: “Can we prove that $E_1 \to B$ and $E_2 \to B$ are bundle-isomorphic?”

`main` states the affirmative answer with both homotopy hypotheses from the question.

* Both total spaces are simply connected, Hausdorff, second-countable topological manifolds.
  As usual for manifolds without a boundary qualifier, their local models are full real Euclidean
  spaces, in arbitrary finite dimensions. No differentiability of the total spaces is needed.
* The structure group is a compact real Lie group, with a smooth manifold structure and smooth
  group operations. The base has an arbitrary topology.
* The right action of `G` is a continuous left action of `Gᵐᵒᵖ`. Each continuous projection
  is invariant under the action and has equivariant local trivializations by `U × G` covering
  the entire base. Equivariance is stated on the inverse chart and uses right multiplication
  in the group coordinate. The bundles and their isomorphism are topological.
* The base map is continuous and is the one covered by the equivariant map. Mathlib's
  `ContinuousMap.Homotopic` expresses both ordinary homotopies. In (a) the homeomorphism
  is a homeomorphism of total spaces, and neither it nor the homotopy is required to be
  equivariant or fiber-preserving.
* An isomorphism is an equivariant homeomorphism over the identity of the common base.
  All mathematical hypotheses and the requested conclusion are stated.
-/

namespace OMA.S_mo_459722

open scoped Manifold ContDiff

/-- An inverse bundle chart intertwines right multiplication and the right action. -/
def IsEquivariantTrivialization {G B E : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace B] [TopologicalSpace E] [MulAction Gᵐᵒᵖ E]
    {p : C(E, B)} (t : Bundle.Trivialization G p) : Prop :=
  ∀ b ∈ t.baseSet, ∀ u g : G,
    MulOpposite.op g • t.invFun (b, u) = t.invFun (b, u * g)

/-- Equivariant local products for a principal right bundle with a continuous projection. -/
structure PrincipalBundle (G : Type*) {B E : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace B] [TopologicalSpace E] [MulAction Gᵐᵒᵖ E] (p : C(E, B)) : Prop where
  smul_proj : ∀ (g : Gᵐᵒᵖ) (e : E), p (g • e) = p e
  chart : ∀ b : B, ∃ t : Bundle.Trivialization G p,
    b ∈ t.baseSet ∧ IsEquivariantTrivialization t

/-- A base homotopy to the identity under the stated assumptions implies a bundle isomorphism. -/
theorem main :
    ∀ (G B E₁ E₂ : Type*) (d n₁ n₂ : ℕ)
      [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
      [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
      [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ G]
      [TopologicalSpace B]
      [TopologicalSpace E₁] [T2Space E₁] [SecondCountableTopology E₁]
      [ChartedSpace (EuclideanSpace ℝ (Fin n₁)) E₁] [SimplyConnectedSpace E₁]
      [TopologicalSpace E₂] [T2Space E₂] [SecondCountableTopology E₂]
      [ChartedSpace (EuclideanSpace ℝ (Fin n₂)) E₂] [SimplyConnectedSpace E₂]
      [MulAction Gᵐᵒᵖ E₁] [ContinuousSMul Gᵐᵒᵖ E₁]
      [MulAction Gᵐᵒᵖ E₂] [ContinuousSMul Gᵐᵒᵖ E₂]
      (p₁ : C(E₁, B)) (p₂ : C(E₂, B)),
      PrincipalBundle G p₁ → PrincipalBundle G p₂ →
      ∀ (h : C(E₁, E₂)) (f : C(B, B)),
        (∀ (g : Gᵐᵒᵖ) (x : E₁), h (g • x) = g • h x) →
        (∀ x : E₁, p₂ (h x) = f (p₁ x)) →
        (∃ e : E₁ ≃ₜ E₂, h.Homotopic ⟨e, e.continuous⟩) →
        f.Homotopic (ContinuousMap.id B) →
        ∃ e : E₁ ≃ₜ E₂, (∀ x : E₁, p₂ (e x) = p₁ x) ∧
          (∀ (g : Gᵐᵒᵖ) (x : E₁), e (g • x) = g • e x) := by
  sorry

end OMA.S_mo_459722
