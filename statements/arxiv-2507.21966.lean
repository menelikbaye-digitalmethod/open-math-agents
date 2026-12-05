import Mathlib

/-!
# Dimensions of the closure and the interior of a subspace over a quadratic subfield

Source: https://arxiv.org/abs/2507.21966, Lemma 5.2 (Yifeng Huang, "Coh zeta functions for inert
quadratic orders")

Let l / k be a quadratic extension of fields, V a finite-dimensional l-vector space and W a
k-subspace of V. The l-closure of W is the l-span l W of W, and the l-interior of W is the largest
l-subspace of V contained in W. Lemma 5.2 says that
dim_l (closure of W) + dim_l (interior of W) = dim_k W.

Modelling notes. The paper works with k = F_q and l = F_{q^2}; its proof only uses that l has
degree 2 over k, so the lemma is stated here for an arbitrary field extension l / k of degree 2,
which contains the case of the paper. The k-structure on V is the one obtained from the l-structure
(expressed by the scalar tower hypothesis). The interior is defined as the supremum of all
l-subspaces contained in W, which is the largest such subspace. This is a proved lemma of the
paper, not an open question.
-/

namespace OMA.S_arxiv_2507_21966

/-- The `l`-closure of a `k`-subspace `W` of the `l`-vector space `V`: the `l`-span of `W`. -/
def closure (k l : Type*) {V : Type*} [Field k] [Field l] [AddCommGroup V] [Module l V]
    [Module k V] (W : Submodule k V) : Submodule l V :=
  Submodule.span l (W : Set V)

/-- The `l`-interior of a `k`-subspace `W` of the `l`-vector space `V`: the largest `l`-subspace
of `V` contained in `W`, defined as the supremum of all `l`-subspaces contained in `W`. -/
def interior (k l : Type*) {V : Type*} [Field k] [Field l] [AddCommGroup V] [Module l V]
    [Module k V] (W : Submodule k V) : Submodule l V :=
  sSup {U : Submodule l V | (U : Set V) ⊆ (W : Set V)}

theorem main : ∀ (k l V : Type*) [Field k] [Field l] [Algebra k l] [AddCommGroup V] [Module l V]
    [Module k V] [IsScalarTower k l V] [FiniteDimensional l V],
    Module.finrank k l = 2 → ∀ W : Submodule k V,
    Module.finrank l (closure k l W) + Module.finrank l (interior k l W) =
      Module.finrank k W := by
  sorry

end OMA.S_arxiv_2507_21966
