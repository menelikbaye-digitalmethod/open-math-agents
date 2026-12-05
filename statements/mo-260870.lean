import Mathlib

/-!
# Do all topological manifolds admit locally flat embeddings into Rⁿ?

Source: https://mathoverflow.net/questions/260870 (Dmitri Pavlov, CC BY-SA 3.0).
Credit: @jeremyfo

The source: in his 1969 paper "Locally flat imbeddings of topological manifolds" Lees proved
that a closed oriented second countable topological manifold admits a locally flat embedding
into some `Rⁿ`. Does the same result hold if the manifold is not required to be closed or
oriented?

`main` states the positive answer: every second countable topological manifold admits a
locally flat embedding into some Euclidean space.

Reading choices, where the source leaves something implicit:
* A topological manifold of dimension `n` is a Hausdorff space locally homeomorphic to `ℝⁿ`
  (Mathlib's `ChartedSpace` over `ℝⁿ`), without boundary; second countability is kept from
  the result of Lees, as the question only drops "closed" and "oriented".
* An embedding `f : M → ℝᴺ` is locally flat when every point `f x` has an open neighbourhood
  `U` in `ℝᴺ` with a homeomorphism `U ≃ ℝᴺ` carrying `U ∩ f(M)` onto the coordinate subspace
  `ℝⁿ × 0` (the points whose coordinates of index `≥ n` vanish). This is the usual definition.

Status, from the comments under the source (not part of the statement): a comment says that
yes, this works too, pointing to results of Dancis; no answer was posted.

Not stated here: the second question of the source (whether there is a published reference).
-/

namespace OMA.S_mo_260870

universe u

/-- `f : M → ℝᴺ` is a locally flat embedding of the `n`-manifold `M`: a topological embedding
such that every point of the image has an open neighbourhood `U` in `ℝᴺ` and a homeomorphism
`h : U ≃ ℝᴺ` under which `U ∩ f(M)` corresponds to the subspace `ℝⁿ × 0`. -/
def IsLocallyFlatEmbedding (n N : ℕ) {M : Type u} [TopologicalSpace M]
    (f : M → EuclideanSpace ℝ (Fin N)) : Prop :=
  Topology.IsEmbedding f ∧
    ∀ x : M, ∃ (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin N)))
      (h : U ≃ₜ EuclideanSpace ℝ (Fin N)), f x ∈ U ∧
        ∀ y : U, (y : EuclideanSpace ℝ (Fin N)) ∈ Set.range f ↔
          ∀ i : Fin N, n ≤ i.val → h y i = 0

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
      ∃ (N : ℕ) (f : M → EuclideanSpace ℝ (Fin N)), IsLocallyFlatEmbedding n N f := by
  sorry

end OMA.S_mo_260870
