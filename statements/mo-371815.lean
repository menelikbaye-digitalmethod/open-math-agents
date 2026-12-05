import Mathlib

/-!
# Homotopical characterization of manifolds

Source: https://mathoverflow.net/questions/371815 (Nguyen, 2020-09-16; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a compact metrizable topological space of covering dimension $4$. Suppose that every
neighbourhood of each $x\in X$ contains a contractible open neighbourhood $U$ of $x$ for which
$U\setminus\{x\}$ is homotopy equivalent to $S^3$. “Is $X$ a manifold?”

Conventions: The given topology on $X$ is compact and metrizable in the sense of Mathlib's
`CompactSpace` and `TopologicalSpace.MetrizableSpace`. Covering dimension at most $n\in\mathbb N$
means every finite open cover has a finite open refinement of multiplicity at most $n+1$.
Dimension $4$ means at most $4$ and greater than $3$. Neighbourhoods belong to `nhds x` and may
be nonopen. Both $U$ and its puncture have their induced topologies. Contractibility uses
`ContractibleSpace`, and homotopy equivalence is the existence of a
`ContinuousMap.HomotopyEquiv` to the unit sphere in Euclidean $\mathbb R^4$. A manifold is a
topological manifold without boundary of some fixed dimension $n\in\mathbb N$, expressed by the
existence of a `ChartedSpace` modelled on Euclidean $\mathbb R^n$. The compact metrizable
hypotheses supply Hausdorffness and second countability.

Not stated here: The disjoint disks question and the comments about Bing's dogbone space and
ANR homology manifolds.
-/

namespace OMA.S_mo_371815

open scoped Topology

universe u

open scoped Classical in
/-- Every finite open cover has a finite open refinement with at most `n + 1` members
through any point. On compact spaces this is the usual covering dimension bound. -/
def coveringDimensionLE (X : Type u) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ cover : Finset (Set X),
    (∀ W ∈ cover, IsOpen W) →
      ((∀ x : X, ∃ W ∈ cover, x ∈ W) →
        ∃ refinement : Finset (Set X),
          (∀ U ∈ refinement, IsOpen U) ∧
          (∀ x : X, ∃ U ∈ refinement, x ∈ U) ∧
          (∀ U ∈ refinement, ∃ W ∈ cover, U ⊆ W) ∧
          (∀ x : X, (refinement.filter (fun U => x ∈ U)).card ≤ n + 1))

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X]
      [TopologicalSpace.MetrizableSpace X],
      (coveringDimensionLE X 4 ∧ ¬ coveringDimensionLE X 3) →
        ((∀ (x : X) (V : Set X),
            (V ∈ 𝓝 x →
              ∃ U : Set X,
                IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ContractibleSpace ↥U ∧
                  Nonempty (ContinuousMap.HomotopyEquiv
                    ↥(U \ {x}) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))) →
          (∃ n : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) X))) := by sorry

end OMA.S_mo_371815
