import Mathlib

/-!
# Compact neighborhood bases compute Haar topological entropy

Dikran Dikranjan, Anna Giordano Bruno, and Francesco G. Russo,
*Finiteness of topological entropy for locally compact abelian groups*,
Lemma 2.1.
https://arxiv.org/abs/1905.09516

For a continuous endomorphism, local entropy from Haar volumes decreases
as the compact neighborhood grows, in particular for compact open
subgroups. The supremum of local entropies over any compact neighborhood
basis of the identity is the full topological entropy.
-/

namespace OMA.S_arxiv_1905_09516

open Filter MeasureTheory
open scoped Topology

def CompactNeighborhoods (G : Type*) [One G] [TopologicalSpace G] :=
  {U : Set G // IsCompact U ∧ U ∈ 𝓝 (1 : G)}

def cotrajectory {G : Type*} (φ : G → G) (U : Set G) (n : ℕ) : Set G :=
  ⋂ i ∈ Finset.range (n + 1), (φ^[i]) ⁻¹' U

noncomputable def localEntropy {G : Type*} [MeasurableSpace G] (μ : Measure G) (φ : G → G)
    (U : Set G) : EReal :=
  limsup (fun n : ℕ => ((-Real.log (μ.real (cotrajectory φ U n)) / (n + 1 : ℝ)) : EReal))
    atTop

theorem main : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] (φ : G →* G), Continuous φ →
    (∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val) ∧
    (∀ B : Set (CompactNeighborhoods G),
      (∀ U : CompactNeighborhoods G, ∃ V ∈ B, V.val ⊆ U.val) →
      (⨆ U : CompactNeighborhoods G, localEntropy μ φ U.val) =
        ⨆ V : B, localEntropy μ φ V.val.val) := by
  sorry

end OMA.S_arxiv_1905_09516
