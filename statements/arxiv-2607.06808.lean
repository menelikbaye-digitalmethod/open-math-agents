import Mathlib.Data.Set.Card
import Mathlib.Order.OrderIsoNat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Choose
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sequences

/-!
# Obstruction to the two-disjoint-copies property

Tomasz Kania and Jerzy Kąkol, *Talagrand compacta, 2DCP, and pointwise quotients*,
Corollary 6.3, the implication from the two preceding properties of the compactum.
https://arxiv.org/abs/2607.06808

A compact Hausdorff space with no nontrivial convergent sequence and no disjoint
homeomorphic non-metrisable closed subspaces cannot have 2DCP. The two hypotheses
are the conclusions established for the paper’s Talagrand compactum.
-/

namespace OMA.S_arxiv_2607_06808

open Filter Set TopologicalSpace
open scoped Topology

def HasTwoDisjointCopies (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ K : ℕ → Set X, (∀ n, (K n).Nonempty ∧ IsCompact (K n)) ∧
    ∀ n, ∃ A B : Set X, A ⊆ K n ∧ B ⊆ K n ∧ Disjoint A B ∧
      Nonempty (K (n + 1) ≃ₜ A) ∧ Nonempty (K (n + 1) ≃ₜ B)

theorem main : ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    (∀ (u : ℕ → X) (x : X), Function.Injective u → ¬ Tendsto u atTop (𝓝 x)) →
    (∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ¬ MetrizableSpace A → ¬ MetrizableSpace B → IsEmpty (A ≃ₜ B)) →
    ¬ HasTwoDisjointCopies X := by
  sorry

end OMA.S_arxiv_2607_06808
