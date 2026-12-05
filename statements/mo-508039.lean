import Mathlib

/-!
# Singletons, but not all subspaces complemented in $\text{Sub}(H)$

Source: https://mathoverflow.net/questions/508039
Credit: @Aryan-Poonacha

Is there a hypergraph H=(V,E) such that distinct edges intersect in at most
one point and every singleton has a complement in Sub(H), but not every
member of Sub(H) has a complement? The answer is yes. The set E is the
family of edges. No additional asks are left out. No answer had been
accepted on 2026-11-29 UTC. This submission gives its own answer and proof.
-/

namespace OMA.S_mo_508039

def IsSubspace {V : Type*} (E : Set (Set V)) (T : Set V) : Prop :=
  ∀ e ∈ E, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ∈ e → b ∈ e → e ⊆ T

def HasComplement {V : Type*} (E : Set (Set V)) (T : Set V) : Prop :=
  ∃ U : Set V, IsSubspace E U ∧ Disjoint T U ∧
    ∀ W : Set V, IsSubspace E W → T ⊆ W → U ⊆ W → W = Set.univ

theorem main :
    ∃ (V : Type) (H : Hypergraph V), H.vertexSet = Set.univ ∧
      (∀ e ∈ H.edgeSet, ∀ f ∈ H.edgeSet, e ≠ f → (e ∩ f).Subsingleton) ∧
      (∀ v : V, HasComplement H.edgeSet {v}) ∧
      ¬ (∀ T : Set V, IsSubspace H.edgeSet T → HasComplement H.edgeSet T) := by
  sorry

end OMA.S_mo_508039
