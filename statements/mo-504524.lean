import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Polynomial conditions on the cycle space of a simple cubic graph

Source: https://mathoverflow.net/questions/504524/polynomial-conditions-on-cycle-space-of-simple-graph
Credit: @Halldon

We state the two displayed integer conditions and the clarification that
the members of Ω may be disjoint unions of cycles in the symmetric-difference
closure of Φ. For a member C of Ω, write k for its number of edges in common
with ψ. We read the first displayed condition as equality to 2ℤ as a
subgroup of ℤ, in keeping with the intended exact count. The two conditions
are that the sum of k is 2 and the sum of k(k−1) is 0. Since the second sum has nonnegative terms, these require two
distinct members with one common edge each. Members with no common edge
can be omitted, so it suffices for Ω to be finite.
-/

namespace OMA.S_mo_504524

open scoped symmDiff

variable {V : Type} [DecidableEq V]

abbrev EdgeFamily (V : Type) := Finset (Sym2 V)

def cycleEdges (l : List V) : EdgeFamily V :=
  (l.zip (l.rotate 1)).toFinset.image fun p => s(p.1, p.2)

def IsCycle (G : SimpleGraph V) (C : EdgeFamily V) : Prop :=
  ∃ l : List V, 3 ≤ l.length ∧ l.Nodup ∧ cycleEdges l = C ∧
    ∀ e ∈ C, e ∈ G.edgeSet

def vertices (C : EdgeFamily V) : Set V :=
  {v | ∃ w, s(v, w) ∈ C}

def IsDisjointUnion (G : SimpleGraph V) (C : EdgeFamily V) : Prop :=
  ∃ cs : List (EdgeFamily V), (∀ D ∈ cs, IsCycle G D) ∧
    cs.Pairwise (fun A B => Disjoint (vertices A) (vertices B)) ∧
    cs.foldr (· ∪ ·) ∅ = C

def InClosure (Φ : Set (EdgeFamily V)) (C : EdgeFamily V) : Prop :=
  ∀ S : Set (EdgeFamily V), Φ ⊆ S → ∅ ∈ S →
    (∀ A ∈ S, ∀ B ∈ S, A ∆ B ∈ S) → C ∈ S

def overlap (C ψ : EdgeFamily V) : ℤ :=
  (C ∩ ψ).card

theorem main :
    ∀ (V : Type) [DecidableEq V] (G : SimpleGraph V),
      (∀ v, (G.neighborSet v).ncard = 3) →
      ∀ Φ : Set (EdgeFamily V),
        (∀ C ∈ Φ, IsCycle G C) →
        (∀ e ∈ G.edgeSet, ∃ C ∈ Φ, e ∈ C) →
        (∀ C, InClosure Φ C → IsDisjointUnion G C) →
        ∀ ψ ∈ Φ, ψ.card = 4 →
          ∃ Ω : Finset (EdgeFamily V), (∀ C ∈ Ω, InClosure Φ C) ∧
            (∑ C ∈ Ω, overlap C ψ) = 2 ∧
            (∑ C ∈ Ω, overlap C ψ * (overlap C ψ - 1)) = 0 := by
  sorry

end OMA.S_mo_504524
