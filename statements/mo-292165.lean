import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Chain
import Mathlib.Order.Interval.Finset.Nat

/-!
Source: https://mathoverflow.net/questions/292165
Credit: @joaonevess

The question asks: “The question is to find directed paths
$\{P_1,\ldots,P_m\}$ of minimum $m$ such that any pair of dependent vertices
belongs to at least one path $P_i$ for some $i$.”
It also asks how to transform the problem to a known problem.

The sole answer reduces it to minimum edge cover of a hypergraph.
We use its finite input convention. A simple digraph is an arc relation
on a finite vertex type, with acyclicity given by irreflexivity of its
positive transitive closure. Directed paths are nonempty lists of
distinct vertices with an arc between successive vertices. A maximal
path has no longer directed path containing it as a contiguous subpath.
A dependent pair is a two-element vertex set whose members are related
in either direction by the positive transitive closure.

The ground set consists of dependent pairs. A hyperedge consists of all
two-element subsets of the vertices of a maximal directed path.
An edge cover is a subfamily of hyperedges whose union contains the
ground set. The reduction enumerates minimum edge covers by exhaustive
search and verifies that each gives a globally minimum family of paths,
with one maximal path for each chosen hyperedge. Scratch evaluation on
the graph 0 → 1 confirmed that both the path [0,1] and the graph's
dependent-pair ground set yield one pair.
-/

namespace OMA.S_mo_292165

open Finset Relation

def Path {V : Type*} (A : V → V → Prop) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain A

def MaximalPath {V : Type*} (A : V → V → Prop) (p : List V) : Prop :=
  Path A p ∧ ∀ q, Path A q → p <:+: q → q.length ≤ p.length

def Dependent {V : Type*} [DecidableEq V] (A : V → V → Prop) (e : Finset V) : Prop :=
  ∃ x y, x ≠ y ∧ e = {x, y} ∧ (TransGen A x y ∨ TransGen A y x)

def pathTable {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop)
    [DecidableRel A] : Finset (List V) :=
  ((Icc 1 (Fintype.card V)).biUnion fun k =>
    (univ : Finset (Fin k → V)).image List.ofFn).filter
    (fun p => p ≠ [] ∧ p.Nodup ∧ p.IsChain A)

def maximalPaths {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop)
    [DecidableRel A] : Finset (List V) :=
  (pathTable A).filter fun p =>
    ∀ q ∈ pathTable A, p <:+: q → q.length ≤ p.length

def pathPairs {V : Type*} [DecidableEq V] (p : List V) : Finset (Finset V) :=
  p.toFinset.powersetCard 2

def dependentPairs {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop)
    [DecidableRel A] : Finset (Finset V) :=
  (pathTable A).biUnion pathPairs

def hyperedges {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop)
    [DecidableRel A] : Finset (Finset (Finset V)) :=
  (maximalPaths A).image pathPairs

def edgeCovers {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop)
    [DecidableRel A] : Finset (Finset (Finset (Finset V))) :=
  (hyperedges A).powerset.filter fun C => dependentPairs A ⊆ C.biUnion id

def minimumEdgeCovers {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop)
    [DecidableRel A] : Finset (Finset (Finset (Finset V))) :=
  (edgeCovers A).filter fun C => ∀ D ∈ edgeCovers A, C.card ≤ D.card

def PathCover {V : Type*} [DecidableEq V] (A : V → V → Prop)
    {ι : Type*} (P : ι → List V) : Prop :=
  (∀ i, Path A (P i)) ∧ ∀ e, Dependent A e → ∃ i, e ⊆ (P i).toFinset

theorem main :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A],
      (∀ x, ¬ TransGen A x x) →
      (∀ e, e ∈ dependentPairs A ↔ Dependent A e) ∧
      (minimumEdgeCovers A).Nonempty ∧
      ∀ C ∈ minimumEdgeCovers A,
        ∃ P : (↑C : Type _) → List V,
          (∀ i, MaximalPath A (P i) ∧ pathPairs (P i) = i.1) ∧
          PathCover A P ∧
          ∀ (m : ℕ) (Q : Fin m → List V), PathCover A Q → C.card ≤ m
    := by
  sorry

end OMA.S_mo_292165
