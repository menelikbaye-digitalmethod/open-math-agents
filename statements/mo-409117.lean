import Mathlib

/-!
# A maximum flow with the fewest positive-flow edges

Source: https://mathoverflow.net/questions/409117
Credit: @harryxo

lchen asks for an algorithm that selects a maximum flow using as few positive-flow edges
as possible.

Formalization notes:
* A finite directed network has a source, a distinct sink, and nonnegative edge
  capacities. Edge identifiers also allow parallel edges. A flow assigns a nonnegative
  amount to each edge up to its capacity, with conservation at all other vertices.
  Its value is its net outflow at the source.
* The subroutine `optimize` returns an ordinary maximum flow on a specified subset of
  the edges, represented with zero flow on deleted edges. The algorithm lists all
  edge subsets and chooses a smallest subset whose maximum value equals the maximum
  value on the full edge set.
* The algorithm uses exact comparisons of flow values and is defined independently
  of the scalar representation. The correctness claim uses real capacities and flows.
  The objective is the number of strictly positive edges of the returned flow.
-/

namespace OMA.S_mo_409117

open Finset

/-- A capacitated directed network with distinguished source and sink. -/
structure Network (V E K : Type*) [Zero K] [LE K] where
  tail : E → V
  head : E → V
  source : V
  sink : V
  source_ne_sink : source ≠ sink
  capacity : E → K
  capacity_nonneg : ∀ e, 0 ≤ capacity e

variable {V E K : Type*} [Fintype E] [DecidableEq E]
  [DecidableEq V] [AddCommGroup K] [LinearOrder K]

/-- Net outflow at a vertex. -/
def Network.balance (N : Network V E K) (f : E → K) (v : V) : K :=
  (∑ e ∈ univ.filter (fun e => N.tail e = v), f e) -
    ∑ e ∈ univ.filter (fun e => N.head e = v), f e

/-- The edges that carry positive flow. -/
def positiveEdges (f : E → K) : Finset E :=
  univ.filter (fun e => 0 < f e)

/-- Feasibility after deleting all edges outside `allowed`. -/
def Network.Feasible (N : Network V E K) (allowed : Finset E) (f : E → K) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ N.capacity e) ∧
    (∀ v, v ≠ N.source → v ≠ N.sink → N.balance f v = 0) ∧
    positiveEdges f ⊆ allowed

/-- An ordinary maximum flow on the given edge subset. -/
def Network.Optimal (N : Network V E K) (allowed : Finset E) (f : E → K) : Prop :=
  N.Feasible allowed f ∧
    ∀ g, N.Feasible allowed g → N.balance g N.source ≤ N.balance f N.source

/-- Sublists whose edge sets preserve the original maximum flow value. -/
def Network.preservingSublists (N : Network V E K) (edges : List E)
    (optimize : Finset E → E → K) : List (List E) :=
  edges.sublists.filter (fun s =>
    decide (N.balance (optimize s.toFinset) N.source = N.balance (optimize univ) N.source))

/-- Compute an ordinary maximum flow on a smallest value-preserving edge set. -/
def Network.minSupportMaxFlow (N : Network V E K) (edges : List E)
    (optimize : Finset E → E → K) : E → K :=
  match (N.preservingSublists edges optimize).argmin (fun s => s.toFinset.card) with
  | some s => optimize s.toFinset
  | none => optimize univ

theorem main : ∀ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (N : Network V E ℝ) (edges : List E) (_ : ∀ e : E, e ∈ edges)
    (optimize : Finset E → E → ℝ), (∀ s, N.Optimal s (optimize s)) →
    let f := N.minSupportMaxFlow edges optimize
    N.Optimal univ f ∧
      ∀ g, N.Optimal univ g → (positiveEdges f).card ≤ (positiveEdges g).card := by
  sorry

end OMA.S_mo_409117
