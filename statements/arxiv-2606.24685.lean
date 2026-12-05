import Mathlib

/-!
# Reconfiguration of nowhere-zero flows: Eulerian graphs

Source: https://arxiv.org/abs/2606.24685
Credit: Sudharsan Rajendiran

For an abelian group `A` and a graph `G`, two nowhere-zero `A`-flows `f'`, `f''` on `G` are
`A`-flow-adjacent if there is a cycle `C` of `G` with `f'(e) = f''(e)` for every edge `e ∉ C`;
`G` is `A`-flow-connected if any two nowhere-zero `A`-flows on `G` are joined by a sequence of
nowhere-zero `A`-flows in which consecutive flows are `A`-flow-adjacent. The same notions are
defined for nowhere-zero integer `k`-flows. The authors conjecture that every Eulerian graph is
`k`-flow-connected and `A`-flow-connected whenever `k` or `|A|` is even. We state both parts
for every even `k` and every finite abelian group `A` of even order.

Conventions: a graph is a finite multigraph (loops and parallel edges allowed) with vertex type
`V`, edge type `E` and an arbitrary fixed orientation given by `src, tgt : E → V` (the notions do
not depend on the orientation). A flow is `f : E → A` with, at every vertex, the sum over
outgoing edges equal to the sum over incoming edges; it is nowhere-zero if `f e ≠ 0` for all
`e`. A nowhere-zero `k`-flow is an integer flow with `0 < |f e| < k` for every edge. A cycle is a
minimal nonempty edge set in which every vertex has even degree. A graph is Eulerian if it is
connected and every vertex has even degree.
-/

namespace OMA.S_arxiv_2606_24685

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- The degree of `v` in the edge set `C` (a loop counts twice). -/
def deg (src tgt : E → V) (C : Finset E) (v : V) : ℕ :=
  (C.filter fun e => src e = v).card + (C.filter fun e => tgt e = v).card

/-- `C` is a cycle: a minimal nonempty edge set with all degrees even. -/
def IsCycle (src tgt : E → V) (C : Finset E) : Prop :=
  C.Nonempty ∧ (∀ v, Even (deg src tgt C v)) ∧
    ∀ D : Finset E, D ⊆ C → D.Nonempty → (∀ v, Even (deg src tgt D v)) → D = C

/-- The graph is Eulerian: connected, with every vertex of even degree. -/
def IsEulerian (src tgt : E → V) : Prop :=
  (SimpleGraph.fromRel fun u v => ∃ e, src e = u ∧ tgt e = v).Connected ∧
    ∀ v, Even (deg src tgt Finset.univ v)

/-- `f` satisfies flow conservation at every vertex. -/
def IsFlow {A : Type} [AddCommGroup A] (src tgt : E → V) (f : E → A) : Prop :=
  ∀ v, ∑ e ∈ Finset.univ.filter (fun e => src e = v), f e =
    ∑ e ∈ Finset.univ.filter (fun e => tgt e = v), f e

/-- Two functions on the edges agree outside some cycle. -/
def FlowAdj {A : Type} (src tgt : E → V) (f g : E → A) : Prop :=
  ∃ C : Finset E, IsCycle src tgt C ∧ ∀ e, e ∉ C → f e = g e

/-- Among the functions satisfying `P`, any two are joined by a chain of adjacent ones in `P`. -/
def Reconf {A : Type} (src tgt : E → V) (P : (E → A) → Prop) : Prop :=
  ∀ f g, P f → P g →
    Relation.ReflTransGen (fun x y => P x ∧ P y ∧ FlowAdj src tgt x y) f g

/-- The graph is `A`-flow-connected. -/
def AFlowConnected (A : Type) [AddCommGroup A] (src tgt : E → V) : Prop :=
  Reconf src tgt (fun f : E → A => IsFlow src tgt f ∧ ∀ e, f e ≠ 0)

/-- The graph is `k`-flow-connected. -/
def KFlowConnected (k : ℕ) (src tgt : E → V) : Prop :=
  Reconf src tgt (fun f : E → ℤ => IsFlow src tgt f ∧ ∀ e, 0 < |f e| ∧ |f e| < k)

theorem main :
    ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (src tgt : E → V),
      IsEulerian src tgt →
        (∀ k : ℕ, Even k → KFlowConnected k src tgt) ∧
          ∀ (A : Type) [AddCommGroup A] [Fintype A], Even (Fintype.card A) →
            AFlowConnected A src tgt := by
  sorry

end OMA.S_arxiv_2606_24685
