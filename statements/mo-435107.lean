import Mathlib

/-!
# Is every tree a deformation retract of the disk?

Source: https://mathoverflow.net/questions/435107
Credit: @stoyanov-x

The source defines a graph as a quotient of discrete vertices and copies of the unit
interval whose endpoints are attached to vertices. Loops and parallel edges are allowed.
The statement below separately asks the finite and infinite versions of the question.
-/

namespace OMA.S_mo_435107

universe u v

/-- Incidence data for a possibly infinite graph, with loops and parallel edges allowed. -/
structure TopGraph where
  Vertex : Type u
  Edge : Type v
  source : Edge → Vertex
  target : Edge → Vertex

namespace TopGraph

/-- Adjacency in the vertex-edge incidence graph. -/
def incidenceAdj (G : TopGraph.{u,v}) :
    G.Vertex ⊕ G.Edge → G.Vertex ⊕ G.Edge → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr e => a = G.source e ∨ a = G.target e
  | .inr e, .inl a => a = G.source e ∨ a = G.target e
  | .inr _, .inr _ => False

/-- The undirected vertex-edge incidence graph. -/
def incidenceGraph (G : TopGraph.{u,v}) : SimpleGraph (G.Vertex ⊕ G.Edge) :=
  SimpleGraph.fromRel G.incidenceAdj

/-- A tree is loopless and has a connected, acyclic incidence graph. -/
def IsTree (G : TopGraph.{u,v}) : Prop :=
  (∀ e, G.source e ≠ G.target e) ∧ G.incidenceGraph.IsTree

abbrev Interval := Set.Icc (0 : ℝ) 1

def zeroI : Interval := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

def oneI : Interval := ⟨1, ⟨zero_le_one, le_rfl⟩⟩

/-- The endpoint-identification relation used in the geometric realization. -/
def GlueStep (G : TopGraph.{u,v}) :
    G.Vertex ⊕ (G.Edge × Interval) →
      G.Vertex ⊕ (G.Edge × Interval) → Prop :=
  fun x y =>
    (∃ e : G.Edge,
      x = .inl (G.source e) ∧ y = .inr (e, zeroI)) ∨
    (∃ e : G.Edge,
      x = .inl (G.target e) ∧ y = .inr (e, oneI))

def glueSetoid (G : TopGraph.{u,v}) : Setoid (G.Vertex ⊕ (G.Edge × Interval)) where
  r := Relation.EqvGen G.GlueStep
  iseqv :=
    ⟨fun x => Relation.EqvGen.refl x,
      fun h => Relation.EqvGen.symm _ _ h,
      fun h₁ h₂ => Relation.EqvGen.trans _ _ _ h₁ h₂⟩

/-- The topological realization: vertices and edge intervals, glued at endpoints. -/
def Realization (G : TopGraph.{u,v}) :=
  Quotient G.glueSetoid

instance (G : TopGraph.{u,v}) : TopologicalSpace G.Realization :=
  letI : TopologicalSpace G.Vertex := ⊥
  letI : TopologicalSpace G.Edge := ⊥
  TopologicalSpace.coinduced (Quotient.mk G.glueSetoid) inferInstance

end TopGraph

/-- The closed unit disk in the Euclidean plane. -/
abbrev ClosedDisk := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The graph realizes as an embedded deformation retract of the closed disk. -/
def TopGraph.IsDeformationRetractInDisk (G : TopGraph.{u,v}) : Prop :=
  ∃ e : C(G.Realization, ClosedDisk), Topology.IsEmbedding e ∧
    ∃ r : C(ClosedDisk, G.Realization),
      r.comp e = ContinuousMap.id G.Realization ∧
      ∃ H : ContinuousMap.Homotopy (ContinuousMap.id ClosedDisk) (e.comp r),
        ∀ (t : Interval) x, H (t, e x) = e x

def TopGraph.HasFiniteParts (G : TopGraph.{u,v}) : Prop :=
  Nonempty (Fintype G.Vertex) ∧ Nonempty (Fintype G.Edge)

def TopGraph.HasInfinitePart (G : TopGraph.{u,v}) : Prop :=
  Infinite G.Vertex ∨ Infinite G.Edge

/-- The finite and infinite questions stated by the source. -/
theorem main :
    (∀ G : TopGraph.{u,v}, G.HasFiniteParts → G.IsTree →
      G.IsDeformationRetractInDisk) ∧
    (∀ G : TopGraph.{u,v}, G.HasInfinitePart → G.IsTree →
      G.IsDeformationRetractInDisk) := by
  sorry

end OMA.S_mo_435107

