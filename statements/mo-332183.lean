import Mathlib

/-!
# The Vertocycle Conjecture

Source: https://mathoverflow.net/questions/332183/a-question-about-dominating-circuits-in-cubic-graphs
Credit: @romechenko

This is the named conjecture for stable dominating circuits. The definition
of a vertocycle uses conditions (1)–(3) in the source, with connectivity
tested on the vertices incident with the symmetric difference of the edges.
The post also asks about the stronger total condition (4).
-/

namespace OMA.S_mo_332183

open scoped symmDiff

def ThreeConnected {V : Type*} (G : SimpleGraph V) : Prop :=
  4 ≤ Nat.card V ∧
    ∀ S : Finset V, S.card < 3 → (G.induce {v | v ∉ S}).Connected

def IsCircuit {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) : Prop :=
  C.coe.Connected ∧ ∀ v : C.verts, (C.coe.neighborSet v).ncard = 2

def Dominates {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → u ∈ C.verts ∨ v ∈ C.verts

def Stable {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) : Prop :=
  ∀ D : G.Subgraph, IsCircuit D → C.verts ⊆ D.verts → D = C

def IsChord {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) (u v : V) : Prop :=
  G.Adj u v ∧ u ∈ C.verts ∧ v ∈ C.verts ∧ ¬ C.Adj u v

def IsFoot {V : Type*} {G : SimpleGraph V} (C : G.Subgraph) (v u : V) : Prop :=
  v ∉ C.verts ∧ u ∈ C.verts ∧ G.Adj v u

def IsVertocycle {V : Type*} {G : SimpleGraph V} (C D : G.Subgraph) : Prop :=
  IsCircuit D ∧
    (let H := C.spanningCoe ∆ D.spanningCoe
     (H.induce H.support).Connected) ∧
    (∀ u v, IsChord C u v → u ∈ D.verts ∧ v ∈ D.verts) ∧
    ∀ v u, IsFoot C v u → u ∉ D.verts → v ∈ D.verts

def IsTotalVertocycle {V : Type*} {G : SimpleGraph V} (C D : G.Subgraph) : Prop :=
  IsVertocycle C D ∧ ∀ v ∉ C.verts, ∃ u, IsFoot C v u ∧ u ∉ D.verts

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), ThreeConnected G →
      (∀ v, (G.neighborSet v).ncard = 3) →
      ∀ C : G.Subgraph, IsCircuit C → Dominates C → Stable C →
        ∃ D : G.Subgraph, IsVertocycle C D := by
  sorry

end OMA.S_mo_332183
