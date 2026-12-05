import OMAReductions.R_mo_251558_R1
import Mathlib

-- Reduction mo-251558.R1.H2.R1 of step mo-251558.R1.H2.
-- Credit: @oceancheol
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# The closed-set case, and what is left

This file does not prove the step. It splits it into a case that a second parity argument
settles and the case that stays open.

Write `P` as `P.getVert 0, ..., P.getVert P.length`. Let `S` be a set of vertices of `P`, no two
consecutive on `P` (the ends `s` and `t` are allowed). Call `P.getVert j` an inner end of `S` if
it is not in `S`, one of its two neighbours on `P` is in `S`, and there are vertices of `S` on
both sides of it. Call `S` closed if it has an inner end and every inner end has a neighbour
outside `P` that has a neighbour in `S`.

* `H1` is the closed-set case: some closed set exists. Then `G` has a longer path. This is the
  path form of a lemma of Thomassen (1997) in the version of C. Li and F. Liu
  (arXiv:2406.07942, Lemmas 2.4 and 2.5): the graph formed by `P` and one chord per inner end
  has a second path through all vertices of `P` in which some vertex of `S` keeps exactly one of
  its two path edges, and replacing the chords by the outside vertices makes it longer. A Lean
  proof of `H1` exists and is sent as the proof of step `mo-251558.R1.H2.R1.H1`.
* `H2` is the rest, and it is open: no closed set exists. This case is not empty. A computer
  search finds a closed set whenever `P` has at most 12 vertices, but none for the path
  `0, 1, ..., 12` with six outside vertices whose neighbourhoods are `{0, 2, 8}`, `{0, 7, 9}`,
  `{1, 4, 6}`, `{1, 5, 11}`, `{3, 8, 12}`, `{7, 10, 12}` (that graph has a longer path all the
  same; these two facts are computer observations, not part of this file). For a path whose
  vertices are partitioned into the neighbourhoods of outside vertices of degree three, a closed
  set is given by the theorem of Fleischner and Stiebitz on cycles plus triangles.

`main` is the case distinction.
-/

namespace OMA.R_mo_251558_R1_H2_R1

/-- The closed-set case: some set `S` of vertices of `P`, no two consecutive on `P`, has an inner
end, and every inner end has a neighbour outside `P` that has a neighbour in `S`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

/-- The remaining case: no such set exists (and, as in the step, some component of `G` minus the
edges of `P` avoids `s` and `t` and contains an odd number of vertices of `P`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (∃ x, ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x s ∧
      ¬ (G.deleteEdges {e | e ∈ P.edges}).Reachable x t ∧
      Odd {y | y ∈ P.support ∧ (G.deleteEdges {e | e ∈ P.edges}).Reachable x y}.ncard) →
    (¬ ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

theorem main : H1 → H2 → OMA.R_mo_251558_R1.H2 := by
  intro h1 h2 V _ _ G _ s t P hconn hdeg hP hbip hodd
  by_cases hS : ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧
      (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)
  · exact h1 V G s t P hconn hdeg hP hbip hS
  · exact h2 V G s t P hconn hdeg hP hbip hodd hS

end OMA.R_mo_251558_R1_H2_R1
