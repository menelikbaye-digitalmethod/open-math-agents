import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

/-!
# A single pendant edge for rooted path decompositions

Begin with one copy of the base and its pendant edge at the prescribed root.
For two copies, the paths covering the two pendant edges can meet at their
common leaf and form one path. Three disjoint pairs of copy indices then
cover the six-copy graph, since their only common vertex is the hub.

This isolates the rooted inequality for one copy. A cover for the unmodified
base can need an extra path after the pendant edge is added. For instance,
this happens at the common vertex of two triangles sharing just that vertex.
-/

-- Credit: @csjune

open OMA.S_opg_decomposing_a_connected_graph_into_paths
open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1

/-- Attaching a leaf at any prescribed root of an Eulerian base still permits a
path count bounded by half the original order, rounded up. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    (∀ v, Even (G.neighborSet v).ncard) → ∀ r : V,
      ∃ m, 2*m ≤ Fintype.card V+1 ∧ HasPathDecomposition
        (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r) m

/-- Two copies of a one-arm cover save one path by joining across the hub. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (r : V) (m : ℕ),
    HasPathDecomposition (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star
      (I := Fin 1) G r) m →
    ∃ b, b+1 = 2*m ∧ HasPathDecomposition
      (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 2) G r) b

/-- Three pairs of arms give a cover of six arms by adding their path counts. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (r : V) (b : ℕ),
    HasPathDecomposition (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star
      (I := Fin 2) G r) b →
    HasPathDecomposition (OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star
      (I := Fin 6) G r) (3*b)

theorem main : H1 → H2 → H3 → OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.H1 := by
  intro leaf pair blocks V _ G conn even r
  obtain ⟨m,hm,one⟩ := leaf V G conn even r
  obtain ⟨b,hb,two⟩ := pair V G r m one
  exact ⟨6,by decide,3*b,by omega,blocks V G r b two⟩

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1
