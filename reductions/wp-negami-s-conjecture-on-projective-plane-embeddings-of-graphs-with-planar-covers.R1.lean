import OMAStatements.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

/-!
Negami's equivalence separates into the classical implication from a projective-plane
embedding to a finite planar double cover, and the converse conjecture.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers

/-- The reverse implication, by pulling the graph back along the antipodal double cover. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V),
    Embeds (X := ProjectivePlane) G → HasFinitePlanarCover G

/-- Negami's conjecture: the forward implication. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.Connected →
    HasFinitePlanarCover G → Embeds (X := ProjectivePlane) G

theorem main : H1 → H2 → type_of% @OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers.main := by
  intro h1 h2 V _ G hc
  exact ⟨h2 V G hc, h1 V G⟩

end OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R1
