import OMAStatements.S_opg_drawing_disconnected_graphs_on_surfaces

/-!
A planar side of the partition can be redrawn in a chart disk near a mixed crossing
without disturbing the other side. An optimal drawing therefore has no mixed crossings
if one side is planar. The remaining case is when both sides are nonplanar.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_drawing_disconnected_graphs_on_surfaces_R1

open OMA.S_opg_drawing_disconnected_graphs_on_surfaces

/-- The disjointness theorem whenever at least one part has a crossing-free plane drawing. -/
def H1 : Prop :=
  ∀ (S : Surface) (n : ℕ) (G : SimpleGraph (Fin n)) (part : Fin n → Bool),
    (∀ u v, G.Adj u v → part u = part v) →
    (∃ b : Bool, ∃ P : Drawing (G ⊓ SimpleGraph.fromRel
      (fun u v => part u = b ∧ part v = b)) (TopCat.of Plane), P.crossings = ∅) →
    ∀ D : Drawing G S.space, D.IsProper →
      (∀ D' : Drawing G S.space, D'.IsProper → D.crossings.ncard ≤ D'.crossings.ncard) →
      Disjoint (D.partImage part false) (D.partImage part true)

/-- The disjointness conjecture when neither part has a crossing-free plane drawing. -/
def H2 : Prop :=
  ∀ (S : Surface) (n : ℕ) (G : SimpleGraph (Fin n)) (part : Fin n → Bool),
    (∀ u v, G.Adj u v → part u = part v) →
    (¬ ∃ b : Bool, ∃ P : Drawing (G ⊓ SimpleGraph.fromRel
      (fun u v => part u = b ∧ part v = b)) (TopCat.of Plane), P.crossings = ∅) →
    ∀ D : Drawing G S.space, D.IsProper →
      (∀ D' : Drawing G S.space, D'.IsProper → D.crossings.ncard ≤ D'.crossings.ncard) →
      Disjoint (D.partImage part false) (D.partImage part true)

theorem main : H1 → H2 → type_of% @OMA.S_opg_drawing_disconnected_graphs_on_surfaces.main := by
  intro h1 h2 S n G part hp D hd hmin
  by_cases h : ∃ b : Bool, ∃ P : Drawing (G ⊓ SimpleGraph.fromRel
    (fun u v => part u = b ∧ part v = b)) (TopCat.of Plane), P.crossings = ∅
  · exact h1 S n G part hp h D hd hmin
  · exact h2 S n G part hp h D hd hmin

end OMA.R_opg_drawing_disconnected_graphs_on_surfaces_R1
