import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1

/-!
# Two exceptional vertices in the sparse middle range of Erdős 23

A labelling of the other 23 vertices by the Clebsch graph suffices to
construct a cut. The second hypothesis keeps only the graphs without
such a labelling after any pair of deletions.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1
open SimpleGraph Finset
open scoped Classical

/-- Cut extension from any Clebsch-labelled 23-vertex core. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (x y : Fin 25) (label : Fin 25 → Fin 16),
    x ≠ y → G.edgeFinset.card ≤ 92 → G.degree x ≤ 13 → G.degree y ≤ 13 →
    (∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      let d := (label u).val ^^^ (label v).val
      d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 15) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

/-- The original residual range, restricted to graphs with no such core. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    61 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 92 → (∀ v, G.degree v ≤ 13) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    (¬ ∃ x y : Fin 25, x ≠ y ∧ ∃ label : Fin 25 → Fin 16, ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      let d := (label u).val ^^^ (label v).val
      d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 15) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1.H1 := by
  intro hcore hrest G inst htri hmax hcommon hlo hhi hdeg hn he
  classical
  by_cases h : ∃ x y : Fin 25, x ≠ y ∧ ∃ label : Fin 25 → Fin 16, ∀ u v, u ≠ x → u ≠ y → v ≠ x → v ≠ y → G.Adj u v →
      let d := (label u).val ^^^ (label v).val
      d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 15
  · obtain ⟨x, y, hxy, label, hl⟩ := h
    exact hcore G x y label hxy hhi (hdeg x) (hdeg y) hl
  · exact hrest G htri hmax hcommon hlo hhi hdeg hn he h

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1
