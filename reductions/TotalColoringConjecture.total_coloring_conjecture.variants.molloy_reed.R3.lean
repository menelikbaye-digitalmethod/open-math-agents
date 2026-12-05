import FormalConjectures.Wikipedia.TotalColoringConjecture

/-!
# A cut-vertex reduction for the Molloy–Reed total-colouring bound

Each proper split at a vertex produces two smaller induced graphs. Both pieces
can use a common palette because induced subgraphs have no larger maximum degree.
The palette has a distinct colour available for the separating vertex and every
incident edge. The gluing statement in H1 already occurs in the project’s
Kostochka formalization (PR 22956), as TotalFive.glueInducedAtVertex.

H2 covers all complete graphs and all three-colourable graphs. For the latter,
use Vizing’s edge colouring with one more colour than the maximum degree.
One independent class uses missing incident-edge colours, and the other two
classes use two new colours. H3 concerns only graphs outside those families
which admit no proper cut at a single vertex.
-/
/-! Reduction of the Molloy–Reed bound to graphs without a proper one-vertex
separation. The gluing hypothesis is the type-zero instance of the merged
`TotalFive.glueInducedAtVertex` theorem. -/

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R3

/-- Glue colorings of two induced subgraphs meeting at a vertex. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hub : V) (part : V → Bool),
    (∀ ⦃v w⦄, G.Adj v w → v ≠ hub → w ≠ hub → part v = part w) →
    ∀ {k : ℕ}, G.degree hub + 1 ≤ k →
    (∀ b, (G.induce {v | v = hub ∨ part v = b}).TotalColorable k) →
    G.TotalColorable k

/-- Three-colorable graphs and complete graphs have a total coloring with
at most three more colors than their maximum degree. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Colorable 3 ∨ G = ⊤ → G.TotalColorable (G.maxDegree + 3)

/-- A single additive constant suffices for the remaining graphs that have no
proper separation at one vertex. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ G.Colorable 3 → G ≠ ⊤ →
    (¬ ∃ (hub : V) (part : V → Bool),
      (∀ ⦃v w⦄, G.Adj v w → v ≠ hub → w ≠ hub → part v = part w) ∧
      (∃ v, v ≠ hub ∧ part v = false) ∧ (∃ v, v ≠ hub ∧ part v = true)) →
    G.TotalColorable (G.maxDegree + C)

lemma increase_colors {V : Type} {G : SimpleGraph V} {k l : ℕ}
    (le : k ≤ l) (h : G.TotalColorable k) : G.TotalColorable l := by
  obtain ⟨c, hv, he, hi⟩ := h
  refine ⟨fun z => (c z).castLE le, ?_, ?_, ?_⟩
  · exact fun u v adj eq => hv u v adj (Fin.castLE_injective le eq)
  · exact fun e f ne inc eq => he e f ne inc (Fin.castLE_injective le eq)
  · exact fun v e inc eq => hi v e inc (Fin.castLE_injective le eq)

theorem main : H1 → H2 → H3 →
    type_of% @TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed := by
  intro glue base residual
  obtain ⟨C, core⟩ := residual
  let K := max C 3
  have C_le : C ≤ K := le_max_left _ _
  have three_le : 3 ≤ K := le_max_right _ _
  have go (n : ℕ) : ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.TotalColorable (G.maxDegree + K) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G _ size
      classical
      by_cases easy : G.Colorable 3 ∨ G = ⊤
      · exact increase_colors (Nat.add_le_add_left three_le _) (base G easy)
      by_cases cut : ∃ (hub : V) (part : V → Bool),
          (∀ ⦃v w⦄, G.Adj v w → v ≠ hub → w ≠ hub → part v = part w) ∧
          (∃ v, v ≠ hub ∧ part v = false) ∧ (∃ v, v ≠ hub ∧ part v = true)
      · obtain ⟨hub, part, split, left, right⟩ := cut
        apply glue G hub part split
        · have := G.degree_le_maxDegree hub
          omega
        intro b
        let S : Set V := {v | v = hub ∨ part v = b}
        change (G.induce S).TotalColorable (G.maxDegree + K)
        obtain ⟨v, ne, other⟩ : ∃ v, v ≠ hub ∧ part v ≠ b := by
          cases b
          · obtain ⟨v, ne, eq⟩ := right
            exact ⟨v, ne, by simp [eq]⟩
          · obtain ⟨v, ne, eq⟩ := left
            exact ⟨v, ne, by simp [eq]⟩
        have not_mem : v ∉ S := fun h => h.elim ne other
        have smaller : Fintype.card S < n := size ▸ Fintype.card_subtype_lt not_mem
        have degree : (G.induce S).maxDegree ≤ G.maxDegree :=
          (SimpleGraph.Copy.induce G S).maxDegree_mono
        exact increase_colors (Nat.add_le_add_right degree K)
          (ih (Fintype.card S) smaller (G.induce S) rfl)
      · exact increase_colors (Nat.add_le_add_left C_le _)
          (core G (fun h => easy (Or.inl h)) (fun h => easy (Or.inr h)) cut)
  refine ⟨K, ?_⟩
  intro V _ _ G _
  exact Nat.sInf_le (go (Fintype.card V) G rfl)

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R3
