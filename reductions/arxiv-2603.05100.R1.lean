import OMAStatements.S_arxiv_2603_05100

/-!
An induced net is a triangle with three pendant vertices, one at each corner.
An induced claw is a vertex adjacent to three pairwise nonadjacent vertices.
The reduction uses a running-intersection ordering of the maximal cliques.
-/
open OMA.S_arxiv_2603_05100
namespace OMA.R_arxiv_2603_05100_R1

/-- A hypothetical counterexample with a clique order contains an induced net and an induced claw. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ),
  Chordal G → 1 < t → MinimallyTough G t →
  (∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j)) →
  (∃ x d : Fin 3 → Fin n,
    Pairwise (fun i j => G.Adj (x i) (x j)) ∧
    Pairwise (fun i j => ¬ G.Adj (d i) (d j)) ∧
    ∀ i j, G.Adj (x i) (d j) ↔ i = j) ∧
  (∃ (z : Fin n) (d : Fin 3 ↪ Fin n), (∀ i, G.Adj z (d i)) ∧
    Pairwise (fun i j => ¬ G.Adj (d i) (d j)))

/-- The clique-order characterization, in the direction needed for the reduction. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ≠ ⊤ → Chordal G →
  ∃ (m : ℕ) (bag : Fin (m+2) → Finset (Fin n)),
    (∀ i, G.IsClique (bag i : Set (Fin n))) ∧
    (∀ x y, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i) ∧
    (∀ x, ∃ i, x ∈ bag i) ∧
    (∀ i j, i ≠ j → ¬bag i ⊆ bag j) ∧
    (∀ i, 0 < i.val → ∃ j, j < i ∧ ∀ k, k < i → bag i ∩ bag k ⊆ bag j)

/-- Exclude chordal counterexamples that contain both induced subgraphs. -/
def H3 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (t : ℚ),
  G ≠ ⊤ → Chordal G → 1 < t →
  ((∃ x d : Fin 3 → Fin n,
    Pairwise (fun i j => G.Adj (x i) (x j)) ∧
    Pairwise (fun i j => ¬ G.Adj (d i) (d j)) ∧
    ∀ i j, G.Adj (x i) (d j) ↔ i = j) ∧
  (∃ (z : Fin n) (d : Fin 3 ↪ Fin n), (∀ i, G.Adj z (d i)) ∧
    Pairwise (fun i j => ¬ G.Adj (d i) (d j)))) → ¬ MinimallyTough G t

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2603_05100.main := by
  intro obstruction order_rule net_case n G t noncomplete chordal ht minimal
  exact net_case n G t noncomplete chordal ht
    (obstruction n G t chordal ht minimal (order_rule n G noncomplete chordal)) minimal

end OMA.R_arxiv_2603_05100_R1
