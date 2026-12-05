import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1

-- Reduction opg-coloring-the-union-of-degenerate-graphs.R1.H1.R1 of step opg-coloring-the-union-of-degenerate-graphs.R1.H1
-- Credit: @shunendo181-boop

/-!
Dirac's bound `2|E| ≥ 5n + 3` for vertex-6-critical graphs on `n ≥ 7` vertices, split along the
degree excess `∑ v, (deg v - 5)`.

Proved here: every vertex of a vertex-6-critical graph has degree at least 5 (a vertex of degree
at most 4 could be given a colour missing from its neighbours), so `2|E| = ∑ deg v = 5n + excess`.
Excess 0 means the graph has maximum degree 5; Brooks' theorem (`H1`) then gives a `K₆`, and a
vertex outside it (there is one, as `n ≥ 7`) contradicts criticality by pigeonhole. Excess at
least 3 is the claim. The remaining cases, excess 1 and excess 2 (at most two vertices of degree
above 5), are `H2` and `H3`; in Dirac's proof these are handled through Gallai's structure of the
subgraph of low vertices.
-/

namespace OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1

open SimpleGraph

/-- Brooks' theorem (1941) for maximum degree at most 5: a graph with every degree at most 5 that is
not 5-colourable contains a `K₆`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 5) → ¬ G.Colorable 5 → ∃ s : Finset V, G.IsNClique 6 s

/-- Dirac's case of excess one: no vertex-6-critical graph on at least 7 vertices has degree sum
`5n + 1` (all degrees 5 except one vertex of degree 6). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    7 ≤ Fintype.card V → ¬ G.Colorable 5 →
    (∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) →
    (∀ v : V, 5 ≤ G.degree v) → ∑ v, (G.degree v - 5) = 1 → False

/-- Dirac's case of excess two: no vertex-6-critical graph on at least 7 vertices has degree sum
`5n + 2` (all degrees 5 except one vertex of degree 7 or two of degree 6). -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    7 ≤ Fintype.card V → ¬ G.Colorable 5 →
    (∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) →
    (∀ v : V, 5 ≤ G.degree v) → ∑ v, (G.degree v - 5) = 2 → False

lemma five_le_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) (v : V) : 5 ≤ G.degree v := by
  by_contra h
  push Not at h
  apply hnc
  obtain ⟨c⟩ := hcrit v
  let f : V → Fin 5 := fun w => if hw : w = v then 0 else c ⟨w, hw⟩
  have hcard : ((G.neighborFinset v).image f).card < 5 :=
    lt_of_le_of_lt Finset.card_image_le (by rw [card_neighborFinset_eq_degree]; exact h)
  obtain ⟨k, hk⟩ : ∃ k, k ∉ (G.neighborFinset v).image f := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin 5)) ⊆ (G.neighborFinset v).image f := fun k _ => hall k
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hk' : ∀ w (hw : w ≠ v), G.Adj v w → c ⟨w, hw⟩ ≠ k := by
    intro w hw hadj heq
    apply hk
    rw [Finset.mem_image]
    exact ⟨w, by simpa using hadj, by simp [f, hw, heq]⟩
  refine ⟨Coloring.mk (fun w => if hw : w = v then k else c ⟨w, hw⟩) ?_⟩
  intro a b hab
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb; exact absurd hab (G.irrefl)
  · subst ha; simp only [dif_pos, dif_neg hb]; exact (hk' b hb hab).symm
  · subst hb; simp only [dif_pos, dif_neg ha]; exact hk' a ha hab.symm
  · simp only [dif_neg ha, dif_neg hb]
    exact c.valid (by simpa using hab)

theorem main : H1 → H2 → H3 → OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.H1 := by
  intro h1 h2 h3 V _ _ G _ hn hnc hcrit
  have hdeg := five_le_degree G hnc hcrit
  have hsum : ∑ v, G.degree v = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v, G.degree v = 5 * Fintype.card V + ∑ v, (G.degree v - 5) := by
    rw [show 5 * Fintype.card V = ∑ _v : V, 5 by simp [mul_comm], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by have := hdeg v; omega
  by_cases h0 : ∑ v, (G.degree v - 5) = 0
  · exfalso
    have hall : ∀ v, G.degree v ≤ 5 := by
      intro v
      have := (Finset.sum_eq_zero_iff.mp h0) v (Finset.mem_univ _)
      omega
    obtain ⟨s, hs⟩ := h1 V G hall hnc
    obtain ⟨w, hw⟩ : ∃ w, w ∉ s := by
      by_contra hc
      push Not at hc
      have hsub : (Finset.univ : Finset V) ⊆ s := fun x _ => hc x
      have := Finset.card_le_card hsub
      rw [hs.card_eq, Finset.card_univ] at this
      omega
    obtain ⟨c⟩ := hcrit w
    let g : V → Fin 5 := fun x => if hx : x = w then 0 else c ⟨x, hx⟩
    obtain ⟨x, hx, y, hy, hxy, hc⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (t := (Finset.univ : Finset (Fin 5))) (f := g)
      (by rw [Finset.card_univ, Fintype.card_fin, hs.card_eq]; norm_num) (fun x _ => Finset.mem_univ _)
    have hxw : x ≠ w := fun h => hw (h ▸ hx)
    have hyw : y ≠ w := fun h => hw (h ▸ hy)
    simp only [g, dif_neg hxw, dif_neg hyw] at hc
    exact c.valid (show (G.induce {u : V | u ≠ w}).Adj ⟨x, hxw⟩ ⟨y, hyw⟩ by
      simpa using hs.isClique hx hy hxy) hc
  · rcases Nat.lt_or_ge (∑ v, (G.degree v - 5)) 3 with hlt | hge
    · exfalso
      rcases (by omega : ∑ v, (G.degree v - 5) = 1 ∨ ∑ v, (G.degree v - 5) = 2) with h | h
      · exact h2 V G hn hnc hcrit hdeg h
      · exact h3 V G hn hnc hcrit hdeg h
    · omega

end OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1_H1_R1
