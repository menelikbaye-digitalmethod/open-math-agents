import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R1

/-!
# Vizing's inequality for `γ(G) = 3`: reduction to Brešar's normal form

Credit: @mht77

Step H2 of reduction R1.H2.R1 is the theorem of Sun (2004) that Vizing's inequality holds when
`γ(G) = 3`. This reduction follows the shorter proof of Brešar (Electron. J. Combin. 22(3),
2015, P3.38). These are known results, not new ones.

* `H1` (Brešar, Observations 3 and 4): every graph with domination number three has a spanning
  supergraph `G'`, still with domination number three, containing vertices `a`, `b`, `c` such
  that the closed neighbourhoods of `a` and `b` cover exactly the vertices other than `c`. Take
  `G'` edge-maximal with domination number three and `c` an endpoint of a missing edge `a c`:
  adding `a c` drops the domination number to two, and the new dominating pair contains `a`.
* `H2` (Brešar, Theorem 2 in this normal form): Vizing's inequality for such graphs.

Adding edges to `G` can only lower the domination number of `G □ H`, so `H1` and `H2` give the
inequality for `G`.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1

open SimpleGraph

/-- Brešar (2015), Observations 3 and 4: a graph with domination number three has a spanning
supergraph with domination number three in which `N[a] ∪ N[b]` is everything except `c`. -/
def H1 : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α),
    G.dominationNumber = 3 →
    ∃ G' : SimpleGraph α, (∀ x y, G.Adj x y → G'.Adj x y) ∧ G'.dominationNumber = 3 ∧
      ∃ a b c : α, ∀ x, (x = a ∨ G'.Adj x a ∨ x = b ∨ G'.Adj x b) ↔ x ≠ c

/-- Brešar (2015), Theorem 2, for graphs in the normal form of `H1`: if `γ(G) = 3` and
`N[a] ∪ N[b]` is everything except `c`, then `3 γ(H) ≤ γ(G □ H)`. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    G.dominationNumber = 3 →
    (∃ a b c : α, ∀ x, (x = a ∨ G.Adj x a ∨ x = b ∨ G.Adj x b) ↔ x ≠ c) →
    3 * H.dominationNumber ≤ (G □ H).dominationNumber

lemma dominationNumber_boxProd_mono {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (G G' : SimpleGraph α) (H : SimpleGraph β)
    (hle : ∀ x y, G.Adj x y → G'.Adj x y) :
    (G' □ H).dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  refine hDc ▸ dominationNumber_le_of_isDominating _ D fun v => (hD v).imp id ?_
  rintro ⟨w, hw, h⟩
  refine ⟨w, hw, ?_⟩
  rcases boxProd_adj.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact boxProd_adj.2 (.inl ⟨hle _ _ h1, h2⟩)
  · exact boxProd_adj.2 (.inr ⟨h1, h2⟩)

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 α β _ _ _ _ G H hG
  obtain ⟨G', hle, hG', habc⟩ := h1 G hG
  rw [hG]
  exact (h2 G' H hG' habc).trans (dominationNumber_boxProd_mono G G' H hle)

end OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R1_H2_R1
