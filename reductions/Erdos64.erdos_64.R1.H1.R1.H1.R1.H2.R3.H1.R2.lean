import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3

-- Reduction Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2 of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1
-- Credit: @lozeio

/-!
The three cubic cages of girth ten and order seventy share a labeled subgraph
with 77 edges. A sixteen-cycle in it supplies one witness for all three models.
The small-order classification and the large-order cycle assertion remain hypotheses.

References: O'Keefe and Wong (1980), Wong (1983), and the three adjacency
tables at https://aeb.win.tue.nl/drg/graphs/cages/cages.html .
-/

open SimpleGraph

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2

/-- Finite classification up to order 70, in the form of the common subgraph
of the three labeled cages. This includes excluding graphs below the cage bound. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (s : V → Bool),
    (∀ {a b}, G.Adj a b → s a ≠ s b) → (∀ x, (G.neighborSet x).ncard = 3) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    Fintype.card V ≤ 70 → ∃ f : Fin 70 ↪ V,
      ∀ e ∈ ([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 6), (2, 7), (3, 8),
        (3, 9), (4, 10), (4, 11), (5, 12), (5, 13), (6, 14), (6, 15), (7, 16),
        (7, 17), (8, 18), (8, 19), (9, 20), (9, 21), (10, 22), (10, 23), (11, 24),
        (11, 25), (12, 26), (12, 27), (13, 28), (13, 29), (14, 30), (14, 31), (15, 32),
        (15, 33), (16, 34), (16, 35), (17, 36), (17, 37), (18, 38), (18, 39), (19, 40),
        (19, 41), (20, 42), (20, 43), (21, 44), (21, 45), (22, 46), (22, 47), (23, 48),
        (23, 49), (24, 50), (24, 51), (25, 52), (25, 53), (26, 54), (26, 55), (27, 56),
        (27, 57), (28, 58), (28, 59), (29, 60), (29, 61), (30, 46), (30, 54), (31, 52),
        (31, 60), (32, 48), (32, 56), (33, 68), (38, 46), (38, 58), (39, 51), (39, 56),
        (42, 50), (42, 54), (43, 48), (43, 59), (50, 62)] : List (Fin 70 × Fin 70)), G.Adj (f e.1) (f e.2)

/-- A graph on at least 72 vertices which also avoids the 16-cycle has a
simple closed walk of length 32, 64, or another higher power of two. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (s : V → Bool),
    (∀ {a b}, G.Adj a b → s a ≠ s b) → (∀ x, (G.neighborSet x).ncard = 3) →
    (¬ cycleGraph 4 ⊑ G) → (¬ cycleGraph 6 ⊑ G) → (¬ cycleGraph 8 ⊑ G) →
    72 ≤ Fintype.card V → (¬ cycleGraph 16 ⊑ G) →
    ∃ (k : ℕ) (v : V) (w : G.Walk v v), 5 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

lemma even_order {V : Type} [Fintype V] (G : SimpleGraph V)
    (hd : ∀ x, (G.neighborSet x).ncard = 3) : Even (Fintype.card V) := by
  classical
  have deg (x : V) : G.degree x = 3 := by
    rw [← G.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hd]
  have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
  simpa [deg, hodd] using G.even_card_odd_degree_vertices

lemma cycle_from_edges {V : Type} {G : SimpleGraph V} {edges : List (Fin 70 × Fin 70)}
    (f : Fin 70 ↪ V) (he : ∀ e ∈ edges, G.Adj (f e.1) (f e.2))
    (v : Fin 16 → Fin 70) (hv : Function.Injective v)
    (h : ∀ i j, (cycleGraph 16).Adj i j → (v i, v j) ∈ edges ∨ (v j, v i) ∈ edges) :
    cycleGraph 16 ⊑ G := by
  refine ⟨⟨⟨f ∘ v, ?_⟩, f.injective.comp hv⟩⟩
  intro i j hij
  rcases h i j hij with h | h
  · exact he _ h
  · exact (he _ h).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro small large V _ _ G s hs hd h4 h6 h8
  by_cases h16 : cycleGraph 16 ⊑ G
  · exact ⟨4, by decide, h16⟩
  by_cases hsize : Fintype.card V ≤ 70
  · obtain ⟨f, hf⟩ := small V G s hs hd h4 h6 h8 hsize
    refine ⟨4, by decide, cycle_from_edges f hf
      (fun i => (#v[0, 1, 4, 10, 22, 46, 30, 14, 6, 15, 32, 48, 43, 20, 9, 3] : Vector (Fin 70) 16).get i) ?_ ?_⟩
    · change ∀ i j : Fin 16, _ → i = j
      decide +kernel
    · decide +kernel
  · obtain ⟨m, hm⟩ := even_order G hd
    obtain ⟨k, v, w, hk, hw, hl⟩ := large V G s hs hd h4 h6 h8 (by omega) h16
    have hk2 : 2 < 2 ^ k := by calc
      2 < 2 ^ 5 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact ⟨k, by omega, (cycleGraph_isContained_iff hk2).2 ⟨v, w, hw, hl⟩⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2
