import FormalConjectures.ErdosProblems.«934»

/-! Shorter proof of `Erdos934.erdos_934.variants.h_one`, using the star graph for the lower bound. -/

open SimpleGraph Set

theorem OMA.solution : type_of% @Erdos934.erdos_934.variants.h_one := by
  classical
  intro d hd
  refine IsLeast.csInf_eq ⟨fun n G hG hE => ?_, fun m hm => ?_⟩
  · by_contra hf
    have H u v w x (_ : G.Adj u v) (_ : G.Adj w x) : u = w ∨ u = x ∨ v = w ∨ v = x := by
      by_contra
      exact hf ⟨u, v, w, x, ‹_›, ‹_›, by simp [Order.one_le_iff_ne_zero]; grind⟩
    have S u v (_ : G.Adj u v) : ∃ w, G.Adj v w ∧ w ≠ u := by
      by_contra!
      have := ncard_le_ncard (s := G.edgeSet) (t := G.incidenceSet u) fun e => e.ind fun a b (h : G.Adj a b) => ⟨h, by
        have := H u v a b ‹_› h
        have := h.symm
        simp; grind⟩
      have := Nat.card_congr (G.incidenceSetEquivNeighborSet u)
      have := hG u
      simp only [Nat.card_coe_set_eq] at *
      omega
    obtain ⟨e, he⟩ := nonempty_of_ncard_ne_zero (s := G.edgeSet) (by omega)
    induction e with | _ u v
    obtain ⟨w, hw, _⟩ := S u v he
    obtain ⟨x, hx, _⟩ := S v u he.symm
    have := H u x v w hx hw
    have := he.ne
    obtain rfl : x = w := by grind
    have := ncard_le_ncard (s := G.edgeSet) (t := ↑({s(u, v), s(v, x), s(u, x)} : Finset (Sym2 (Fin n)))) fun e => e.ind fun a b (h : G.Adj a b) => by
      have := h.ne
      have := H u v a b he h
      have := H v x a b hw h
      have := H u x a b hx h
      simp; grind
    have := Finset.card_le_three (a := s(u, v)) (b := s(v, x)) (c := s(u, x))
    have := (one_lt_ncard_iff (s := G.neighborSet u)).2 ⟨v, x, he, hx, hw.ne⟩
    have := hG u
    rw [ncard_coe_finset] at *
    omega
  · by_contra
    let G := starGraph (0 : Fin (d + 1))
    obtain ⟨u, v, w, x, h, k, l⟩ := hm _ G (fun v => by
      have := G.degree_lt_card_verts v
      rw [← coe_neighborFinset, ncard_coe_finset, card_neighborFinset_eq_degree]
      simp at this; omega) (by
      have := (show G.IsTree from isTree_starGraph 0).card_edgeFinset
      rw [← coe_edgeFinset, ncard_coe_finset]
      rw [Fintype.card_fin] at this; omega)
    simp [G, starGraph_adj, Order.one_le_iff_ne_zero] at *
    grind
