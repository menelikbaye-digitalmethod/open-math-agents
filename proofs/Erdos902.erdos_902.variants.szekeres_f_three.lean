import FormalConjectures.ErdosProblems.«902»

/-!
f(3) = 19 (Szekeres and Szekeres).

Upper bound: the Paley tournament on 19 vertices, with its adjacency written as (b - a)^9 = 1 (Euler's criterion)
instead of a list of residues. Reused from the incumbent: the Paley witness, the kernel `decide` checks of the
tournament axioms, and the reduction by translation to triples containing 0 (here a finite check over the two
differences).

Lower bound: a single double counting lemma. If every vertex has more than t in-neighbours inside S, then S has at
least 2t + 3 elements; otherwise the arcs inside S, counted from both ends, would be strictly more numerous than
themselves. Applying it to the in-neighbourhood of a vertex (t = 3) and then to all vertices (t = 8) gives
3 < d(u,v), 8 < d(u), 18 < m. This replaces the incumbent's induction over vertex types and its pair sum.
Reused from the incumbent: the idea of bounding common in-neighbourhoods of two, one and no vertices by counting
arcs, padding a set of at most 3 vertices to exactly 3, and the base step (if u, v have at most 3 common dominators,
x dominates them all and y dominates x, u, v, which contradicts asymmetry of the arc xy).
-/
open Finset

theorem OMA.solution : type_of% @Erdos902.erdos_902.variants.szekeres_f_three :=
  IsLeast.csInf_eq ⟨⟨by decide, ⟨fun a b => (b - a) ^ 9 = 1⟩,
    ⟨by decide +kernel, by decide +kernel⟩, fun E h => by
      obtain ⟨a, b, c, _, _, _, rfl⟩ := card_eq_three.1 h
      let ⟨x, _⟩ := (by decide +kernel : ∀ a b : Fin 19, ∃ x : Fin 19,
        x ^ 9 = 1 ∧ (x + a) ^ 9 = 1 ∧ (x + b) ^ 9 = 1) (b - a) (c - a)
      have k : ∀ e ∈ ({a, b, c} : Finset _), (e - (a - x)) ^ 9 = 1 := by
        simp_all [sub_sub_eq_add_sub, add_comm, add_sub_assoc]
      exact ⟨a - x, fun m => absurd (k _ m) (by simp; decide), k⟩⟩, fun m ⟨hm, G, ht, hS⟩ => by
    classical
    have d (A : Finset (Fin m)) (h : #A ≤ 3) : ∃ v, ∀ a ∈ A, G.Adj v a :=
      let ⟨B, k, l⟩ := exists_superset_card_eq h (by simpa)
      let ⟨v, _, e⟩ := hS B l
      ⟨v, fun a n => e a (k n)⟩
    have s (S : Finset (Fin m)) t (h : ∀ v, t < #{x ∈ S | G.Adj x v}) : 2 * t + 3 ≤ #S := by
      by_contra! k
      refine (card_nsmul_lt_card_nsmul_of_lt_of_le (fun a b => G.Adj b a)
        (card_pos.1 (by grind [h ⟨0, by omega⟩])) (fun a _ => h a) fun b n => ?_).false
      have := card_filter_add_card_filter_not (s := S) (G.Adj · b)
      have : #{x ∈ S | G.Adj b x} < #{x ∈ S | ¬G.Adj x b} :=
        card_lt_card ⟨fun x => by grind [ht.1 b, ht.2 b], fun q => by grind [ht.1 b, q (mem_filter.2 ⟨n, ht.1 b⟩)]⟩
      grind [bipartiteBelow, h b]
    simpa using s univ 8 fun u => s _ 3 fun v => by
      by_contra! k
      let ⟨x, p⟩ := d _ k
      let ⟨y, q⟩ := d {x, u, v} card_le_three
      simp at p q
      grind [ht.1 x, ht.2 x y]⟩
