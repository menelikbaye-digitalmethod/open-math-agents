import FormalConjectures.ErdosProblems.«1182»

/-!
# Chvatal's theorem for a triangle and a tree: R(K_3, T) = 2n - 1

Upper bound. Induct on the tree inside a fixed triangle-free `C` on `2n - 1` vertices: delete a leaf `v` with
neighbour `u`, and embed the rest in the complement by `f`. At least as many vertices as the tree has lie outside
the range of `f` (injection `g`). If `f u` is `C`-adjacent to all of `g`, these vertices are `C`-independent
(no triangle), so `g` itself embeds the tree in the complement; otherwise some `g w` extends `f` to `v`.
This is new here: the incumbent split on whether some vertex has degree at least `n`, and embedded the tree greedily
through a separate lemma about graphs with an expansion property.

Lower bound. Colour `Fin N`, `N < 2n - 1`, by parity: three vertices cannot have pairwise distinct parities, and
a tree in the complement has constant parity, so halving injects it in `Fin (n - 1)`.

Reused from the incumbent (which credits no author by name): the split through `IsLeast.csInf_eq`; leaf removal by
`exists_vert_degree_one_of_nontrivial`, `degree_eq_one_iff_existsUnique_adj` and
`induce_compl_singleton_of_degree_eq_one`; extension of the copy by an `if`, with its `split_ifs`/`grind` proofs;
the triangle test `not_cliqueFree_iff_top_isContained` and the fact that a neighbourhood in a triangle-free graph is
independent, giving a clique in the complement; the two-part `comap` colouring of `⊤`, with the walk induction showing
that the part is constant on the tree and the counting by `Fin.le_of_injective`.
-/

open SimpleGraph Set Function Fintype

theorem OMA.solution : type_of% @Erdos1182.erdos_1182.variants.chvatal := by
  classical
  intro n T hT
  refine IsLeast.csInf_eq ⟨fun C => or_iff_not_imp_left.2 fun h => induction_subsingleton_or_nontrivial
    (P := fun A _ => ∀ G : SimpleGraph A, card A ≤ n → G.IsTree → G ⊑ Cᶜ) _
    (fun _ _ _ G _ _ => Subsingleton.elim ⊥ G ▸ bot_isContained_iff_card_le.2 (by simp; omega))
    (fun A _ _ ih G _ t => ?_) T (by simp) hT, fun N H => ?_⟩
  · obtain ⟨v, d⟩ := t.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, e, _⟩ := degree_eq_one_iff_existsUnique_adj.1 d
    have c := @card_subtype_lt A _ (· ≠ v) _ v (· rfl)
    obtain ⟨⟨f, i⟩⟩ := ih _ c _ (by omega) ⟨t.1.induce_compl_singleton_of_degree_eq_one d, t.2.induce _⟩
    obtain ⟨g⟩ := Embedding.nonempty_of_card_le (α := A) (β := ↥(range f)ᶜ)
      (by rw [card_compl_set, card_range_of_injective i, card_fin]; omega)
    have p := Subtype.val_injective.comp g.2
    obtain k | ⟨w, _⟩ := forall_or_exists_not fun a => C.Adj (f ⟨u, e.ne'⟩) (g a)
    · exact ⟨⟨(g ·), fun q => ⟨p.ne q.ne, fun r =>
        h ((not_cliqueFree_iff_top_isContained 3).1 fun j => j _ (is3Clique_triple_iff.2 ⟨k _, k _, r⟩))⟩⟩, p⟩
    · exact ⟨⟨fun a => if h : a = v then g w else f ⟨a, h⟩, fun q => by split_ifs <;> first | exact f.2 q | grind [Adj.symm, compl_adj]⟩, fun a b q => by
        dsimp at q; grind [(g w).2]⟩
  · by_contra!
    rcases H (.comap (·.1 % 2) ⊤) with ⟨⟨f, _⟩⟩ | ⟨⟨f, p⟩⟩
    · have a := @f.2
      simp [Fin.forall_fin_succ] at a
      omega
    · have k i j : (f i).1 % 2 = (f j).1 % 2 := by
        induction (hT.1.1 i j).some
        rfl
        exact (not_not.1 (f.2 ‹_›).2).trans ‹_›
      have := Fin.le_of_injective (n := n - 1) (⟨f · / 2, by omega⟩)
        fun i j h => p (by grind)
      omega
