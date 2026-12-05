import FormalConjectures.ErdosProblems.«111»

/-!
# The linear edge-deletion bound for Erdős Problem 111

If finite sets D m met every obstruction (a vertex set with no proper 2-coloring) of size at most m,
compactness would 2-color the complement of their countable union, giving a countable coloring. So for
some m there is a sequence of pairwise disjoint obstructions of size at most m. Any n / (m + 1) of them
fit in a set of n vertices, and each contains its own deleted edge.

Reused from the incumbent proof: the overall strategy, namely the blocking sets D m with the Rado selection
compactness argument and countable coloring of their union, disjoint small obstructions, infinitude of V
and padding to an n-vertex set W, the empty subgraph showing that the distance is attained, boundedness of the
distances for the supremum, and the closing estimate with n / (m + 1).
Changed here: obstructions are stated by colorings of V, the disjoint sequence comes from
`exists_seq_of_forall_finset_exists'`, deleted edges are counted by a direct injection (replacing the packing
induction and the endpoint cover, with constant 2 instead of 4), compactness is applied once on V,
and all helper lemmas and the extra import are dropped.
-/

open Finset

theorem OMA.solution : type_of% @Erdos111.erdos_111.variants.lower_bound := by
  classical
  intro V G g
  obtain ⟨m, h⟩ : ∃ m, ∀ D : Finset V, ∃ S, (#S ≤ m ∧ ∀ c : V → Fin 2,
      ∃ v ∈ S, ∃ w ∈ S, G.Adj v w ∧ c v = c w) ∧ Disjoint D S := by
    by_contra! h
    choose D h using h
    let U := ⋃ m, (D m : Set V)
    obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1
      (Set.countable_iUnion fun m => (D m).countable_toSet)
    have q (t : Finset V) : ∃ c : V → Fin 2, ∀ v ∈ t, ∀ w ∈ t, v ∉ U → w ∉ U → G.Adj v w → c v ≠ c w := by
      by_contra! q
      exact h _ {x ∈ t | x ∉ U} ⟨le_rfl, fun c => by grind [q c]⟩ (disjoint_right.2 fun x y z =>
        (mem_filter.1 y).2 (Set.mem_iUnion_of_mem _ z))
    choose c q using q
    obtain ⟨d, p⟩ := rado_selection c
    have : G.chromaticCardinal ≤ Cardinal.mk ℕ := csInf_le' ⟨ℕ, rfl,
      ⟨fun v => if v ∈ U then f v + 2 else d v, fun {v w} a => by
        have := p {v, w}
        have := a.ne
        have := @i v
        simp only [SimpleGraph.top_adj]
        grind⟩⟩
    simp [g] at this
  obtain ⟨S, s, d⟩ := exists_seq_of_forall_finset_exists' _ Disjoint fun s _ =>
    by simpa [Finset.disjoint_sup_left] using h (s.sup id)
  use (↑(2 * (m + 1)))⁻¹, by positivity
  filter_upwards [Filter.eventually_gt_atTop m] with n o
  have q (X : Set V) := Nat.sInf_mem (s := {k | ∃ H ≤ G.induce X, H.IsBipartite ∧
    ((G.induce X).edgeSet \ H.edgeSet).ncard = k}) ⟨_, ⊥, bot_le, ⟨⟨fun _ => 0, nofun⟩⟩, rfl⟩
  have : Infinite V := by
    by_contra y
    have := fintypeOfNotInfinite y
    obtain ⟨S, ⟨_, a⟩, b⟩ := h univ
    grind [a 0, disjoint_left]
  obtain ⟨W, l, r⟩ := Infinite.exists_superset_card_eq ((range (n / (m + 1))).biUnion S) n
    ((card_biUnion_le_card_mul _ _ (m + 1) (by grind)).trans
      (by simpa using Nat.div_mul_le_self n _))
  have : n / (m + 1) ≤ Erdos111.hG G n := by
    trans Erdos111.bipartiteDistance (G.induce (W : Set V))
    · obtain ⟨H, _, ⟨C⟩, h⟩ := q W
      have x (i : Fin (n / (m + 1))) : ∃ e : ↥((G.induce (W : Set V)).edgeSet \ H.edgeSet),
          ∀ a ∈ e.1, a.1 ∈ S i := by
        obtain ⟨v, a, w, b, c, e⟩ := (s i).2 fun v => if h : v ∈ W then C ⟨v, h⟩ else 0
        have y := (subset_biUnion_of_mem S (mem_range.2 i.2)).trans l
        exact ⟨⟨s(⟨v, y a⟩, ⟨w, y b⟩), c, fun z => C.valid z (by simpa [y a, y b] using e)⟩, by simp [a, b]⟩
      choose e x using x
      exact (Nat.card_fin _).ge.trans ((Nat.card_le_card_of_injective e fun i j k =>
        Fin.ext (d.eq fun t => disjoint_left.1 t (x i _ (Sym2.out_fst_mem _))
          (k ▸ x j _ (Sym2.out_fst_mem _)))).trans h.le)
    · refine le_csSup ⟨n * n, ?_⟩ ⟨W, by simp [r], rfl⟩
      rintro _ ⟨X, rfl, rfl⟩
      have := (Set.finite_of_ncard_pos (s := X) (by omega)).to_subtype
      obtain ⟨H, _, _, h⟩ := q X
      exact h.ge.trans (((Set.ncard_le_card _).trans
        (Nat.card_le_card_of_surjective _ Quot.mk_surjective)).trans (Nat.card_prod X X).le)
  rw [inv_mul_le_iff₀ (by positivity)]
  norm_cast
  nlinarith [Nat.div_pos o m.succ_pos, Nat.lt_div_mul_add (a := n) m.succ_pos]
