import FormalConjectures.ErdosProblems.«596»
/-!
Every C₄-free graph is a countable union of graphs without a 6-cycle (Erdős–Hajnal).
Shorter version of the proof by @JaviSoto.

Argument.
1. `K`: by well-founded recursion on the cardinality of the vertex type, there are maps `N n : W → W` (`n : ℕ`)
   such that every edge `x y` satisfies `N n x = y` or `N n y = x` for some `n` (an orientation of the edges with
   countable out-degree). For countable `W` the maps enumerate `W`. Otherwise well-order `W` in its initial order
   type, close the initial segments under the common-neighbour operation, and let `r x` be the first stage that
   contains `x`. A vertex has at most one neighbour of smaller rank: `N 0` picks it. Inside a rank class, which has
   smaller cardinality, use the recursion for `N (n+1)`.
2. Color an edge, with ends `min < max` in some linear order, by `n` and the truth value of `N n min = max`. In a
   monochromatic 6-cycle either the minimal or the maximal vertex gets two different images under one `N n`.

Reused from the incumbent of @JaviSoto: the induction on cardinality; the common-neighbour operation, and the proof
that common neighbours are unique (explicit 4-cycle `![x, u, y, v]` checked by `fin_cases`); closures of initial
segments of a well-order of initial type, with `mk_Iic_lt`, monotonicity, the rank as the first stage, and the fact
that two lower-rank vertices generate at most lower rank; the split by rank and its use of small rank classes; using
an extremal vertex of the 6-cycle; the edge-class graphs of a symmetric coloring and the `cycleGraph 6` adjacency
check by `decide`. New: closure and its cardinality from `FirstOrder.Language.Substructure`, countable out-degree
orientation in place of recursively joined colorings, and the direction bit in the color.
-/

open Cardinal Set SimpleGraph FirstOrder.Language.Substructure Encodable
open Classical (epsilon epsilon_spec)

theorem K {W : Type} (G : SimpleGraph W) (h : (cycleGraph 4).Free G) :
    ∃ N : ℕ → W → W, ∀ x y, ∃ n, G.Adj x y → N n x = y ∨ N n y = x := by
  by_cases o : Countable W
  · have := ofCountable W
    exact ⟨fun n x => (decode n).getD x, fun x y => ⟨encode y, by simp⟩⟩
  have u {x y u v} (p : G.Adj x u) (q : G.Adj y u) (s : G.Adj x v) (t : G.Adj y v) (e : x ≠ y) : u = v := by
    by_contra
    refine h ⟨⟨⟨![x, u, y, v], ?_⟩, ?_⟩⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [cycleGraph_adj] <;> grind [G.adj_comm, G.ne_of_adj]
  rw [not_countable_iff] at o
  have w := aleph0_lt_mk (α := W)
  obtain ⟨_, _, o⟩ := exists_ord_eq_type_lt W
  let L : FirstOrder.Language := ⟨fun _ => Unit, fun _ => Empty⟩
  let _ : L.Structure W := ⟨fun _ v => epsilon fun z => ∀ i, G.Adj (v i) z, nofun⟩
  let F (i : W) := closure L (Iic i)
  have M : Monotone F := fun _ _ e => closure_mono (Iic_subset_Iic.2 e)
  choose r m l using fun x => wellFounded_lt.has_min {i | x ∈ F i} ⟨x, subset_closure (by simp)⟩
  have c i : #{x | r x = i} < #W := (mk_le_mk_of_subset (t := F i) fun x e => e ▸ m x).trans_lt (by
    simpa using (lift_card_closure_le (L := L) (s := Iic i)).trans_lt (max_lt w (add_lt_of_lt w.le (by simpa using mk_Iic_lt i o w.le) (mk_le_aleph0.trans_lt w))))
  let p x z := G.Adj x z ∧ r z < r x
  have q {x y} (a : p x y) : epsilon (p x) = y := by
    by_contra e
    have b : p x (epsilon (p x)) := epsilon_spec ⟨y, a⟩
    set s := epsilon (p x)
    obtain ⟨o, t, z⟩ : ∃ o, (∀ i, G.Adj (![s, y] i) o) ∧ o ∈ F (r s ⊔ r y) := ⟨_, epsilon_spec (⟨x, Fin.forall_fin_two.2 ⟨b.1.symm, a.1.symm⟩⟩ : ∃ z, ∀ i, G.Adj (![s, y] i) z), (F _).fun_mem () ![s, y] (Fin.forall_fin_two.2 ⟨M le_sup_left (m s), M le_sup_right (m y)⟩)⟩
    cases u b.1.symm a.1.symm (t 0) (t 1) e
    exact l _ _ z (max_lt b.2 a.2)
  choose N H using fun i => K (G.induce {x | r x = i}) fun k => h (k.trans ⟨Copy.induce ..⟩)
  refine ⟨fun n x => n.casesOn (epsilon (p x)) fun n => N (r x) n ⟨x, rfl⟩, fun x y => ?_⟩
  obtain e | e | e := lt_trichotomy (r x) (r y)
  · exact ⟨0, fun g => .inr (q ⟨g.symm, e⟩)⟩
  · obtain ⟨n, k⟩ := H (r x) ⟨x, rfl⟩ ⟨y, e.symm⟩
    exact ⟨n + 1, fun g => (k g).imp (congrArg Subtype.val) fun k => by convert congrArg Subtype.val k using 2 <;> grind⟩
  · exact ⟨0, fun g => .inl (q ⟨g, e⟩)⟩
termination_by #W
decreasing_by all_goals apply c

theorem OMA.solution : type_of% @Erdos596.erdos_596.variants.C4_free_countable_escape := by
  intro W G h
  obtain ⟨_, _⟩ := exists_ord_eq_type_lt W
  choose N n H using K G h
  let c (e : Sym2 W) := encode (n e.inf e.sup, N (n e.inf e.sup) e.inf = e.sup)
  refine ⟨fun j => G ⊓ fromEdgeSet (c ⁻¹' {j}), ⟨by ext; simpa using G.ne_of_adj, fun i j e => disjoint_iff_inf_le.2 fun _ => by simp; grind⟩, ?_⟩
  rintro j ⟨f⟩
  obtain ⟨a, A⟩ := Finite.exists_max f
  obtain ⟨b, B⟩ := Finite.exists_min f
  have d i l (e : (cycleGraph 6).Adj i l) : G.Adj (f i) (f l) ∧ c s(f i, f l) = j := (f.toHom.map_adj e).imp_right And.left
  have D i := And.intro (d i (i + 1) (by decide +revert)) (d i (i - 1) (by decide +revert))
  have t i : f (i + 1) ≠ f (i - 1) := f.injective.ne (by decide +revert)
  have p := D a
  have q := D b
  simp [c, A, B, -encode_prod_val] at p q
  grind [G.adj_comm, encode_injective]
