import FormalConjectures.ErdosProblems.«596»
/-!
An Erdős–Hajnal exceptional pair: `(K₂,₂, P₄)` (`completeBipartiteGraph Bool Bool`, i.e. `C₄`, and `pathGraph 4`).
Credit: @JaviSoto (incumbent proof with the pair `(C₄, C₆)`).

Finite colors. On `Fin 2 × F × F`, `F = ZMod p` with prime `p > 2n`, join `(s, a, b)` and `(s', c, d)` when `s ≠ s'`
and `a c = b + d` (affine point-line incidence; the `K₂,₂`-freeness is the product identity of the incumbent's
`incidence_free`). An edge colour class without a `P₄` has, for every edge `v w`, `v` or `w` as the end whose only
neighbour of that colour is the other end. So the map `(b, w, i) ↦` the edge from `w` (resp. into `w`) to the chosen
colour-`i` neighbour is onto the `|V| p` directed edges, giving `|V| p ≤ 2 |V| n`.

Countable colors. Adapted from our proof of the sibling `C4_free_countable_escape` (which credits @JaviSoto), reused:
the induction on cardinality, the unique common neighbour, closures of initial segments of a well-order of initial
type (`FirstOrder.Language.Substructure.closure`, `lift_card_closure_le`, `mk_Iic_lt`), rank as the first stage,
at most one lower-rank neighbour, and the split into small rank classes. New: the recursion now gives maps `N n` with
every edge `x y` satisfying `N n x = y, N n y = y` (or the symmetric case), i.e. a countable cover by star forests;
the lower-rank neighbour edges are split in two star forests by the parity `c` along the lower-neighbour chain. A star
forest has no `P₄`; the colouring is `disjointed` of the star-forest graphs.
-/

open Cardinal Set SimpleGraph FirstOrder.Language.Substructure Encodable
open Classical (epsilon epsilon_spec)

def c {W} [LT W] [WellFoundedLT W] (r f : W → W) (x : W) : Prop := ∃ _ : r (f x) < r x, ¬c r f (f x)
termination_by wellFounded_lt.wrap (r x)

theorem K {W : Type} (G : SimpleGraph W) (h : (completeBipartiteGraph Bool Bool).Free G) :
    ∃ N : ℕ → W → W, ∀ x y, G.Adj x y → ∃ n, N n x = y ∧ N n y = y ∨ N n y = x ∧ N n x = x := by
  classical
  obtain w | w := le_or_gt #W ℵ₀
  · have := @ofCountable W (mk_le_aleph0_iff.1 w)
    exact ⟨fun n x => (decode n).getD x, fun x y _ => ⟨encode y, by simp⟩⟩
  have := mk_ne_zero_iff.1 w.ne_bot
  let P {n} (v : Fin n → W) z := ∀ i, G.Adj (v i) z
  have u {x y z} (p : G.Adj z x) (q : G.Adj z y) (e : x ≠ y) : epsilon (P ![x, y]) = z := by
    have t := epsilon_spec (p := P ![x, y]) ⟨z, by simp [P, p.symm, q.symm]⟩
    by_contra
    refine h ⟨⟨⟨Sum.elim (cond · x y) (cond · z (epsilon (P ![x, y]))), ?_⟩, ?_⟩⟩ <;> simp [Function.Injective] <;> grind [G.adj_comm, G.ne_of_adj, show G.Adj x _ from t 0, show G.Adj y _ from t 1]
  obtain ⟨_, _, o⟩ := exists_ord_eq_type_lt W
  let L : FirstOrder.Language := ⟨fun _ => Unit, fun _ => Empty⟩
  let _ : L.Structure W := ⟨fun _ v => epsilon (P v), nofun⟩
  let F (i : W) := closure L (Iic i)
  have M : Monotone F := fun _ _ e => closure_mono (Iic_subset_Iic.2 e)
  choose r m l using fun x => wellFounded_lt.has_min {i | x ∈ F i} ⟨x, subset_closure (by simp)⟩
  have d i : #{x | r x = i} < #W := (mk_le_mk_of_subset (t := F i) fun x e => e ▸ m x).trans_lt (by
    simpa using (lift_card_closure_le (L := L) (s := Iic i)).trans_lt (max_lt w (add_lt_of_lt w.le (by simpa using mk_Iic_lt i o w.le) (mk_le_aleph0.trans_lt w))))
  let p x z := G.Adj x z ∧ r z < r x
  let f x := epsilon (p x)
  have q {x y} (a : p x y) : f x = y := by
    by_contra e
    have b : p x (f x) := epsilon_spec ⟨y, a⟩
    have z : epsilon (P ![f x, y]) ∈ F (r (f x) ⊔ r y) := (F _).fun_mem () ![f x, y] (Fin.forall_fin_two.2 ⟨M le_sup_left (m (f x)), M le_sup_right (m y)⟩)
    rw [u b.1 a.1 e] at z
    exact l _ _ z (max_lt b.2 a.2)
  choose N H using fun i => K (G.induce {x | r x = i}) fun k => h (k.trans ⟨Copy.induce ..⟩)
  let A n x := if n < 2 then if c r f x ↔ n = 0 then f x else x else N (r x) (n - 2) ⟨x, rfl⟩
  have j {x y} (a : p x y) : ∃ n, A n x = y ∧ A n y = y := ⟨if c r f x then 0 else 1, by grind [c, q a, a.2]⟩
  have S n i x e : A (n + 2) x = N i n ⟨x, e⟩ := by cases e; simp [A]
  refine ⟨A, fun x y g => ?_⟩
  obtain e | e | e := lt_trichotomy (r x) (r y)
  · exact (j ⟨g.symm, e⟩).imp fun _ => .inr
  · obtain ⟨n, k⟩ := H (r x) ⟨x, rfl⟩ ⟨y, e.symm⟩ g
    exact ⟨n + 2, by simpa [S _ _ _ e.symm, S _ _ x rfl, Subtype.ext_iff] using k⟩
  · exact (j ⟨g, e⟩).imp fun _ => .inl
termination_by #W
decreasing_by all_goals apply d

theorem OMA.solution : type_of% @Erdos596.erdos_596.variants.exists_exceptional := by
  refine ⟨Bool ⊕ Bool, Fin 4, inferInstance, inferInstance, completeBipartiteGraph Bool Bool, pathGraph 4, fun n _ => ?_, fun W G h => ?_⟩
  · obtain ⟨p, l, h⟩ := Nat.exists_infinite_primes (2 * n + 1)
    have := Fact.mk h
    let V := Fin 2 × ZMod p × ZMod p
    let G : SimpleGraph V := ⟨fun a b => a.1 ≠ b.1 ∧ a.2.1 * b.2.1 = a.2.2 + b.2.2, ⟨by grind⟩, ⟨by grind⟩⟩
    refine ⟨V, G, fun ⟨f⟩ => ?_, fun C e => ?_⟩
    · have R {A B C D} (a : G.Adj A C) (b : G.Adj A D) (c : G.Adj B C) (d : G.Adj B D) : A = B ∨ C = D := by
        obtain e | e := mul_eq_zero.1 (by grind : (A.2.1 - B.2.1) * (C.2.1 - D.2.1) = 0)
        · left; ext <;> grind
        · right; ext <;> grind
      have t i j : G.Adj (f (.inl i)) (f (.inr j)) := f.toHom.map_adj (by simp)
      exact (R (t true true) (t true false) (t false true) (t false false)).elim (f.injective.ne (by simp)) (f.injective.ne (by simp))
    · by_contra! z
      let N i w := epsilon ((C i).Adj w)
      have s : Function.Surjective fun (⟨b, w, i⟩ : Bool × V × Fin n) => cond b (w, (N i w).2.1) (N i w, w.2.1) := by
        intro ⟨v, t⟩
        by_contra! A
        obtain ⟨w, g, o⟩ : ∃ w, G.Adj v w ∧ w.2.1 = t := ⟨(v.1 + 1, t, v.2.1 * t - v.2.2), by simp [G]⟩
        rw [e.1, iSup_adj] at g
        obtain ⟨i, g⟩ := g
        have a := epsilon_spec ⟨_, g⟩
        have b := epsilon_spec ⟨_, g.symm⟩
        have k : C i ≤ G := e.1 ▸ le_iSup C i
        have := A (true, v, i)
        have := A (false, w, i)
        refine (z i).false ⟨⟨![N i w, w, v, N i v], ?_⟩, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] <;> grind [(C i).adj_comm, (k g).1, (k a).1, (k b).1]
      have := Fintype.card_le_of_surjective _ s
      simp [V] at this
      nlinarith [mul_pos h.pos h.pos]
  · obtain ⟨N, H⟩ := K G h
    let g n := G ⊓ fromRel fun x y => N n x = y ∧ N n y = y
    refine ⟨disjointed g, ⟨?_, disjoint_disjointed _⟩, fun j ⟨f⟩ => ?_⟩
    · rw [iSup_disjointed]
      ext x y
      simp [g]
      grind [H x y, G.ne_of_adj]
    · have t i k e : (g j).Adj (f i) (f k) := disjointed_le g j (f.toHom.map_adj e)
      have a := t 0 1
      have b := t 1 2
      have c := t 2 3
      have x : f 0 ≠ f 2 := f.injective.ne (by simp)
      have y : f 1 ≠ f 3 := f.injective.ne (by simp)
      simp [g, pathGraph_adj] at a b c
      grind
