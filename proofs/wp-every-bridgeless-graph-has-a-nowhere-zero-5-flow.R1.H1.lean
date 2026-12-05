import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1
import Mathlib

/-!
# A 4-edge-connected graph has a nowhere-zero 5-flow

Credit: @mht77

This proves step `H1` of `wp-every-bridgeless-graph-has-a-nowhere-zero-5-flow.R1`: a finite
simple graph that is 4-edge-connected (Mathlib's `SimpleGraph.IsEdgeConnected`) has a
nowhere-zero 5-flow, in the encoding of the statement file by an antisymmetric function
`f : V → V → ℤ`. The flow constructed is Jaeger's nowhere-zero 4-flow.

Literature. These are known theorems; this file is a formalization, not new mathematics.
Jaeger's theorem: F. Jaeger, Flows and generalized coloring theorems in graphs, J. Combin. Theory
Ser. B 26 (1979) 205-216. It rests on the tree-packing theorem of C. St. J. A. Nash-Williams,
Edge-disjoint spanning trees of finite graphs, J. London Math. Soc. 36 (1961) 445-450, and
W. T. Tutte, On the problem of decomposing a graph into n connected factors, J. London Math.
Soc. 36 (1961) 221-230, in the form that a 4-edge-connected multigraph has two edge-disjoint
spanning trees. Source read: R. Diestel, Graph Theory, Theorem 2.4.1, Corollary 2.4.2,
Theorem 2.4.4 with Lemma 2.4.5 (the packing-covering theorem of Bowler and Carmesin with its
exchange chains), Proposition 6.4.4 (Jaeger), Proposition 6.4.5 (i) and Theorem 6.3.3 (Tutte).

What is formalized is not Diestel's proof verbatim but a tree-free variant of his exchange-chain
argument, for two edge sets only.

* Spanning trees are replaced by connected spanning edge sets (`Conn`), and `f` lies on the
  fundamental cycle of `e` by the exchange relation `X T f e`: `f ∈ T`, `e ∉ T` and `T - f + e`
  is connected. Exchange chains (`Ch`) are as in Diestel.
* `swap` replaces the invariant of Lemma 2.4.5 that fundamental cycles survive an exchange, and
  `improve` is that lemma for two sets: an edge of both sets that starts an exchange chain
  allows to enlarge the union while keeping both sizes.
* `two_conn`: choose connected sets `T1`, `T2` minimising
  `(2 |E| + 1) |T1 ∩ T2| + |T1| + |T2|`, and let `D` be the set of edges that start an exchange
  chain. No edge of `D` lies in both sets (`improve`), and the ends of an edge of `D` are joined
  inside `T1 ∩ D` and inside `T2 ∩ D` (`nonbridge`). If `D` joins all vertices, `T1 ∩ D` and
  `T2 ∩ D` are disjoint and connected. Otherwise minimality makes each `Ti` use fewer edges
  between the classes of `D` than there are classes (`shrink`), every edge between two classes
  lies in `T1 ∪ T2`, and counting the edges leaving each class contradicts
  4-edge-connectivity (`count_contra`). This replaces Theorem 2.4.4 and Corollary 2.4.2.
* `exists_circ`: a connected edge set `T` carries an integer circulation equal to 1 off `T`
  (the sum of the fundamental cycles of the chords, obtained here by a spanning argument).
* `exists_pm`: an integer circulation is congruent modulo 2 to a circulation with values in
  `{1, -1, 0}`. This is Tutte's Theorem 6.3.3 for k = 2, proved as in Diestel by pushing flow
  back, one edge at a time.
* `core`, `four_flow`: the two circulations `φ1`, `φ2` obtained from `T1`, `T2` have supports
  covering all edges, and `φ1 + 2 φ2` is a nowhere-zero 4-flow. This is the form of Jaeger's
  argument through two even subgraphs (Diestel, Proposition 6.4.5 (i)); Tutte's theorem for
  k = 4 is not needed.

The simple graph is treated as a multigraph on its own edge set: `tl` and `hd` orient every edge
arbitrarily, `simple_h4` transfers 4-edge-connectivity, and `toFun` turns an edge function into
the antisymmetric function of the statement (`simple_flow`).
-/

namespace OMA.Jaeger4

variable {V E : Type}

/-- `x` and `y` are the two ends of some edge of `S`. -/
def Adj (tail head : E → V) (S : Set E) (x y : V) : Prop :=
  ∃ e ∈ S, (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)

/-- `x` and `y` are joined by a walk all of whose edges lie in `S`. -/
def Jn (tail head : E → V) (S : Set E) (x y : V) : Prop :=
  Relation.ReflTransGen (Adj tail head S) x y

/-- The edge set `S` joins any two vertices. -/
def Conn (tail head : E → V) (S : Set E) : Prop := ∀ u w : V, Jn tail head S u w

lemma jn_refl {tail head : E → V} {S : Set E} {x : V} : Jn tail head S x x :=
  Relation.ReflTransGen.refl

lemma rtg_mono {α : Type} {r p : α → α → Prop} (h : ∀ a b, r a b → p a b) {x y : α}
    (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen p x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

lemma rtg_lift {α β : Type} {r : α → α → Prop} {p : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → p (f a) (f b)) {x y : α}
    (hxy : Relation.ReflTransGen r x y) : Relation.ReflTransGen p (f x) (f y) := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

lemma jn_symm {tail head : E → V} {S : Set E} {x y : V} (h : Jn tail head S x y) :
    Jn tail head S y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨e, he, h⟩ := hbc
    exact Relation.ReflTransGen.head ⟨e, he, h.symm⟩ ih

lemma jn_trans {tail head : E → V} {S : Set E} {x y z : V} (h1 : Jn tail head S x y)
    (h2 : Jn tail head S y z) : Jn tail head S x z := Relation.ReflTransGen.trans h1 h2

lemma jn_mono {tail head : E → V} {S S' : Set E} (hS : S ⊆ S') {x y : V}
    (h : Jn tail head S x y) : Jn tail head S' x y :=
  rtg_mono (fun _ _ ⟨e, he, h⟩ => ⟨e, hS he, h⟩) h

lemma jn_edge {tail head : E → V} {S : Set E} {e : E} (he : e ∈ S) :
    Jn tail head S (tail e) (head e) :=
  Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩

lemma conn_mono {tail head : E → V} {S S' : Set E} (hS : S ⊆ S') (h : Conn tail head S) :
    Conn tail head S' := fun u w => jn_mono hS (h u w)

/-- A walk from inside `A` to outside `A` has a step leaving `A`. -/
lemma exists_leave {R : V → V → Prop} {A : V → Prop} {u w : V}
    (h : Relation.ReflTransGen R u w) (hu : A u) (hw : ¬ A w) :
    ∃ x y, A x ∧ ¬ A y ∧ R x y := by
  induction h with
  | refl => exact absurd hu hw
  | @tail b c _ hbc ih =>
    by_cases hb : A b
    · exact ⟨b, c, hb, hw, hbc⟩
    · exact ih hb

/-- In a connected edge set, after deleting `f` every vertex is still joined to an end of `f`. -/
lemma sides {tail head : E → V} {H : Set E} (hH : Conn tail head H) {f : E} (v : V) :
    Jn tail head (H \ {f}) (tail f) v ∨ Jn tail head (H \ {f}) (head f) v := by
  have h := hH (tail f) v
  induction h with
  | refl => exact Or.inl jn_refl
  | @tail b c _ hbc ih =>
    obtain ⟨g, hg, hends⟩ := hbc
    by_cases hgf : g = f
    · subst hgf
      rcases hends with ⟨_, h2⟩ | ⟨h1, _⟩
      · subst h2
        exact Or.inr jn_refl
      · subst h1
        exact Or.inl jn_refl
    · have hstep : Jn tail head (H \ {f}) b c :=
        Relation.ReflTransGen.single ⟨g, ⟨hg, hgf⟩, hends⟩
      exact ih.imp (fun h => jn_trans h hstep) (fun h => jn_trans h hstep)

/-- The exchange lemma: if `f` is not a bridge of `H`, `f'` is a bridge of `H`, and `e'`
reconnects `H - f'`, then `f` is still not a bridge of `H - f' + e'`. -/
lemma swap {tail head : E → V} {H : Set E} {f f' e' : E} (hf : f ∈ H)
    (he' : e' ∉ H) (h1 : Conn tail head (H \ {f}))
    (h2 : ¬ Conn tail head (H \ {f'})) (h3 : Conn tail head (insert e' (H \ {f'}))) :
    Conn tail head ((insert e' (H \ {f'})) \ {f}) := by
  have hH : Conn tail head H := conn_mono (fun _ hx => hx.1) h1
  have hab : ¬ Jn tail head (H \ {f'}) (tail f') (head f') := by
    intro hab
    apply h2
    have key : ∀ v, Jn tail head (H \ {f'}) (tail f') v := fun v =>
      (sides hH v).elim id (fun h => jn_trans hab h)
    exact fun u w => jn_trans (jn_symm (key u)) (key w)
  have h1' : ∀ v, Jn tail head ((H \ {f}) \ {f'}) (tail f') v ∨
      Jn tail head ((H \ {f}) \ {f'}) (head f') v := fun v => sides h1 v
  have hs : ∀ v, Jn tail head (H \ {f'}) (tail f') v ∨ Jn tail head (H \ {f'}) (head f') v :=
    fun v => sides hH v
  have hsub1 : (H \ {f}) \ {f'} ⊆ H \ {f'} := fun x hx => ⟨hx.1.1, hx.2⟩
  have hsub2 : (H \ {f}) \ {f'} ⊆ (insert e' (H \ {f'})) \ {f} :=
    fun x hx => ⟨Set.mem_insert_of_mem _ ⟨hx.1.1, hx.2⟩, hx.1.2⟩
  have he'K : e' ∈ (insert e' (H \ {f'})) \ {f} :=
    ⟨Set.mem_insert _ _, fun (h : e' = f) => he' (h.symm ▸ hf)⟩
  have fin : ∀ c d : V, ((tail e' = c ∧ head e' = d) ∨ (tail e' = d ∧ head e' = c)) →
      Jn tail head (H \ {f'}) (tail f') c → Jn tail head (H \ {f'}) (head f') d →
      Conn tail head ((insert e' (H \ {f'})) \ {f}) := by
    intro c d hcd hc hd
    have hc' : Jn tail head ((H \ {f}) \ {f'}) (tail f') c := by
      rcases h1' c with h | h
      · exact h
      · exact absurd (jn_trans hc (jn_symm (jn_mono hsub1 h))) hab
    have hd' : Jn tail head ((H \ {f}) \ {f'}) (head f') d := by
      rcases h1' d with h | h
      · exact absurd (jn_trans (jn_mono hsub1 h) (jn_symm hd)) hab
      · exact h
    have hcdK : Jn tail head ((insert e' (H \ {f'})) \ {f}) c d :=
      Relation.ReflTransGen.single ⟨e', he'K, hcd⟩
    have habK : Jn tail head ((insert e' (H \ {f'})) \ {f}) (tail f') (head f') :=
      jn_trans (jn_mono hsub2 hc') (jn_trans hcdK (jn_symm (jn_mono hsub2 hd')))
    have key : ∀ v, Jn tail head ((insert e' (H \ {f'})) \ {f}) (tail f') v := fun v =>
      (h1' v).elim (fun h => jn_mono hsub2 h) (fun h => jn_trans habK (jn_mono hsub2 h))
    exact fun u w => jn_trans (jn_symm (key u)) (key w)
  have closed : (Jn tail head (H \ {f'}) (tail f') (tail e') ↔
      Jn tail head (H \ {f'}) (tail f') (head e')) → False := by
    intro hiff
    have hall : ∀ v, Jn tail head (insert e' (H \ {f'})) (tail f') v →
        Jn tail head (H \ {f'}) (tail f') v := by
      intro v hv
      induction hv with
      | refl => exact jn_refl
      | @tail b c _ hbc ih =>
        obtain ⟨g, hg, hends⟩ := hbc
        rcases Set.mem_insert_iff.1 hg with hg | hg
        · subst hg
          rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · subst h1
            subst h2
            exact hiff.1 ih
          · subst h1
            subst h2
            exact hiff.2 ih
        · exact jn_trans ih (Relation.ReflTransGen.single ⟨g, hg, hends⟩)
    exact hab (hall _ (h3 _ _))
  by_cases hc : Jn tail head (H \ {f'}) (tail f') (tail e') <;>
    by_cases hd : Jn tail head (H \ {f'}) (tail f') (head e')
  · exact (closed ⟨fun _ => hd, fun _ => hc⟩).elim
  · exact fin _ _ (Or.inl ⟨rfl, rfl⟩) hc ((hs _).resolve_left hd)
  · exact fin _ _ (Or.inr ⟨rfl, rfl⟩) hd ((hs _).resolve_left hc)
  · exact (closed ⟨fun h => absurd h hc, fun h => absurd h hd⟩).elim

/-- For `e0` outside a connected edge set `T`, the ends of `e0` are joined by edges `f` of `T`
that can be exchanged for `e0` (the edges of the fundamental cycle when `T` is a tree). -/
lemma nonbridge {tail head : E → V} {T R : Set E} (hT : Conn tail head T) (e0 : E)
    (hR : ∀ f, f ∈ T → Conn tail head (insert e0 (T \ {f})) → f ∈ R) (hRT : R ⊆ T) :
    Jn tail head R (tail e0) (head e0) := by
  by_contra hno
  have key : ∀ w, Jn tail head T (tail e0) w → Jn tail head R (tail e0) w ∨
      ∃ f ∈ T, ∃ a b, ((tail f = a ∧ head f = b) ∨ (tail f = b ∧ head f = a)) ∧
        Jn tail head R (tail e0) a ∧ ¬ Jn tail head R (tail e0) b ∧
        Relation.ReflTransGen (fun x y => ¬ Jn tail head R (tail e0) x ∧
          ¬ Jn tail head R (tail e0) y ∧ Adj tail head T x y) b w := by
    intro w hw
    induction hw with
    | refl => exact Or.inl jn_refl
    | @tail x y _ hxy ih =>
      by_cases hy : Jn tail head R (tail e0) y
      · exact Or.inl hy
      · right
        by_cases hx : Jn tail head R (tail e0) x
        · obtain ⟨g, hg, hends⟩ := hxy
          exact ⟨g, hg, x, y, hends, hx, hy, Relation.ReflTransGen.refl⟩
        · rcases ih with hx' | ⟨f, hf, a, b, hab, ha, hb, hbx⟩
          · exact absurd hx' hx
          · exact ⟨f, hf, a, b, hab, ha, hb, hbx.tail ⟨hx, hy, hxy⟩⟩
  rcases key _ (hT _ _) with h | ⟨f, hf, a, b, hab, ha, hb, hbw⟩
  · exact hno h
  · have hfR : f ∉ R := fun hfR =>
      hb (jn_trans ha (Relation.ReflTransGen.single ⟨f, hfR, hab⟩))
    have hRsub : R ⊆ T \ {f} := fun g hg => ⟨hRT hg, fun (h : g = f) => hfR (h ▸ hg)⟩
    have hbw' : Jn tail head (T \ {f}) b (head e0) := by
      refine rtg_mono ?_ hbw
      rintro x y ⟨hx, hy, g, hg, hends⟩
      refine ⟨g, ⟨hg, fun (h : g = f) => ?_⟩, hends⟩
      subst h
      rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩ <;> rcases hends with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact hx (by rw [← h3, h1]; exact ha)
      · exact hy (by rw [← h3, h1]; exact ha)
      · exact hy (by rw [← h4, h2]; exact ha)
      · exact hx (by rw [← h4, h2]; exact ha)
    have hsub : T \ {f} ⊆ insert e0 (T \ {f}) := Set.subset_insert _ _
    have hab' : Jn tail head (insert e0 (T \ {f})) a b :=
      jn_trans (jn_symm (jn_mono hsub (jn_mono hRsub ha)))
        (jn_trans (jn_edge (Set.mem_insert _ _)) (jn_symm (jn_mono hsub hbw')))
    have key2 : ∀ v, Jn tail head (insert e0 (T \ {f})) a v := by
      intro v
      rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases sides hT (f := f) v with h | h
        · rw [h1] at h
          exact jn_mono hsub h
        · rw [h2] at h
          exact jn_trans hab' (jn_mono hsub h)
      · rcases sides hT (f := f) v with h | h
        · rw [h1] at h
          exact jn_trans hab' (jn_mono hsub h)
        · rw [h2] at h
          exact jn_mono hsub h
    exact hfR (hR f hf (fun u w => jn_trans (jn_symm (key2 u)) (key2 w)))

/-- `f ∈ T` can be exchanged for `e ∉ T`: `T - f + e` is still connected. -/
def X (tail head : E → V) (T : Set E) (f e : E) : Prop :=
  f ∈ T ∧ e ∉ T ∧ Conn tail head (insert e (T \ {f}))

/-- `Ch n e`: the edge `e` starts an exchange chain of length `n` for the pair `T1`, `T2`. -/
inductive Ch (tail head : E → V) (T1 T2 : Set E) : ℕ → E → Prop
  | base (e : E) : e ∉ T1 → e ∉ T2 → Ch tail head T1 T2 0 e
  | step (n : ℕ) (e e' : E) : (X tail head T1 e e' ∨ X tail head T2 e e') →
      Ch tail head T1 T2 n e' → Ch tail head T1 T2 (n + 1) e

lemma ch_symm {tail head : E → V} {T1 T2 : Set E} {n : ℕ} {e : E}
    (h : Ch tail head T1 T2 n e) : Ch tail head T2 T1 n e := by
  induction h with
  | base e h1 h2 => exact Ch.base e h2 h1
  | step n e e' hX _ ih => exact Ch.step n e e' hX.symm ih

/-- After the first exchange of a shortest chain, the rest of the chain is still a chain. -/
lemma transfer {tail head : E → V} {S1 S2 : Set E} {e0 e1 : E} {n : ℕ}
    (hX : X tail head S1 e0 e1) (he1 : e1 ∈ S2)
    (hmin : ∀ m, m < n → ¬ Ch tail head S1 S2 m e0) :
    ∀ k e, Ch tail head S1 S2 k e → k < n →
      Ch tail head (insert e1 (S1 \ {e0})) S2 k e := by
  intro k e h
  induction h with
  | base e h1 h2 =>
    intro _
    refine Ch.base e ?_ h2
    intro h
    rcases Set.mem_insert_iff.1 h with h | h
    · exact h2 (by rw [h]; exact he1)
    · exact h1 h.1
  | step k e e' hXX hch ih =>
    intro hk
    refine Ch.step k e e' ?_ (ih (by omega))
    rcases hXX with hXX | hXX
    · left
      have hno : ¬ X tail head S1 e0 e' := fun h =>
        hmin (k + 1) hk (Ch.step k e0 e' (Or.inl h) hch)
      obtain ⟨he, he', hconn⟩ := hXX
      obtain ⟨h0, h1, hconn1⟩ := hX
      have hno' : ¬ Conn tail head (insert e' (S1 \ {e0})) := fun h => hno ⟨h0, he', h⟩
      have hee0 : e ≠ e0 := by
        rintro rfl
        exact hno' hconn
      have he'e1 : e' ≠ e1 := by
        rintro rfl
        exact hno' hconn1
      have he'e : e' ≠ e := by
        rintro rfl
        exact he' he
      have hs1 : insert e' (S1 \ {e}) ⊆ (insert e' S1) \ {e} := by
        intro x hx
        rcases Set.mem_insert_iff.1 hx with h | h
        · exact ⟨Set.mem_insert_iff.2 (Or.inl h), fun (hxe : x = e) => he'e (h ▸ hxe)⟩
        · exact ⟨Set.mem_insert_of_mem _ h.1, h.2⟩
      have hs2 : (insert e' S1) \ {e0} ⊆ insert e' (S1 \ {e0}) := by
        intro x hx
        rcases Set.mem_insert_iff.1 hx.1 with h | h
        · exact Set.mem_insert_iff.2 (Or.inl h)
        · exact Set.mem_insert_of_mem _ ⟨h, hx.2⟩
      have hs3 : insert e1 (S1 \ {e0}) ⊆ insert e1 ((insert e' S1) \ {e0}) := by
        intro x hx
        rcases Set.mem_insert_iff.1 hx with h | h
        · exact Set.mem_insert_iff.2 (Or.inl h)
        · exact Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ h.1, h.2⟩
      have hs4 : (insert e1 ((insert e' S1) \ {e0})) \ {e} ⊆
          insert e' ((insert e1 (S1 \ {e0})) \ {e}) := by
        intro x hx
        rcases Set.mem_insert_iff.1 hx.1 with h | h
        · exact Set.mem_insert_of_mem _ ⟨Set.mem_insert_iff.2 (Or.inl h), hx.2⟩
        · rcases Set.mem_insert_iff.1 h.1 with h' | h'
          · exact Set.mem_insert_iff.2 (Or.inl h')
          · exact Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨h', h.2⟩, hx.2⟩
      have he1H : e1 ∉ insert e' S1 := by
        intro h
        rcases Set.mem_insert_iff.1 h with h | h
        · exact he'e1 h.symm
        · exact h1 h
      have hsw := swap (H := insert e' S1) (f := e) (f' := e0) (e' := e1)
        (Set.mem_insert_of_mem _ he) he1H (conn_mono hs1 hconn)
        (fun h => hno' (conn_mono hs2 h)) (conn_mono hs3 hconn1)
      refine ⟨Set.mem_insert_of_mem _ ⟨he, hee0⟩, ?_, conn_mono hs4 hsw⟩
      intro h
      rcases Set.mem_insert_iff.1 h with h | h
      · exact he'e1 h
      · exact he' h.1
    · right
      exact hXX

/-- One exchange along a shortest chain, then induction. -/
lemma improve_step {tail head : E → V} [DecidableEq E] (n : ℕ)
    (IH : ∀ m, m < n + 1 → ∀ (T1 T2 : Finset E) (e0 : E), Conn tail head ↑T1 →
      Conn tail head ↑T2 → e0 ∈ T1 → e0 ∈ T2 → Ch tail head ↑T1 ↑T2 m e0 →
      ∃ T1' T2' : Finset E, Conn tail head ↑T1' ∧ Conn tail head ↑T2' ∧ T1'.card = T1.card ∧
        T2'.card = T2.card ∧ (T1 ∪ T2).card < (T1' ∪ T2').card)
    (T1 T2 : Finset E) (e0 e1 : E) (h2 : Conn tail head ↑T2)
    (he1 : e0 ∈ T1) (he2 : e0 ∈ T2) (hX : X tail head ↑T1 e0 e1)
    (hch : Ch tail head ↑T1 ↑T2 n e1)
    (hmin : ∀ m, m < n + 1 → ¬ Ch tail head ↑T1 ↑T2 m e0) :
    ∃ T1' T2' : Finset E, Conn tail head ↑T1' ∧ Conn tail head ↑T2' ∧ T1'.card = T1.card ∧
        T2'.card = T2.card ∧ (T1 ∪ T2).card < (T1' ∪ T2').card := by
  have hcoe : ((insert e1 (T1.erase e0) : Finset E) : Set E) =
      insert e1 ((T1 : Set E) \ {e0}) := by
    rw [Finset.coe_insert, Finset.coe_erase]
  have he1T1 : e1 ∉ T1 := fun h => hX.2.1 (Finset.mem_coe.2 h)
  have hc1 : Conn tail head ↑(insert e1 (T1.erase e0)) := by
    rw [hcoe]
    exact hX.2.2
  have hcard : (insert e1 (T1.erase e0)).card = T1.card := by
    rw [Finset.card_insert_of_notMem (fun h => he1T1 (Finset.mem_of_mem_erase h)),
      Finset.card_erase_add_one he1]
  by_cases he1T2 : e1 ∈ T2
  · have hun : insert e1 (T1.erase e0) ∪ T2 = T1 ∪ T2 := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ((h | ⟨_, h⟩) | h)
        · exact Or.inr (h ▸ he1T2)
        · exact Or.inl h
        · exact Or.inr h
      · rintro (h | h)
        · by_cases hx : x = e0
          · exact Or.inr (hx ▸ he2)
          · exact Or.inl (Or.inr ⟨hx, h⟩)
        · exact Or.inr h
    have hch' : Ch tail head ↑(insert e1 (T1.erase e0)) ↑T2 n e1 := by
      rw [hcoe]
      exact transfer hX (Finset.mem_coe.2 he1T2) hmin n e1 hch (Nat.lt_succ_self n)
    obtain ⟨T1', T2', hc1', hc2', hk1, hk2, hlt⟩ := IH n (Nat.lt_succ_self n) _ T2 e1 hc1 h2
      (Finset.mem_insert_self _ _) he1T2 hch'
    exact ⟨T1', T2', hc1', hc2', hk1.trans hcard, hk2, by rw [← hun]; exact hlt⟩
  · refine ⟨insert e1 (T1.erase e0), T2, hc1, h2, hcard, rfl, ?_⟩
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨e1,
      Finset.mem_union_left _ (Finset.mem_insert_self _ _), ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with h | h
      · by_cases hx0 : x = e0
        · exact Finset.mem_union_right _ (hx0 ▸ he2)
        · exact Finset.mem_union_left _
            (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hx0, h⟩))
      · exact Finset.mem_union_right _ h
    · intro h
      rcases Finset.mem_union.1 h with h | h
      · exact he1T1 h
      · exact he1T2 h

/-- Lemma 2.4.5 of Diestel for two connected edge sets: an edge of both sets that starts an
exchange chain allows to enlarge the union without changing the two sizes. -/
lemma improve {tail head : E → V} [DecidableEq E] : ∀ n, ∀ (T1 T2 : Finset E) (e0 : E),
    Conn tail head ↑T1 → Conn tail head ↑T2 → e0 ∈ T1 → e0 ∈ T2 → Ch tail head ↑T1 ↑T2 n e0 →
    ∃ T1' T2' : Finset E, Conn tail head ↑T1' ∧ Conn tail head ↑T2' ∧ T1'.card = T1.card ∧
      T2'.card = T2.card ∧ (T1 ∪ T2).card < (T1' ∪ T2').card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro T1 T2 e0 h1 h2 he1 he2 hch
    by_cases hmin : ∃ m, m < n ∧ Ch tail head ↑T1 ↑T2 m e0
    · obtain ⟨m, hm, hchm⟩ := hmin
      exact IH m hm T1 T2 e0 h1 h2 he1 he2 hchm
    · have hmin : ∀ m, m < n → ¬ Ch tail head ↑T1 ↑T2 m e0 := fun m hm h => hmin ⟨m, hm, h⟩
      cases hch with
      | base _ h _ => exact absurd (Finset.mem_coe.2 he1) h
      | step k _ e1 hX hch' =>
        rcases hX with hX | hX
        · exact improve_step k IH T1 T2 e0 e1 h2 he1 he2 hX hch' hmin
        · obtain ⟨T2', T1', hc2, hc1, hk2, hk1, hlt⟩ := improve_step k
            IH T2 T1 e0 e1 h1 he2 he1 hX (ch_symm hch')
            (fun m hm h => hmin m hm (ch_symm h))
          exact ⟨T1', T2', hc1, hc2, hk1, hk2, by
            rw [Finset.union_comm T1 T2, Finset.union_comm T1' T2']
            exact hlt⟩

/-- A connected multigraph on a nonempty finite vertex type has a connected edge set with fewer
edges than vertices. -/
lemma exists_small_conn {V' E' : Type} [Fintype V'] (tail' head' : E' → V') (r : V')
    (h : Conn tail' head' Set.univ) :
    ∃ B : Finset E', Conn tail' head' ↑B ∧ B.card + 1 ≤ Fintype.card V' := by
  classical
  have grow : ∀ m, m + 1 ≤ Fintype.card V' → ∃ (U : Finset V') (B : Finset E'),
      r ∈ U ∧ U.card = m + 1 ∧ B.card ≤ m ∧ ∀ v ∈ U, Jn tail' head' ↑B r v := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨{r}, ∅, Finset.mem_singleton_self r, by simp, by simp, fun v hv => ?_⟩
      rw [Finset.mem_singleton] at hv
      subst hv
      exact jn_refl
    | succ m ih =>
      intro hm
      obtain ⟨U, B, hr, hU, hB, hreach⟩ := ih (by omega)
      have hex : ∃ w, w ∉ U := by
        by_contra hall
        have hU' : U = Finset.univ :=
          Finset.eq_univ_iff_forall.2 (fun w => by_contra (fun hw => hall ⟨w, hw⟩))
        rw [hU', Finset.card_univ] at hU
        omega
      obtain ⟨w, hw⟩ := hex
      obtain ⟨x, y, hx, hy, e, _, hends⟩ :=
        exists_leave (A := fun v => v ∈ U) (h r w) hr hw
      refine ⟨insert y U, insert e B, Finset.mem_insert_of_mem hr, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hy, hU]
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · intro v hv
        have hsub : (↑B : Set E') ⊆ ↑(insert e B) := fun z hz =>
          Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hz))
        rcases Finset.mem_insert.1 hv with hvy | hv
        · rw [hvy]
          exact jn_trans (jn_mono hsub (hreach x hx))
            (Relation.ReflTransGen.single
              ⟨e, Finset.mem_coe.2 (Finset.mem_insert_self _ _), hends⟩)
        · exact jn_mono hsub (hreach v hv)
  have hpos : 0 < Fintype.card V' := Fintype.card_pos_iff.2 ⟨r⟩
  obtain ⟨U, B, _, hU, hB, hreach⟩ := grow (Fintype.card V' - 1) (by omega)
  have hUuniv : U = Finset.univ := Finset.eq_univ_of_card U (by rw [hU]; omega)
  refine ⟨B, fun u w => jn_trans (jn_symm (hreach u ?_)) (hreach w ?_), by omega⟩
  · rw [hUuniv]
    exact Finset.mem_univ u
  · rw [hUuniv]
    exact Finset.mem_univ w

/-- The equivalence relation: joined by edges of `D`. -/
def cls (tail head : E → V) (D : Set E) : Setoid V :=
  ⟨fun x y => Jn tail head D x y, ⟨fun _ => jn_refl, fun h => jn_symm h,
    fun h1 h2 => jn_trans h1 h2⟩⟩

lemma cls_exact {tail head : E → V} {D : Set E} {x y : V}
    (h : Quotient.mk (cls tail head D) x = Quotient.mk (cls tail head D) y) :
    Jn tail head D x y := Quotient.exact h

lemma cls_sound {tail head : E → V} {D : Set E} {x y : V} (h : Jn tail head D x y) :
    Quotient.mk (cls tail head D) x = Quotient.mk (cls tail head D) y := Quotient.sound h

/-- If `T` is connected and `T ∩ D` joins every `D`-class, then `T ∩ D` together with fewer
edges of `T` than there are classes is already connected. -/
lemma shrink {tail head : E → V} (D : Set E) (T : Finset E)
    [Fintype (Quotient (cls tail head D))]
    (hT : Conn tail head ↑T) (hc : ∀ x y, Jn tail head D x y → Jn tail head (↑T ∩ D) x y)
    (r : V) :
    ∃ B : Finset E, B ⊆ T ∧ B.card + 1 ≤ Fintype.card (Quotient (cls tail head D)) ∧
      Conn tail head ((↑T ∩ D) ∪ ↑B) := by
  classical
  have hconn : Conn (fun e : {e // e ∈ T} => Quotient.mk (cls tail head D) (tail e.1))
      (fun e : {e // e ∈ T} => Quotient.mk (cls tail head D) (head e.1)) Set.univ := by
    intro q q'
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    obtain ⟨w, rfl⟩ := Quotient.exists_rep q'
    refine rtg_lift (Quotient.mk (cls tail head D)) ?_ (hT u w)
    rintro a b ⟨e, he, hends⟩
    refine ⟨⟨e, Finset.mem_coe.1 he⟩, Set.mem_univ _, ?_⟩
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨congrArg _ h1, congrArg _ h2⟩
    · exact Or.inr ⟨congrArg _ h1, congrArg _ h2⟩
  obtain ⟨B, hB, hcard⟩ := exists_small_conn _ _ (Quotient.mk (cls tail head D) r) hconn
  refine ⟨B.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨e', he'⟩, _, rfl⟩ := Finset.mem_map.1 he
    exact he'
  · rw [Finset.card_map]
    exact hcard
  · have lift : ∀ q q', Jn (fun e : {e // e ∈ T} => Quotient.mk (cls tail head D) (tail e.1))
        (fun e : {e // e ∈ T} => Quotient.mk (cls tail head D) (head e.1)) ↑B q q' →
        ∀ x y, Quotient.mk (cls tail head D) x = q → Quotient.mk (cls tail head D) y = q' →
        Jn tail head ((↑T ∩ D) ∪ ↑(B.map (Function.Embedding.subtype _))) x y := by
      intro q q' h
      induction h with
      | refl =>
        intro x y hx hy
        exact jn_mono Set.subset_union_left (hc x y (cls_exact (hx.trans hy.symm)))
      | @tail q1 q2 _ hstep ih =>
        intro x y hx hy
        obtain ⟨e, he, hends⟩ := hstep
        have heB : e.1 ∈ ((↑T ∩ D) ∪ ↑(B.map (Function.Embedding.subtype _)) : Set E) :=
          Or.inr (Finset.mem_coe.2 (Finset.mem_map.2 ⟨e, Finset.mem_coe.1 he, rfl⟩))
        have hedge : Jn tail head ((↑T ∩ D) ∪ ↑(B.map (Function.Embedding.subtype _)))
            (tail e.1) (head e.1) := jn_edge heB
        rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact jn_trans (ih x (tail e.1) hx h1) (jn_trans hedge
            (jn_mono Set.subset_union_left (hc _ _ (cls_exact (h2.trans hy.symm)))))
        · exact jn_trans (ih x (head e.1) hx h2) (jn_trans (jn_symm hedge)
            (jn_mono Set.subset_union_left (hc _ _ (cls_exact (h1.trans hy.symm)))))
    exact fun u w => lift _ _ (hB _ _) u w rfl rfl

/-- The counting step: with at least two `D`-classes, the cross edges are too few for a
4-edge-connected multigraph. -/
lemma count_contra [Fintype V] [Fintype E] {tail head : E → V}
    (h4 : ∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w)
    (D : Set E) (T1 T2 : Finset E)
    (hT1 : Conn tail head ↑T1) (hT2 : Conn tail head ↑T2)
    (hDbase : ∀ e, e ∉ T1 → e ∉ T2 → e ∈ D)
    (hc1 : ∀ x y, Jn tail head D x y → Jn tail head (↑T1 ∩ D) x y)
    (hc2 : ∀ x y, Jn tail head D x y → Jn tail head (↑T2 ∩ D) x y)
    (hmin : ∀ T1' T2' : Finset E, T1' ⊆ T1 → T2' ⊆ T2 → Conn tail head ↑T1' →
      Conn tail head ↑T2' → T1' = T1 ∧ T2' = T2)
    (x0 y0 : V) (hxy0 : ¬ Jn tail head D x0 y0) : False := by
  classical
  have : Fintype (Quotient (cls tail head D)) := Fintype.ofFinite _
  obtain ⟨B1, hB1T, hB1c, hB1conn⟩ := shrink D T1 hT1 hc1 x0
  obtain ⟨B2, hB2T, hB2c, hB2conn⟩ := shrink D T2 hT2 hc2 x0
  have hcoe : ∀ (T B : Finset E), ((T.filter (fun e => e ∈ D) ∪ B : Finset E) : Set E) =
      (↑T ∩ D) ∪ ↑B := by
    intro T B
    ext x
    simp
  obtain ⟨e1, e2⟩ := hmin (T1.filter (fun e => e ∈ D) ∪ B1) (T2.filter (fun e => e ∈ D) ∪ B2)
    (Finset.union_subset (Finset.filter_subset _ _) hB1T)
    (Finset.union_subset (Finset.filter_subset _ _) hB2T)
    (by rw [hcoe]; exact hB1conn) (by rw [hcoe]; exact hB2conn)
  have hCrsub : (Finset.univ.filter (fun e => Quotient.mk (cls tail head D) (tail e) ≠
      Quotient.mk (cls tail head D) (head e))) ⊆ B1 ∪ B2 := by
    intro e he
    have hne := (Finset.mem_filter.1 he).2
    have heD : e ∉ D := fun h => hne (cls_sound (jn_edge h))
    by_cases h1 : e ∈ T1
    · rw [← e1] at h1
      rcases Finset.mem_union.1 h1 with h | h
      · exact absurd (Finset.mem_filter.1 h).2 heD
      · exact Finset.mem_union_left _ h
    · by_cases h2 : e ∈ T2
      · rw [← e2] at h2
        rcases Finset.mem_union.1 h2 with h | h
        · exact absurd (Finset.mem_filter.1 h).2 heD
        · exact Finset.mem_union_right _ h
      · exact absurd (hDbase e h1 h2) heD
  have hCrcard := (Finset.card_le_card hCrsub).trans (Finset.card_union_le B1 B2)
  have hδ : ∀ q : Quotient (cls tail head D),
      4 ≤ ((Finset.univ.filter (fun e => Quotient.mk (cls tail head D) (tail e) ≠
        Quotient.mk (cls tail head D) (head e))).filter (fun e =>
          Quotient.mk (cls tail head D) (tail e) = q ∨
            Quotient.mk (cls tail head D) (head e) = q)).card := by
    intro q
    by_contra hlt
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    have hw : ∃ w, Quotient.mk (cls tail head D) w ≠ Quotient.mk (cls tail head D) u := by
      by_cases h : Quotient.mk (cls tail head D) x0 = Quotient.mk (cls tail head D) u
      · exact ⟨y0, fun h' => hxy0 (cls_exact (h.trans h'.symm))⟩
      · exact ⟨x0, h⟩
    obtain ⟨w, hw⟩ := hw
    obtain ⟨x, y, hx, hy, e, heS, hends⟩ := exists_leave
      (A := fun v => Quotient.mk (cls tail head D) v = Quotient.mk (cls tail head D) u)
      (h4 _ (not_le.1 hlt) u w) rfl hw
    apply heS
    rw [Finset.mem_filter, Finset.mem_filter]
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨⟨Finset.mem_univ _, fun h => hy (h.symm.trans hx)⟩, Or.inl hx⟩
    · rw [h1, h2]
      exact ⟨⟨Finset.mem_univ _, fun h => hy (h.trans hx)⟩, Or.inr hx⟩
  have hsum : ∑ q : Quotient (cls tail head D),
      ((Finset.univ.filter (fun e => Quotient.mk (cls tail head D) (tail e) ≠
        Quotient.mk (cls tail head D) (head e))).filter (fun e =>
          Quotient.mk (cls tail head D) (tail e) = q ∨
            Quotient.mk (cls tail head D) (head e) = q)).card =
      2 * (Finset.univ.filter (fun e => Quotient.mk (cls tail head D) (tail e) ≠
        Quotient.mk (cls tail head D) (head e))).card := by
    have h1 : ∀ q : Quotient (cls tail head D),
        ((Finset.univ.filter (fun e => Quotient.mk (cls tail head D) (tail e) ≠
          Quotient.mk (cls tail head D) (head e))).filter (fun e =>
            Quotient.mk (cls tail head D) (tail e) = q ∨
              Quotient.mk (cls tail head D) (head e) = q)).card =
        ∑ e ∈ Finset.univ.filter (fun e => Quotient.mk (cls tail head D) (tail e) ≠
          Quotient.mk (cls tail head D) (head e)),
          ((if Quotient.mk (cls tail head D) (tail e) = q then 1 else 0) +
            (if Quotient.mk (cls tail head D) (head e) = q then 1 else 0)) := by
      intro q
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro e he
      have hne := (Finset.mem_filter.1 he).2
      by_cases ht : Quotient.mk (cls tail head D) (tail e) = q <;>
        by_cases hh : Quotient.mk (cls tail head D) (head e) = q
      · exact absurd (ht.trans hh.symm) hne
      · rw [if_pos (Or.inl ht), if_pos ht, if_neg hh]
      · rw [if_pos (Or.inr hh), if_neg ht, if_pos hh]
      · rw [if_neg (fun h => h.elim ht hh), if_neg ht, if_neg hh]
    rw [Finset.sum_congr rfl (fun q _ => h1 q), Finset.sum_comm]
    have h2 : ∀ e ∈ Finset.univ.filter (fun e => Quotient.mk (cls tail head D) (tail e) ≠
        Quotient.mk (cls tail head D) (head e)),
        ∑ q : Quotient (cls tail head D),
          ((if Quotient.mk (cls tail head D) (tail e) = q then 1 else 0) +
            (if Quotient.mk (cls tail head D) (head e) = q then 1 else 0)) = 2 := by
      intro e _
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
      simp
    rw [Finset.sum_congr rfl h2]
    simp [mul_comm]
  have h4q : Fintype.card (Quotient (cls tail head D)) * 4 ≤
      ∑ q : Quotient (cls tail head D),
      ((Finset.univ.filter (fun e => Quotient.mk (cls tail head D) (tail e) ≠
        Quotient.mk (cls tail head D) (head e))).filter (fun e =>
          Quotient.mk (cls tail head D) (tail e) = q ∨
            Quotient.mk (cls tail head D) (head e) = q)).card := by
    have h := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => hδ q)
    simpa using h
  omega

/-- A 4-edge-connected multigraph has two disjoint connected spanning edge sets. -/
theorem two_conn [Fintype V] [Fintype E] (tail head : E → V)
    (h4 : ∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) :
    ∃ T1 T2 : Set E, (∀ e, e ∈ T1 → e ∉ T2) ∧ Conn tail head T1 ∧ Conn tail head T2 := by
  classical
  have hall : Conn tail head (Set.univ : Set E) := by
    intro u w
    refine rtg_mono ?_ (h4 ∅ (by simp) u w)
    rintro x y ⟨e, _, h⟩
    exact ⟨e, Set.mem_univ e, h⟩
  have hPne : (Finset.univ.filter (fun p : Finset E × Finset E =>
      Conn tail head ↑p.1 ∧ Conn tail head ↑p.2)).Nonempty :=
    ⟨(Finset.univ, Finset.univ), by
      rw [Finset.mem_filter, Finset.coe_univ]
      exact ⟨Finset.mem_univ _, hall, hall⟩⟩
  obtain ⟨⟨T1, T2⟩, hmem, hmin⟩ := Finset.exists_min_image _
    (fun p : Finset E × Finset E =>
      (2 * Fintype.card E + 1) * (p.1 ∩ p.2).card + p.1.card + p.2.card) hPne
  have hT : Conn tail head ↑T1 ∧ Conn tail head ↑T2 := (Finset.mem_filter.1 hmem).2
  have hmin' : ∀ T1' T2' : Finset E, Conn tail head ↑T1' → Conn tail head ↑T2' →
      (2 * Fintype.card E + 1) * (T1 ∩ T2).card + T1.card + T2.card ≤
        (2 * Fintype.card E + 1) * (T1' ∩ T2').card + T1'.card + T2'.card :=
    fun T1' T2' h1 h2 => hmin (T1', T2') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
  have hDbase : ∀ e, e ∉ T1 → e ∉ T2 → e ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} :=
    fun e h1 h2 => ⟨0, Ch.base e (fun h => h1 (Finset.mem_coe.1 h))
      (fun h => h2 (Finset.mem_coe.1 h))⟩
  have hDstep1 : ∀ f e, X tail head ↑T1 f e → e ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} →
      f ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} :=
    fun f e hX ⟨n, hn⟩ => ⟨n + 1, Ch.step n f e (Or.inl hX) hn⟩
  have hDstep2 : ∀ f e, X tail head ↑T2 f e → e ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} →
      f ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} :=
    fun f e hX ⟨n, hn⟩ => ⟨n + 1, Ch.step n f e (Or.inr hX) hn⟩
  have ha : ∀ e, e ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} → e ∈ T1 → e ∈ T2 → False := by
    rintro e ⟨n, hn⟩ h1 h2
    obtain ⟨T1', T2', hc1, hc2, hk1, hk2, hlt⟩ := improve n T1 T2 e hT.1 hT.2 h1 h2 hn
    have hm := hmin' T1' T2' hc1 hc2
    have e1 := Finset.card_union_add_card_inter T1 T2
    have e2 := Finset.card_union_add_card_inter T1' T2'
    have hlt' : (T1' ∩ T2').card + 1 ≤ (T1 ∩ T2).card := by omega
    have hmul := Nat.mul_le_mul_left (2 * Fintype.card E + 1) hlt'
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [hk1, hk2] at hm
    omega
  have hb : ∀ (T : Finset E), Conn tail head ↑T →
      (∀ f e, X tail head ↑T f e → e ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} →
        f ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e}) →
      ∀ e, e ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} →
        Jn tail head (↑T ∩ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e}) (tail e) (head e) := by
    intro T hTc hstep e he
    by_cases heT : e ∈ T
    · exact jn_edge ⟨Finset.mem_coe.2 heT, he⟩
    · refine nonbridge hTc e ?_ Set.inter_subset_left
      intro f hf hconn
      exact ⟨hf, hstep f e ⟨hf, fun h => heT (Finset.mem_coe.1 h), hconn⟩ he⟩
  have hc : ∀ (T : Finset E), Conn tail head ↑T →
      (∀ f e, X tail head ↑T f e → e ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} →
        f ∈ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e}) →
      ∀ x y, Jn tail head {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} x y →
        Jn tail head (↑T ∩ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e}) x y := by
    intro T hTc hstep x y hxy
    induction hxy with
    | refl => exact jn_refl
    | @tail b c _ hbc ih =>
      obtain ⟨e, he, hends⟩ := hbc
      have hjn := hb T hTc hstep e he
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hjn
        exact jn_trans ih hjn
      · rw [h1, h2] at hjn
        exact jn_trans ih (jn_symm hjn)
  by_cases hone : ∀ x y, Jn tail head {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} x y
  · refine ⟨↑T1 ∩ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e},
      ↑T2 ∩ {e | ∃ n, Ch tail head ↑T1 ↑T2 n e}, ?_,
      fun u w => hc T1 hT.1 hDstep1 u w (hone u w),
      fun u w => hc T2 hT.2 hDstep2 u w (hone u w)⟩
    rintro e ⟨h1, hd⟩ ⟨h2, _⟩
    exact ha e hd (Finset.mem_coe.1 h1) (Finset.mem_coe.1 h2)
  · exfalso
    have hex : ∃ x0 y0, ¬ Jn tail head {e | ∃ n, Ch tail head ↑T1 ↑T2 n e} x0 y0 := by
      by_contra hno
      exact hone (fun x y => by_contra (fun h => hno ⟨x, y, h⟩))
    obtain ⟨x0, y0, hxy0⟩ := hex
    refine count_contra h4 _ T1 T2 hT.1 hT.2 hDbase (hc T1 hT.1 hDstep1) (hc T2 hT.2 hDstep2)
      ?_ x0 y0 hxy0
    intro T1' T2' hs1 hs2 hc1 hc2
    have hm := hmin' T1' T2' hc1 hc2
    have hi := Finset.card_le_card (Finset.inter_subset_inter hs1 hs2)
    have hmul := Nat.mul_le_mul_left (2 * Fintype.card E + 1) hi
    have hk1 := Finset.card_le_card hs1
    have hk2 := Finset.card_le_card hs2
    exact ⟨Finset.eq_of_subset_of_card_le hs1 (by omega),
      Finset.eq_of_subset_of_card_le hs2 (by omega)⟩

/-- Net outflow of `f` at `v`. -/
def net [Fintype E] [DecidableEq V] (tail head : E → V) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e, ((if tail e = v then f e else 0) - (if head e = v then f e else 0))

lemma net_lin [Fintype E] [DecidableEq V] (tail head : E → V) (a b : E → ℤ) (c : ℤ) (v : V) :
    net tail head (fun e => a e + c * b e) v = net tail head a v + c * net tail head b v := by
  unfold net
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

lemma net_single [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V) (e0 : E)
    (c : ℤ) (v : V) :
    net tail head (fun e => if e = e0 then c else 0) v =
      c * ((if tail e0 = v then 1 else 0) - (if head e0 = v then 1 else 0)) := by
  unfold net
  rw [Finset.sum_eq_single e0]
  · by_cases h1 : tail e0 = v <;> by_cases h2 : head e0 = v <;> simp [h1, h2]
  · intro e _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ e0) h

lemma sum_net [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) : ∑ v, net tail head f v = 0 := by
  unfold net
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

/-- `b` is the net outflow of an integer function vanishing off `T`. -/
def Wd [Fintype E] [DecidableEq V] (tail head : E → V) (T : Set E) (b : V → ℤ) : Prop :=
  ∃ y : E → ℤ, (∀ e, e ∉ T → y e = 0) ∧ ∀ v, net tail head y v = b v

lemma wd_zero [Fintype E] [DecidableEq V] (tail head : E → V) (T : Set E) :
    Wd tail head T 0 :=
  ⟨fun _ => 0, fun _ _ => rfl, fun v => by simp [net]⟩

lemma wd_add [Fintype E] [DecidableEq V] {tail head : E → V} {T : Set E} {b1 b2 : V → ℤ}
    (h1 : Wd tail head T b1) (h2 : Wd tail head T b2) : Wd tail head T (b1 + b2) := by
  obtain ⟨y1, hy1, n1⟩ := h1
  obtain ⟨y2, hy2, n2⟩ := h2
  refine ⟨fun e => y1 e + 1 * y2 e, fun e he => by simp [hy1 e he, hy2 e he], fun v => ?_⟩
  rw [net_lin, n1, n2, one_mul, Pi.add_apply]

lemma wd_pair [Fintype E] [DecidableEq V] {tail head : E → V} {T : Set E} {x y : V}
    (h : Jn tail head T x y) : ∀ c : ℤ,
    Wd tail head T (fun v => c * ((if x = v then 1 else 0) - (if y = v then 1 else 0))) := by
  classical
  induction h with
  | refl =>
    intro c
    have h0 : (fun v : V => c * ((if x = v then (1 : ℤ) else 0) - (if x = v then 1 else 0))) =
        0 := by
      funext v
      simp
    rw [h0]
    exact wd_zero tail head T
  | @tail a b _ hab ih =>
    intro c
    obtain ⟨e, he, hends⟩ := hab
    have hstep : Wd tail head T
        (fun v => c * ((if a = v then 1 else 0) - (if b = v then 1 else 0))) := by
      rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨fun e' => if e' = e then c else 0, fun e' he' => ?_, fun v => ?_⟩
        · exact if_neg (fun (h : e' = e) => he' (h.symm ▸ he))
        · rw [net_single, h1, h2]
      · refine ⟨fun e' => if e' = e then -c else 0, fun e' he' => ?_, fun v => ?_⟩
        · exact if_neg (fun (h : e' = e) => he' (h.symm ▸ he))
        · rw [net_single, h1, h2]
          ring
    have hsum : (fun v : V => c * ((if x = v then (1 : ℤ) else 0) - (if b = v then 1 else 0))) =
        (fun v => c * ((if x = v then (1 : ℤ) else 0) - (if a = v then 1 else 0))) +
          (fun v => c * ((if a = v then (1 : ℤ) else 0) - (if b = v then 1 else 0))) := by
      funext v
      rw [Pi.add_apply]
      ring
    rw [hsum]
    exact wd_add (ih c) hstep

lemma wd_of_sum_zero [Fintype V] [Fintype E] [DecidableEq V] {tail head : E → V} {T : Set E}
    (hT : Conn tail head T) (r : V) (b : V → ℤ) (hb : ∑ v, b v = 0) : Wd tail head T b := by
  have hb' : b = ∑ v : V,
      (fun w => b v * ((if v = w then (1 : ℤ) else 0) - (if r = w then 1 else 0))) := by
    funext w
    have h1 : ∑ v : V, b v * (if v = w then (1 : ℤ) else 0) = b w := by
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hv
        simp [hv]
      · intro h
        exact absurd (Finset.mem_univ w) h
    have h2 : ∑ v : V, b v * (if r = w then (1 : ℤ) else 0) = 0 := by
      rw [← Finset.sum_mul, hb, zero_mul]
    rw [Finset.sum_apply]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
  rw [hb']
  exact Finset.sum_induction _ (Wd tail head T) (fun _ _ h1 h2 => wd_add h1 h2)
    (wd_zero tail head T) (fun v _ => wd_pair (hT v r) (b v))

/-- A connected edge set `T` carries an integer circulation that equals 1 off `T`. -/
lemma exists_circ [Fintype V] [Fintype E] [DecidableEq V] {tail head : E → V} {T : Set E}
    (hT : Conn tail head T) :
    ∃ g : E → ℤ, (∀ v, net tail head g v = 0) ∧ ∀ e, e ∉ T → g e = 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨r⟩⟩
  · exact ⟨fun _ => 1, fun v => (hV.false v).elim, fun _ _ => rfl⟩
  · obtain ⟨y, hy0, hyn⟩ := wd_of_sum_zero hT r
      (net tail head (fun e => if e ∈ T then 0 else 1)) (sum_net tail head _)
    refine ⟨fun e => (if e ∈ T then 0 else 1) + (-1) * y e, fun v => ?_, fun e he => ?_⟩
    · rw [net_lin, hyn]
      ring
    · simp [he, hy0 e he]

/-- Values in `{1, -1, 0}`, congruent to `g` modulo 2, with even net outflow everywhere. -/
def Adm [Fintype E] [DecidableEq V] (tail head : E → V) (g f : E → ℤ) : Prop :=
  (∀ e, (f e = 1 ∨ f e = -1 ∨ f e = 0) ∧ (2 : ℤ) ∣ f e - g e) ∧
    ∀ v, (2 : ℤ) ∣ net tail head f v

/-- Total deviation from conservation. -/
def K [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ) : ℤ := ∑ v, |net tail head f v|

/-- Some edge carries positive flow from `u` to `w`. -/
def Stp (tail head : E → V) (f : E → ℤ) (u w : V) : Prop :=
  ∃ e, (0 < f e ∧ tail e = u ∧ head e = w) ∨ (f e < 0 ∧ head e = u ∧ tail e = w)

/-- Walks of length exactly `n`. -/
def Rn (R : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, w => u = w
  | n + 1, u, w => ∃ y, R u y ∧ Rn R n y w

/-- The value after pushing 2 units back. -/
def flipv (a : ℤ) : ℤ := if 0 < a then a - 2 else a + 2

lemma net_update [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (f : E → ℤ) (e0 : E) (c : ℤ) (v : V) :
    net tail head (Function.update f e0 c) v = net tail head f v +
      (c - f e0) * ((if tail e0 = v then 1 else 0) - (if head e0 = v then 1 else 0)) := by
  unfold net
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
    ← Finset.add_sum_erase (s := Finset.univ) (a := e0)
      (f := fun e => (if tail e = v then f e else 0) - (if head e = v then f e else 0))
      (Finset.mem_univ e0)]
  have h : ∀ e ∈ Finset.univ.erase e0,
      ((if tail e = v then Function.update f e0 c e else 0) -
        (if head e = v then Function.update f e0 c e else 0)) =
      ((if tail e = v then f e else 0) - (if head e = v then f e else 0)) := by
    intro e he
    rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
  rw [Finset.sum_congr rfl h, Function.update_self]
  split_ifs <;> ring

lemma net_flip [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (f : E → ℤ) (e0 : E) (x y : V)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (v : V) :
    net tail head (Function.update f e0 (flipv (f e0))) v =
      net tail head f v + ((if x = v then (-2 : ℤ) else 0) + (if y = v then 2 else 0)) := by
  rw [net_update]
  rcases h with ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩
  · rw [flipv, if_pos h0]
    split_ifs <;> ring
  · rw [flipv, if_neg (by omega)]
    split_ifs <;> ring

lemma adm_flip [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (g f : E → ℤ) (e0 : E) (x y : V)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (hf : Adm tail head g f) : Adm tail head g (Function.update f e0 (flipv (f e0))) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · by_cases he : e = e0
    · subst he
      rw [Function.update_self, flipv]
      obtain ⟨hv, hd⟩ := hf.1 e
      have hne : f e ≠ 0 := by
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      split_ifs with hpos <;> omega
    · rw [Function.update_of_ne he]
      exact hf.1 e
  · rw [net_flip tail head f e0 x y h v]
    have hv := hf.2 v
    split_ifs <;> omega

/-- The net outflow of a set closed under `Stp` is at most 0. -/
lemma sum_net_closed [Fintype E] [DecidableEq V] (tail head : E → V) (f : E → ℤ) (X : Finset V)
    (hX : ∀ u w, u ∈ X → Stp tail head f u w → w ∈ X) :
    ∑ v ∈ X, net tail head f v ≤ 0 := by
  unfold net
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro e _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  by_cases ht : tail e ∈ X <;> by_cases hh : head e ∈ X
  · simp [ht, hh]
  · simp only [ht, hh, if_true, if_false, sub_zero]
    by_contra hpos
    exact hh (hX _ _ ht ⟨e, Or.inl ⟨by omega, rfl, rfl⟩⟩)
  · simp only [ht, hh, if_true, if_false, zero_sub]
    by_contra hneg
    exact ht (hX _ _ hh ⟨e, Or.inr ⟨by omega, rfl, rfl⟩⟩)
  · simp [ht, hh]

lemma rn_of_reach (R : V → V → Prop) (u w : V) (h : Relation.ReflTransGen R u w) :
    ∃ n, Rn R n u w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hab, hn⟩

/-- After pushing back along `e0 : x → y`, a walk either survives or contains a walk from `x`
that is no longer. -/
lemma survive [DecidableEq V] [DecidableEq E] (tail head : E → V) (f : E → ℤ) (e0 : E)
    (x y x' : V)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y)) :
    ∀ m u, Rn (Stp tail head f) m u x' →
      Rn (Stp tail head (Function.update f e0 (flipv (f e0)))) m u x' ∨
        ∃ j, j ≤ m ∧ Rn (Stp tail head f) j x x' := by
  intro m
  induction m with
  | zero =>
    intro u hu
    exact Or.inl hu
  | succ m ih =>
    intro u hu
    by_cases hux : u = x
    · subst hux
      exact Or.inr ⟨m + 1, le_rfl, hu⟩
    · obtain ⟨w, ⟨e, he⟩, hw⟩ := hu
      have hne : e ≠ e0 := by
        rintro rfl
        rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rcases he with ⟨h3, h4, _⟩ | ⟨h3, h4, _⟩
        · exact hux (h4.symm.trans h2)
        · omega
        · omega
        · exact hux (h4.symm.trans h2)
      rcases ih w hw with h1 | ⟨j, hj, h1⟩
      · refine Or.inl ⟨w, ⟨e, ?_⟩, h1⟩
        rw [Function.update_of_ne hne]
        exact he
      · exact Or.inr ⟨j, by omega, h1⟩

lemma K_flip [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (tail head : E → V) (g f : E → ℤ) (e0 : E) (x y : V) (hxy : x ≠ y)
    (h : (0 < f e0 ∧ tail e0 = x ∧ head e0 = y) ∨ (f e0 < 0 ∧ head e0 = x ∧ tail e0 = y))
    (hf : Adm tail head g f) (hx : 0 < net tail head f x) (hy : net tail head f y ≤ 0) :
    K tail head (Function.update f e0 (flipv (f e0))) =
      K tail head f + (if net tail head f y = 0 then 0 else -4) := by
  unfold K
  have hp : ∀ v, |net tail head (Function.update f e0 (flipv (f e0))) v| =
      |net tail head f v| + ((if x = v then (-2 : ℤ) else 0) +
        (if y = v then (if net tail head f y = 0 then 2 else -2) else 0)) := by
    intro v
    rw [net_flip tail head f e0 x y h v]
    obtain ⟨k, hk⟩ := hf.2 x
    obtain ⟨l, hl⟩ := hf.2 y
    by_cases hxv : x = v
    · subst hxv
      rw [if_pos rfl, if_neg (fun h' => hxy h'.symm), if_neg (fun h' => hxy h'.symm)]
      rw [abs_of_pos hx, abs_of_nonneg (by omega)]
    · by_cases hyv : y = v
      · subst hyv
        rw [if_neg hxv, if_pos rfl, if_pos rfl]
        by_cases h0 : net tail head f y = 0
        · rw [if_pos h0, h0]
          simp
        · rw [if_neg h0, abs_of_nonpos hy, abs_of_nonpos (by omega)]
          ring
      · rw [if_neg hxv, if_neg hyv, if_neg hyv]
        simp
  rw [Finset.sum_congr rfl (fun v _ => hp v), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  split_ifs <;> ring

/-- Pushing along a walk from a vertex of positive net outflow to one of negative net outflow
lowers `K`. -/
lemma push [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (tail head : E → V)
    (g : E → ℤ) :
    ∀ n, ∀ (f : E → ℤ) (x x' : V), Adm tail head g f → 0 < net tail head f x →
      net tail head f x' < 0 → Rn (Stp tail head f) n x x' →
      ∃ f', Adm tail head g f' ∧ K tail head f' < K tail head f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f x x' hf hx hx' hw
    cases n with
    | zero =>
      have : x = x' := hw
      subst this
      omega
    | succ m =>
      obtain ⟨y, ⟨e0, he0⟩, hrest⟩ := hw
      by_cases hy : 0 < net tail head f y
      · exact ih m (Nat.lt_succ_self m) f y x' hf hy hx' hrest
      · have hxy : x ≠ y := by
          rintro rfl
          exact hy hx
        have hK := K_flip tail head g f e0 x y hxy he0 hf hx (by omega)
        have hadm := adm_flip tail head g f e0 x y he0 hf
        by_cases h0 : net tail head f y = 0
        · rw [if_pos h0, add_zero] at hK
          have hx'x : x ≠ x' := by
            rintro rfl
            omega
          have hx'y : y ≠ x' := by
            rintro rfl
            omega
          have hy1 : 0 < net tail head (Function.update f e0 (flipv (f e0))) y := by
            rw [net_flip tail head f e0 x y he0 y, if_neg hxy, if_pos rfl, h0]
            norm_num
          have hx1 : net tail head (Function.update f e0 (flipv (f e0))) x' < 0 := by
            rw [net_flip tail head f e0 x y he0 x', if_neg hx'x, if_neg hx'y]
            simpa using hx'
          rcases survive tail head f e0 x y x' he0 m y hrest with h1 | ⟨j, hj, h1⟩
          · obtain ⟨f', hf', hlt⟩ := ih m (Nat.lt_succ_self m) _ y x' hadm hy1 hx1 h1
            exact ⟨f', hf', by omega⟩
          · exact ih j (by omega) f x x' hf hx hx' h1
        · rw [if_neg h0] at hK
          exact ⟨_, hadm, by omega⟩

/-- An admissible function that is not conservative can be improved. -/
lemma tutte_improve [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (g f : E → ℤ) (hf : Adm tail head g f)
    (hK : 0 < K tail head f) : ∃ f', Adm tail head g f' ∧ K tail head f' < K tail head f := by
  classical
  have hx : ∃ x, 0 < net tail head f x := by
    by_contra hno
    have hle : ∀ v ∈ (Finset.univ : Finset V), net tail head f v ≤ 0 := by
      intro v _
      by_contra hv
      exact hno ⟨v, by omega⟩
    have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).1 (sum_net tail head f)
    have : K tail head f = 0 := by
      unfold K
      apply Finset.sum_eq_zero
      intro v hv
      rw [hz v hv]
      simp
    omega
  obtain ⟨x, hx⟩ := hx
  have hsum := sum_net_closed tail head f
    (Finset.univ.filter (fun v => Relation.ReflTransGen (Stp tail head f) x v))
    (by
      intro u w hu hs
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2.tail hs⟩)
  have hx' : ∃ x', Relation.ReflTransGen (Stp tail head f) x x' ∧ net tail head f x' < 0 := by
    by_contra hno
    have hge : ∀ v ∈ Finset.univ.filter (fun v => Relation.ReflTransGen (Stp tail head f) x v),
        0 ≤ net tail head f v := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hneg
      exact hno ⟨v, hv.2, by omega⟩
    have hxm : x ∈ Finset.univ.filter
        (fun v => Relation.ReflTransGen (Stp tail head f) x v) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have := Finset.single_le_sum hge hxm
    omega
  obtain ⟨x', hreach, hx'⟩ := hx'
  obtain ⟨n, hn⟩ := rn_of_reach _ _ _ hreach
  exact push tail head g n f x x' hf hx hx' hn

lemma exists_conservative [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (g : E → ℤ) :
    ∀ n : ℕ, ∀ f : E → ℤ, Adm tail head g f → (K tail head f).toNat = n →
      ∃ f', Adm tail head g f' ∧ K tail head f' = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn
    have hnn : 0 ≤ K tail head f := Finset.sum_nonneg (fun v _ => abs_nonneg _)
    by_cases h0 : K tail head f = 0
    · exact ⟨f, hf, h0⟩
    · obtain ⟨f', hf', hlt⟩ := tutte_improve tail head g f hf (by omega)
      have hgn : 0 ≤ K tail head f' := Finset.sum_nonneg (fun v _ => abs_nonneg _)
      exact ih (K tail head f').toNat (by omega) f' hf' rfl

/-- An integer circulation is congruent modulo 2 to a circulation with values in `{1, -1, 0}`
(Tutte's theorem 6.3.3 in Diestel for k = 2). -/
lemma exists_pm [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V) (g : E → ℤ)
    (hg : ∀ v, net tail head g v = 0) :
    ∃ φ : E → ℤ, (∀ v, net tail head φ v = 0) ∧
      ∀ e, (φ e = 1 ∨ φ e = -1 ∨ φ e = 0) ∧ (2 : ℤ) ∣ φ e - g e := by
  have h0 : Adm tail head g (fun e => g e % 2) := by
    refine ⟨fun e => ?_, fun v => ?_⟩
    · show (g e % 2 = 1 ∨ g e % 2 = -1 ∨ g e % 2 = 0) ∧ (2 : ℤ) ∣ g e % 2 - g e
      omega
    · have hrw : (fun e => g e % 2) = (fun e => g e + (-2) * (g e / 2)) := by
        funext e
        omega
      rw [hrw, net_lin, hg]
      exact ⟨-net tail head (fun e => g e / 2) v, by ring⟩
  obtain ⟨φ, hφ, hK⟩ := exists_conservative tail head g _ _ h0 rfl
  refine ⟨φ, fun v => ?_, hφ.1⟩
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg _)).1 hK v
    (Finset.mem_univ v)
  exact abs_eq_zero.1 h

/-- Conservation in the form used by the statement files. -/
lemma flow_of_net [Fintype E] [DecidableEq V] (tail head : E → V) (f : E → ℤ) (v : V)
    (h : net tail head f v = 0) :
    (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e := by
  unfold net at h
  rw [Finset.sum_sub_distrib] at h
  rw [Finset.sum_filter, Finset.sum_filter]
  linarith

/-- Jaeger's theorem in the form of two circulations with values in `{1, -1, 0}` whose supports
cover all edges. -/
theorem core [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (h4 : ∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) :
    ∃ φ1 φ2 : E → ℤ, (∀ v, net tail head φ1 v = 0) ∧ (∀ v, net tail head φ2 v = 0) ∧
      (∀ e, φ1 e = 1 ∨ φ1 e = -1 ∨ φ1 e = 0) ∧ (∀ e, φ2 e = 1 ∨ φ2 e = -1 ∨ φ2 e = 0) ∧
      ∀ e, φ1 e ≠ 0 ∨ φ2 e ≠ 0 := by
  classical
  obtain ⟨T1, T2, hdis, hc1, hc2⟩ := two_conn tail head h4
  obtain ⟨g1, hg1, hg1T⟩ := exists_circ hc1
  obtain ⟨g2, hg2, hg2T⟩ := exists_circ hc2
  obtain ⟨φ1, hn1, hv1⟩ := exists_pm tail head g1 hg1
  obtain ⟨φ2, hn2, hv2⟩ := exists_pm tail head g2 hg2
  refine ⟨φ1, φ2, hn1, hn2, fun e => (hv1 e).1, fun e => (hv2 e).1, fun e => ?_⟩
  by_cases he : e ∈ T1
  · right
    have h1 := hg2T e (hdis e he)
    have h2 := (hv2 e).2
    intro h0
    omega
  · left
    have h1 := hg1T e he
    have h2 := (hv1 e).2
    intro h0
    omega

/-- Jaeger's 4-flow theorem for multigraphs: integer values with `0 < |f e| < 4`. -/
theorem four_flow [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (h4 : ∀ S : Finset E, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : E, e ∉ S ∧ ((tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)))
        u w) :
    ∃ f : E → ℤ, (∀ e, 0 < |f e| ∧ |f e| < 4) ∧
      ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
        ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e := by
  obtain ⟨φ1, φ2, hn1, hn2, hv1, hv2, hne⟩ := core tail head h4
  refine ⟨fun e => φ1 e + 2 * φ2 e, fun e => ?_, fun v => ?_⟩
  · have hval : φ1 e + 2 * φ2 e = 1 ∨ φ1 e + 2 * φ2 e = -1 ∨ φ1 e + 2 * φ2 e = 2 ∨
        φ1 e + 2 * φ2 e = -2 ∨ φ1 e + 2 * φ2 e = 3 ∨ φ1 e + 2 * φ2 e = -3 := by
      have h1 := hv1 e
      have h2 := hv2 e
      have h3 := hne e
      omega
    show 0 < |φ1 e + 2 * φ2 e| ∧ |φ1 e + 2 * φ2 e| < 4
    rcases hval with h | h | h | h | h | h <;> rw [h] <;> norm_num
  · apply flow_of_net
    rw [net_lin, hn1, hn2]
    ring

/-- First end of an edge of a simple graph, for an arbitrary fixed orientation of the edges. -/
noncomputable def tl {V : Type} (G : SimpleGraph V) (e : G.edgeSet) : V :=
  (Quot.out (e : Sym2 V)).1

/-- Second end of an edge of a simple graph. -/
noncomputable def hd {V : Type} (G : SimpleGraph V) (e : G.edgeSet) : V :=
  (Quot.out (e : Sym2 V)).2

lemma tl_hd {V : Type} (G : SimpleGraph V) (e : G.edgeSet) :
    s(tl G e, hd G e) = (e : Sym2 V) := Quot.out_eq (e : Sym2 V)

lemma tl_hd_adj {V : Type} (G : SimpleGraph V) (e : G.edgeSet) : G.Adj (tl G e) (hd G e) :=
  (SimpleGraph.mem_edgeSet G).1 (by rw [tl_hd]; exact e.2)

lemma ends_of_eq {V : Type} (G : SimpleGraph V) (e : G.edgeSet) {x y : V}
    (h : (e : Sym2 V) = s(x, y)) :
    (tl G e = x ∧ hd G e = y) ∨ (tl G e = y ∧ hd G e = x) :=
  Sym2.eq_iff.1 ((tl_hd G e).trans h)

lemma eq_of_ends {V : Type} (G : SimpleGraph V) (e : G.edgeSet) {x y : V}
    (h : (tl G e = x ∧ hd G e = y) ∨ (tl G e = y ∧ hd G e = x)) :
    (e : Sym2 V) = s(x, y) :=
  (tl_hd G e).symm.trans (Sym2.eq_iff.2 h)

/-- A 4-edge-connected simple graph is 4-edge-connected as a multigraph on its edge set. -/
lemma simple_h4 {V : Type} (G : SimpleGraph V) [Fintype G.edgeSet]
    (h4 : G.IsEdgeConnected 4) : ∀ S : Finset G.edgeSet, S.card < 4 → ∀ u w : V,
      Relation.ReflTransGen
        (fun x y => ∃ e : G.edgeSet, e ∉ S ∧
          ((tl G e = x ∧ hd G e = y) ∨ (tl G e = y ∧ hd G e = x))) u w := by
  classical
  intro S hS u w
  have hs : ((S.image (fun e : G.edgeSet => (e : Sym2 V)) : Finset (Sym2 V)) :
      Set (Sym2 V)).encard < ((4 : ℕ) : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast lt_of_le_of_lt Finset.card_image_le hS
  obtain ⟨p⟩ := h4 u w hs
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c hadj _ ih =>
    refine Relation.ReflTransGen.head ?_ ih
    rw [SimpleGraph.deleteEdges_adj] at hadj
    refine ⟨⟨s(a, b), (SimpleGraph.mem_edgeSet G).2 hadj.1⟩, fun hmem => hadj.2 ?_,
      ends_of_eq G _ rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hmem, rfl⟩)

/-- The antisymmetric function on pairs of vertices given by an edge function. -/
noncomputable def toFun {V : Type} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (φ : G.edgeSet → ℤ) (u v : V) : ℤ :=
  ∑ e : G.edgeSet, φ e * ((if tl G e = u ∧ hd G e = v then 1 else 0) -
    (if tl G e = v ∧ hd G e = u then 1 else 0))

lemma toFun_antisymm {V : Type} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (φ : G.edgeSet → ℤ) (u v : V) : toFun G φ v u = -toFun G φ u v := by
  unfold toFun
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

lemma toFun_nonadj {V : Type} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (φ : G.edgeSet → ℤ) (u v : V) (huv : ¬ G.Adj u v) : toFun G φ u v = 0 := by
  unfold toFun
  apply Finset.sum_eq_zero
  intro e _
  have h1 : ¬ (tl G e = u ∧ hd G e = v) := fun h => huv (h.1 ▸ h.2 ▸ tl_hd_adj G e)
  have h2 : ¬ (tl G e = v ∧ hd G e = u) := fun h => huv (h.1 ▸ h.2 ▸ (tl_hd_adj G e).symm)
  rw [if_neg h1, if_neg h2]
  ring

lemma toFun_adj {V : Type} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (φ : G.edgeSet → ℤ) (u v : V) (huv : G.Adj u v) :
    toFun G φ u v = φ ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ ∨
      toFun G φ u v = -φ ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ := by
  have hsum : toFun G φ u v = φ ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ *
      ((if tl G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ = u ∧
          hd G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ = v then 1 else 0) -
        (if tl G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ = v ∧
          hd G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ = u then 1 else 0)) := by
    unfold toFun
    apply Finset.sum_eq_single (⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ : G.edgeSet)
    · intro e _ hne
      have h1 : ¬ (tl G e = u ∧ hd G e = v) := fun h =>
        hne (Subtype.ext (eq_of_ends G e (Or.inl h)))
      have h2 : ¬ (tl G e = v ∧ hd G e = u) := fun h =>
        hne (Subtype.ext (eq_of_ends G e (Or.inr h)))
      rw [if_neg h1, if_neg h2]
      ring
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  rcases ends_of_eq G ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ (x := u) (y := v) rfl with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [if_pos ⟨h1, h2⟩, if_neg (fun h : _ ∧ _ => huv.ne (h1.symm.trans h.1))]
    ring
  · right
    rw [if_neg (fun h : _ ∧ _ => huv.ne (h.1.symm.trans h1)), if_pos ⟨h1, h2⟩]
    ring

lemma toFun_sum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (φ : G.edgeSet → ℤ) (u : V) : ∑ v, toFun G φ u v = net (tl G) (hd G) φ u := by
  unfold toFun net
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have h1 : ∑ v : V, (if tl G e = u ∧ hd G e = v then (1 : ℤ) else 0) =
      if tl G e = u then 1 else 0 := by
    by_cases h : tl G e = u <;> simp [h]
  have h2 : ∑ v : V, (if tl G e = v ∧ hd G e = u then (1 : ℤ) else 0) =
      if hd G e = u then 1 else 0 := by
    by_cases h : hd G e = u <;> simp [h]
  rw [h1, h2]
  split_ifs <;> ring

/-- Jaeger's theorem for simple graphs, in the encoding by an antisymmetric function. -/
theorem simple_flow {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (h4 : G.IsEdgeConnected 4) :
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧ (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 4) ∧ ∀ u, ∑ v, f u v = 0 := by
  obtain ⟨φ1, φ2, hn1, hn2, hv1, hv2, hne⟩ := core (tl G) (hd G) (simple_h4 G h4)
  refine ⟨toFun G (fun e => φ1 e + 2 * φ2 e), toFun_antisymm G _, toFun_nonadj G _,
    fun u v huv => ?_, fun u => ?_⟩
  · have h1 := hv1 ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩
    have h2 := hv2 ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩
    have h3 := hne ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩
    have h : toFun G (fun e => φ1 e + 2 * φ2 e) u v =
          φ1 ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ +
            2 * φ2 ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ ∨
        toFun G (fun e => φ1 e + 2 * φ2 e) u v =
          -(φ1 ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩ +
            2 * φ2 ⟨s(u, v), (SimpleGraph.mem_edgeSet G).2 huv⟩) :=
      toFun_adj G (fun e => φ1 e + 2 * φ2 e) u v huv
    have hval : toFun G (fun e => φ1 e + 2 * φ2 e) u v = 1 ∨
        toFun G (fun e => φ1 e + 2 * φ2 e) u v = -1 ∨
        toFun G (fun e => φ1 e + 2 * φ2 e) u v = 2 ∨
        toFun G (fun e => φ1 e + 2 * φ2 e) u v = -2 ∨
        toFun G (fun e => φ1 e + 2 * φ2 e) u v = 3 ∨
        toFun G (fun e => φ1 e + 2 * φ2 e) u v = -3 := by
      omega
    rcases hval with h | h | h | h | h | h <;> rw [h] <;> norm_num
  · rw [toFun_sum, net_lin, hn1, hn2]
    ring

end OMA.Jaeger4

open OMA.Jaeger4 in
theorem OMA.solution : OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1.H1 := by
  intro V _ G h4
  classical
  obtain ⟨f, h1, h2, h3, h5⟩ := simple_flow G h4
  exact ⟨f, h1, h2, fun u v huv => ⟨(h3 u v huv).1, lt_trans (h3 u v huv).2 (by norm_num)⟩, h5⟩
