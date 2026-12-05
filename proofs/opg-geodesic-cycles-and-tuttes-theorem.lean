import OMAStatements.S_opg_geodesic_cycles_and_tuttes_theorem

open SimpleGraph SimpleGraph.Walk
open OMA.S_opg_geodesic_cycles_and_tuttes_theorem

namespace Geo

variable {V : Type} {G : SimpleGraph V} {u v z : V}

-- 同一个求和既可计算实数长度，也可计算模二标记。
def wt {A : Type} [AddCommMonoid A] (f : Sym2 V → A) (p : G.Walk u v) : A :=
  (p.edges.map f).sum

@[simp] lemma wt_nil {A : Type} [AddCommMonoid A] (f : Sym2 V → A) :
    wt f (.nil : G.Walk v v) = 0 := rfl

@[simp] lemma wt_cons {A : Type} [AddCommMonoid A] (f : Sym2 V → A)
    (h : G.Adj u v) (p : G.Walk v z) : wt f (p.cons h) = f s(u,v) + wt f p := by
  simp [wt]

@[simp] lemma wt_append {A : Type} [AddCommMonoid A] (f : Sym2 V → A)
    (p : G.Walk u v) (q : G.Walk v z) : wt f (p.append q) = wt f p + wt f q := by
  simp [wt]

@[simp] lemma wt_reverse {A : Type} [AddCommMonoid A] (f : Sym2 V → A)
    (p : G.Walk u v) : wt f p.reverse = wt f p := by
  simp [wt, List.map_reverse]

@[simp] lemma wt_copy {A : Type} [AddCommMonoid A] (f : Sym2 V → A)
    (p : G.Walk u v) {u' v' : V} (a : u = u') (b : v = v') :
    wt f (p.copy a b) = wt f p := by subst_vars; rfl

variable {ℓ : Sym2 V → ℝ}

lemma wt_nonneg (h : ∀ e ∈ G.edgeSet, 0 < ℓ e) (p : G.Walk u v) : 0 ≤ wt ℓ p := by
  induction p with
  | nil => simp
  | cons a p ih => exact (wt_cons ..).ge.trans' (add_nonneg (h _ a).le ih)

lemma parity_double : ∀ a : ZMod 2, a+a = 0 := by decide

-- 在奇闭游走中提取一个不更长的奇圈。
lemma extract_cycle (h : ∀ e ∈ G.edgeSet, 0 < ℓ e) (f : Sym2 V → ZMod 2)
    {u : V} (c : G.Walk u u) (ho : wt f c ≠ 0) :
    ∃ (v : V) (d : G.Walk v v), d.IsCycle ∧ wt f d ≠ 0 ∧ wt ℓ d ≤ wt ℓ c := by
  match c with
  | .nil => simp at ho
  | .cons a p =>
    rename_i vv
    by_cases hp : p.IsPath
    · by_cases he : s(vv,u) ∈ p.edges
      · have hh := hp.eq_adj_toWalk_of_mem_edges he
        rw [hh] at ho
        simp [wt, Sym2.eq_swap, parity_double] at ho
      · exact ⟨_, _, (cons_isCycle_iff ..).2 ⟨hp, by simpa [Sym2.eq_swap] using he⟩, ho, le_rfl⟩
    · rw [isPath_iff_isSubwalk_imp_nil] at hp
      push Not at hp
      obtain ⟨x, d, ⟨l,r,heq⟩, hd⟩ := hp
      rw [heq] at ho ⊢
      have hdpos := not_nil_iff_lt_length.mp hd
      by_cases hf : wt f d = 0
      · have ho' : wt f ((l.append r).cons a) ≠ 0 := by simpa [hf] using ho
        obtain ⟨y, q, hq, hodd, hw⟩ := extract_cycle h f _ ho'
        refine ⟨y, q, hq, hodd, hw.trans ?_⟩
        simp only [wt_cons, wt_append]
        linarith [wt_nonneg h d]
      · obtain ⟨y, q, hq, hodd, hw⟩ := extract_cycle h f d hf
        refine ⟨y, q, hq, hodd, hw.trans ?_⟩
        simp only [wt_cons, wt_append]
        linarith [h s(u,vv) a, wt_nonneg h l, wt_nonneg h r]
termination_by c.length
decreasing_by all_goals simp_all only [length_cons, length_append]; omega

-- 在有限个简单圈里取最小值，再同所有奇闭游走比较。
lemma min_odd [Fintype V] (h : ∀ e ∈ G.edgeSet, 0 < ℓ e) (f : Sym2 V → ZMod 2)
    (ex : ∃ (v : V) (d : G.Walk v v), wt f d ≠ 0) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ wt f c ≠ 0 ∧
      ∀ (x : V) (d : G.Walk x x), wt f d ≠ 0 → wt ℓ c ≤ wt ℓ d := by
  classical
  let n := G.edgeFinset.card + 1
  let T := (x : V) × {p : G.Walk x x // p.length < n}
  let s : Finset T := Finset.univ.filter fun t => t.2.1.IsCycle ∧ wt f t.2.1 ≠ 0
  have pack (x : V) (p : G.Walk x x) (hp : p.IsCycle) (ht : wt f p ≠ 0) :
      ∃ t ∈ s, wt ℓ t.2.1 = wt ℓ p := by
    have hb := hp.isTrail.length_le_card_edgeFinset
    exact ⟨⟨x, p, by dsimp [n]; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ht⟩, rfl⟩
  obtain ⟨x,p,ht⟩ := ex
  obtain ⟨y,d,hd,hs,-⟩ := extract_cycle h f p ht
  obtain ⟨t,ht,-⟩ := pack y d hd hs
  obtain ⟨a,ha,hm⟩ := s.exists_min_image (fun t => wt ℓ t.2.1) ⟨t,ht⟩
  obtain ⟨-,hc,hf⟩ := Finset.mem_filter.mp ha
  refine ⟨_, _, hc, hf, fun x p hp => ?_⟩
  obtain ⟨v,q,hq,hh,hw⟩ := extract_cycle h f p hp
  obtain ⟨t,ht,he⟩ := pack v q hq hh
  exact (hm _ ht).trans (he.trans_le hw)

-- 前缀的权重等于按位置求和。
lemma wt_take_sum (p : G.Walk u v) (n : ℕ) (hn : n ≤ p.length) :
    wt ℓ (p.take n) = ∑ i ∈ Finset.range n, ℓ s(p.getVert i, p.getVert (i+1)) := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    have hn' : n < p.edges.length := by simpa using hn
    rw [Finset.sum_range_succ, ← ih (by omega)]
    simp only [wt, edges_take, List.take_succ_eq_append_getElem hn', List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      getElem_edges]

-- 用两段弧各拼一次捷径；两条新闭游走之和与原圈有相同奇偶性。
lemma odd_geodesic (f : Sym2 V → ZMod 2) {c : G.Walk u u} (ho : wt f c ≠ 0)
    (hm : ∀ (x : V) (d : G.Walk x x), wt f d ≠ 0 → wt ℓ c ≤ wt ℓ d) :
    Geodesic ℓ c := by
  intro i j hij hj p
  let a := c.take i
  let b : G.Walk (c.getVert i) (c.getVert j) := ((c.drop i).take (j-i)).copy rfl (by simp [Nat.add_sub_of_le hij.le])
  let d := c.drop j
  have hab {A : Type} [AddCommMonoid A] (k : Sym2 V → A) :
      wt k (c.take j) = wt k a + wt k b := by
    have hh := congrArg (wt k) (c.take_add_eq i (j-i))
    calc
      wt k (c.take j) = wt k (c.take (i+(j-i))) := congrArg (fun n => wt k (c.take n)) (by omega)
      _ = _ := by simpa only [a,b,wt_copy,wt_append] using hh
  have habd {A : Type} [AddCommMonoid A] (k : Sym2 V → A) :
      wt k c = wt k a + wt k b + wt k d := by
    calc
      wt k c = wt k ((c.take j).append (c.drop j)) := by rw [append_take_drop_eq]
      _ = _ := by rw [wt_append, hab k]
  have harc : arc ℓ c i j = wt ℓ b := by
    rw [arc, Finset.sum_Ico_eq_sub _ hij.le, ← wt_take_sum c j hj.le,
      ← wt_take_sum c i (by omega), hab ℓ]
    dsimp [a]
    abel
  have hall : arc ℓ c 0 c.length = wt ℓ c := by
    rw [arc, Nat.Ico_zero_eq_range, ← wt_take_sum c c.length le_rfl]
    rw [c.take_of_length_le le_rfl, wt_copy]
  rw [harc, hall]
  change min _ _ ≤ wt ℓ p
  by_cases hs : wt f (b.append p.reverse) = 0
  · have hn : wt f ((a.append p).append d) ≠ 0 := by
      intro he
      apply ho
      rw [habd f]
      simp only [wt_append, wt_reverse] at hs he
      have heq : wt f b = wt f p := by
        have h2 : wt f p + wt f p = 0 := parity_double _
        exact add_right_cancel (hs.trans h2.symm)
      rwa [heq]
    have hw := hm _ _ hn
    simp only [wt_append] at hw
    rw [habd ℓ] at hw
    exact (min_le_left _ _).trans (by linarith)
  · have hw := hm _ _ hs
    simp only [wt_append, wt_reverse] at hw
    exact (min_le_right _ _).trans (by linarith)

-- 在有限个简单路径中取最小值。删去闭合段只会缩短游走。
lemma shortest [Fintype V] (h : ∀ e ∈ G.edgeSet, 0 < ℓ e) (p : G.Walk u v) :
    ∃ q : G.Walk u v, ∀ r : G.Walk u v, wt ℓ q ≤ wt ℓ r := by
  classical
  let T := {q : G.Walk u v // q.length < Fintype.card V}
  let t : T := ⟨p.bypass, p.bypass_isPath.length_lt⟩
  obtain ⟨q,-,hm⟩ := (Finset.univ : Finset T).exists_min_image (fun q => wt ℓ q.1)
    ⟨t, Finset.mem_univ _⟩
  refine ⟨q.1, fun r => (hm ⟨r.bypass,r.bypass_isPath.length_lt⟩ (Finset.mem_univ _)).trans ?_⟩
  apply (r.edges_bypass_sublist_edges.map ℓ).sum_le_sum
  intro b hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
  exact (h e (r.edges_subset_edgeSet he)).le

def Tight (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (a b : V) : Prop :=
  ∀ p : G.Walk a b, ℓ s(a,b) ≤ wt ℓ p

lemma tight_symm (h : Tight G ℓ u v) : Tight G ℓ v u := by
  intro p
  simpa [Sym2.eq_swap] using h p.reverse

-- 若子图保留所有紧边，任何最短游走均可在其中重走。
lemma replay {H : SimpleGraph V}
    (keep : ∀ a b, G.Adj a b → Tight G ℓ a b → H.Adj a b)
    (p : G.Walk u v) (hm : ∀ q : G.Walk u v, wt ℓ p ≤ wt ℓ q) :
    ∃ r : H.Walk u v, wt ℓ r = wt ℓ p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons a b z hab q ih =>
    have hq : ∀ r : G.Walk b z, wt ℓ q ≤ wt ℓ r := by
      intro r
      simpa only [wt_cons, add_le_add_iff_left] using hm (r.cons hab)
    have ht : Tight G ℓ a b := by
      intro r
      simpa only [wt_cons, wt_append, add_le_add_iff_right] using hm (r.append q)
    obtain ⟨r,hr⟩ := ih hq
    exact ⟨r.cons (keep a b hab ht), by simp [hr]⟩

lemma lift_geodesic [Fintype V] {H : SimpleGraph V} (sub : H ≤ G)
    (h : ∀ e ∈ G.edgeSet, 0 < ℓ e)
    (keep : ∀ a b, G.Adj a b → Tight G ℓ a b → H.Adj a b)
    (c : H.Walk u u) (hg : Geodesic ℓ c) : Geodesic ℓ (c.mapLe sub) := by
  intro i j hij hj p
  have hv (n : ℕ) : (c.mapLe sub).getVert n = c.getVert n := c.getVert_map (.ofLE sub) n
  let p' := p.copy (hv i) (hv j)
  obtain ⟨q,hm⟩ := shortest h p'
  obtain ⟨r,hr⟩ := replay keep q hm
  have hc := hg i j hij (by rwa [length_mapLe] at hj) r
  have hw := hc.trans (hr.trans_le (hm p'))
  simpa only [arc, hv, length_mapLe, p', wt_copy] using! hw

-- 一个紧边三角形中，每对顶点之间至少有一段弧是最短路。
def triangle {a b c : V} (h : G.Adj a b) (k : G.Adj b c) (m : G.Adj c a) : G.Walk a a :=
  .cons h (.cons k (.cons m .nil))

lemma triangle_cycle {a b c : V} (h : G.Adj a b) (k : G.Adj b c) (m : G.Adj c a) :
    (triangle h k m).IsCycle := by
  rw [triangle, cons_isCycle_iff]
  simp [isPath_def, h.ne, k.ne, m.ne, h.ne.symm, m.ne.symm]

lemma triangle_geodesic {a b c : V} (h : G.Adj a b) (k : G.Adj b c) (m : G.Adj c a)
    (ha : Tight G ℓ a b) (hb : Tight G ℓ b c) (hc : Tight G ℓ c a) :
    Geodesic ℓ (triangle h k m) := by
  intro i j hij hj p
  have hj' : j < 3 := hj
  interval_cases j <;> interval_cases i
  all_goals simp only [triangle, arc, length_cons, length_nil, Nat.reduceAdd,
    Nat.Ico_zero_eq_range, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, getVert_zero, getVert_cons_succ, Nat.Ico_succ_singleton, Finset.sum_singleton]
  · exact (min_le_left _ _).trans (ha p)
  · apply (min_le_right _ _).trans
    calc
      _ = ℓ s(c,a) := by abel
      _ ≤ wt ℓ (p : G.Walk a c).reverse := hc _
      _ = _ := wt_reverse ℓ (p : G.Walk a c)
  · exact (min_le_left _ _).trans (hb p)

lemma tight_congr {a b c d : V} (he : s(a,b) = s(c,d)) (h : Tight G ℓ a b) : Tight G ℓ c d := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h
  · exact tight_symm h

abbrev Vertex := Fin 8

-- 余数对应四面体顶点的编号，前四点为核心，后四点为面心。
def graph : SimpleGraph Vertex where
  Adj a b := (a.val < 4 ∨ b.val < 4) ∧ a.val % 4 ≠ b.val % 4
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨by simp⟩

instance : DecidableRel graph.Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val < 4 ∨ b.val < 4) ∧ a.val % 4 ≠ b.val % 4))

-- 删除至多两点时，每个剩余点仍能用至多一步进入核心团。
set_option maxRecDepth 4096 in
lemma survivors : ∀ S : Finset Vertex, S.card ≤ 2 →
    (∃ a ∉ S, a.val < 4) ∧ ∀ x : Vertex, x ∉ S →
      ∃ a ∉ S, a.val < 4 ∧ (x = a ∨ graph.Adj x a) := by decide

lemma three_connected : ThreeConnected graph := by
  refine ⟨by decide, fun S hs => ?_⟩
  obtain ⟨⟨a,ha,hac⟩,hall⟩ := survivors S hs
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨a,ha⟩, fun x => ?_⟩
  obtain ⟨b,hb,hbc,hxb⟩ := hall x.val x.property
  let a' : {x : Vertex // x ∉ S} := ⟨a,ha⟩
  let b' : {x : Vertex // x ∉ S} := ⟨b,hb⟩
  let H := graph.induce {x | x ∉ S}
  have hab : H.Reachable a' b' := by
    by_cases he : a = b
    · have eq : a' = b' := Subtype.ext he
      exact eq ▸ Reachable.rfl
    · apply Adj.reachable
      change graph.Adj a b
      exact ⟨Or.inl hac, by simpa [Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hbc, Fin.ext_iff] using he⟩
  apply hab.trans
  rcases hxb with hxb | hxb
  · exact (Subtype.ext hxb : x = b') ▸ Reachable.rfl
  · exact (show H.Adj b' x from hxb.symm).reachable

-- 周边圈在其顶点诱导子图中各点度数均为二，且余图的非唯一顶点有邻点。
set_option maxRecDepth 4096 in
lemma support_test : ∀ S : Finset Vertex, S.Nonempty →
    (∀ a ∈ S, (S.filter (graph.Adj a)).card = 2) →
    (∀ a ∉ S, (∃ b ∉ S, b ≠ a) → ∃ b ∉ S, graph.Adj a b) →
    S.card = 3 ∧ ∃ a ∈ S, 4 ≤ a.val := by decide

lemma peripheral_shape {x : Vertex} (c : graph.Walk x x) (hc : c.IsCycle)
    (hp : Peripheral graph c) : c.length = 3 ∧ ∃ a ∈ c.support, 4 ≤ a.val := by
  let S := c.support.toFinset
  have test := support_test S ⟨x, List.mem_toFinset.mpr c.start_mem_support⟩
  have deg (a : Vertex) (ha : a ∈ S) : (S.filter (graph.Adj a)).card = 2 := by
    have ha' : a ∈ c.support := List.mem_toFinset.mp ha
    have he : ((S.filter (graph.Adj a) : Finset Vertex) : Set Vertex) = c.toSubgraph.neighborSet a := by
      ext b
      simp only [Finset.mem_coe, Finset.mem_filter, S, List.mem_toFinset, Subgraph.mem_neighborSet]
      constructor
      · rintro ⟨hb,hab⟩
        exact c.mem_edges_toSubgraph.mpr (hp.1 a ha' b hb hab)
      · intro hab
        exact ⟨c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hab.symm), c.toSubgraph.adj_sub hab⟩
    simpa only [← he, Set.ncard_coe_finset] using hc.ncard_neighborSet_toSubgraph_eq_two ha'
  have outside (a : Vertex) (ha : a ∉ S) (ex : ∃ b ∉ S, b ≠ a) : ∃ b ∉ S, graph.Adj a b := by
    obtain ⟨b,hb,hne⟩ := ex
    let a' : {x : Vertex // x ∉ c.support} := ⟨a, by simpa [S] using ha⟩
    let b' : {x : Vertex // x ∉ c.support} := ⟨b, by simpa [S] using hb⟩
    obtain ⟨p⟩ := hp.2 a' b'
    have nh : ¬p.Nil := p.not_nil_of_ne (fun he => hne (congrArg Subtype.val he).symm)
    exact ⟨p.snd.val, fun he => p.snd.property (List.mem_toFinset.mp he), p.adj_snd nh⟩
  obtain ⟨hs, hv⟩ := test deg outside
  refine ⟨?_, by simpa [S] using hv⟩
  have hcard : S.card = c.length := by
    cases c with
    | nil => exact False.elim (hc.not_nil (by simp))
    | cons a p =>
      have hn := ((cons_isCycle_iff ..).mp hc).1.support_nodup
      simp [S, p.end_mem_support, List.toFinset_card_of_nodup hn]
  omega

-- 六条核心边按字典序编号。
def ends : Fin 6 → Vertex × Vertex := ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)]

def core (i : Fin 6) : Sym2 Vertex := s((ends i).1, (ends i).2)

def cut (i j : Fin 6) : SimpleGraph Vertex := graph.deleteEdges {core i, core j}

instance (i j : Fin 6) : DecidableRel (cut i j).Adj := by
  unfold cut
  infer_instance

def mark (M : Finset (Sym2 Vertex)) (e : Sym2 Vertex) : ZMod 2 := if e ∈ M then 1 else 0

-- 每个保留下来的含面心三角形标记和为零，但存在标记和为一的四边形。
def Certificate (i j : Fin 6) (M : Finset (Sym2 Vertex)) (a b c d : Vertex) : Prop :=
  (∀ x y z : Vertex, (cut i j).Adj x y → (cut i j).Adj y z → (cut i j).Adj z x →
    (4 ≤ x.val ∨ 4 ≤ y.val ∨ 4 ≤ z.val) →
    mark M s(x,y) + mark M s(y,z) + mark M s(z,x) = 0) ∧
  (cut i j).Adj a b ∧ (cut i j).Adj b c ∧ (cut i j).Adj c d ∧ (cut i j).Adj d a ∧
  mark M s(a,b) + mark M s(b,c) + mark M s(c,d) + mark M s(d,a) ≠ 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma certificates (i j : Fin 6) (h : i < j) :
    ∃ (M : Finset (Sym2 Vertex)) (a b c d : Vertex), Certificate i j M a b c d := by
  have cases : (i = 0 ∧ j = 1) ∨
      (i = 0 ∧ j = 2) ∨
      (i = 0 ∧ j = 3) ∨
      (i = 0 ∧ j = 4) ∨
      (i = 0 ∧ j = 5) ∨
      (i = 1 ∧ j = 2) ∨
      (i = 1 ∧ j = 3) ∨
      (i = 1 ∧ j = 4) ∨
      (i = 1 ∧ j = 5) ∨
      (i = 2 ∧ j = 3) ∨
      (i = 2 ∧ j = 4) ∨
      (i = 2 ∧ j = 5) ∨
      (i = 3 ∧ j = 4) ∨
      (i = 3 ∧ j = 5) ∨
      (i = 4 ∧ j = 5) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨{s(0,7)}, 0, 3, 1, 7, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(0,6)}, 0, 2, 1, 6, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(1,7)}, 0, 3, 1, 7, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(1,6)}, 0, 2, 1, 6, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(0,2), s(0,7), s(2,5)}, 0, 2, 1, 3, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(0,5)}, 0, 1, 2, 5, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(2,7)}, 0, 3, 2, 7, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(0,1), s(0,7), s(1,6)}, 0, 1, 2, 3, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(2,5)}, 0, 1, 2, 5, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(0,1), s(0,6), s(1,7)}, 0, 1, 3, 2, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(3,6)}, 0, 2, 3, 6, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(3,5)}, 0, 1, 3, 5, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(1,4)}, 0, 1, 4, 2, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(2,4)}, 0, 1, 4, 2, ?_⟩
    unfold Certificate
    constructor <;> decide
  · refine ⟨{s(3,4)}, 0, 1, 4, 3, ?_⟩
    unfold Certificate
    constructor <;> decide

-- 去掉任何一条指定的核心边，余下的核心边中仍有一个三角形。
lemma two_loose {ℓ : Sym2 Vertex → ℝ}
    (allp : ∀ (v : Vertex) (p : graph.Walk v v), p.IsCycle → Geodesic ℓ p → Peripheral graph p) :
    ∃ i j : Fin 6, i < j ∧ ¬ Tight graph ℓ (ends i).1 (ends i).2 ∧
      ¬ Tight graph ℓ (ends j).1 (ends j).2 := by
  let T (i : Fin 6) := Tight graph ℓ (ends i).1 (ends i).2
  have forbid (a b c : Vertex) (ha : a.val < 4) (hb : b.val < 4) (hc : c.val < 4)
      (h : graph.Adj a b) (k : graph.Adj b c) (m : graph.Adj c a)
      (h1 : Tight graph ℓ a b) (h2 : Tight graph ℓ b c) (h3 : Tight graph ℓ a c) : False := by
    have hp := allp _ _ (triangle_cycle h k m) (triangle_geodesic h k m h1 h2 (tight_symm h3))
    obtain ⟨-, x,hx,hs⟩ := peripheral_shape _ (triangle_cycle h k m) hp
    simp [triangle] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have other (i : Fin 6) : ∃ j : Fin 6, j ≠ i ∧ ¬ T j := by
    by_contra hn
    have good (j : Fin 6) (hj : j ≠ i) : T j := by
      by_contra h
      exact hn ⟨j,hj,h⟩
    fin_cases i
    · exact forbid 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (good 3 (by decide)) (good 5 (by decide)) (good 4 (by decide))
    · exact forbid 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (good 3 (by decide)) (good 5 (by decide)) (good 4 (by decide))
    · exact forbid 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (good 3 (by decide)) (good 5 (by decide)) (good 4 (by decide))
    · exact forbid 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (good 1 (by decide)) (good 5 (by decide)) (good 2 (by decide))
    · exact forbid 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (good 1 (by decide)) (good 5 (by decide)) (good 2 (by decide))
    · exact forbid 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (good 0 (by decide)) (good 4 (by decide)) (good 2 (by decide))
  obtain ⟨i,-,hi⟩ := other 0
  obtain ⟨j,hne,hj⟩ := other i
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨j,i,h,hj,hi⟩
  · exact ⟨i,j,h,hi,hj⟩

lemma even_triangle {i j : Fin 6} {M : Finset (Sym2 Vertex)}
    (hf : ∀ x y z : Vertex, (cut i j).Adj x y → (cut i j).Adj y z → (cut i j).Adj z x →
      (4 ≤ x.val ∨ 4 ≤ y.val ∨ 4 ≤ z.val) →
      mark M s(x,y) + mark M s(y,z) + mark M s(z,x) = 0)
    {x : Vertex} (c : (cut i j).Walk x x) (hl : c.length = 3) (hs : ∃ v ∈ c.support, 4 ≤ v.val) :
    wt (mark M) c = 0 := by
  match c with
  | .nil => simp at hl
  | .cons _ .nil => simp at hl
  | .cons _ (.cons _ .nil) => simp at hl
  | .cons h (.cons k (.cons m .nil)) =>
    have he := hf _ _ _ h k m
    obtain ⟨v,hv,hs⟩ := hs
    simp at hv
    have hface : _ := he (by rcases hv with rfl | rfl | rfl | rfl <;> tauto)
    simpa [add_assoc] using hface
  | .cons _ (.cons _ (.cons _ (.cons _ p))) =>
    simp only [length_cons] at hl
    omega

lemma impossible (ℓ : Sym2 Vertex → ℝ) (pos : ∀ e ∈ graph.edgeSet, 0 < ℓ e)
    (allp : ∀ (v : Vertex) (p : graph.Walk v v), p.IsCycle → Geodesic ℓ p → Peripheral graph p) :
    False := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_loose allp
  have sub : cut i j ≤ graph := graph.deleteEdges_le _
  have keep (a b : Vertex) (h : graph.Adj a b) (ht : Tight graph ℓ a b) : (cut i j).Adj a b := by
    apply deleteEdges_adj.mpr
    refine ⟨h, ?_⟩
    rintro (he | he)
    · exact hi (tight_congr he ht)
    · exact hj (tight_congr he ht)
  obtain ⟨M,a,b,c,d,ht,hab,hbc,hcd,hda,hn⟩ := certificates i j hij
  let w : (cut i j).Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hw : wt (mark M) w ≠ 0 := by simpa [w,add_assoc] using hn
  have pos' (e) (he : e ∈ (cut i j).edgeSet) : 0 < ℓ e := pos e (edgeSet_mono sub he)
  obtain ⟨v,q,hc,ho,hm⟩ := min_odd pos' (mark M) ⟨a,w,hw⟩
  have hg := lift_geodesic sub pos keep q (odd_geodesic (mark M) ho hm)
  have hcy := hc.mapLe sub
  obtain ⟨hlen,hface⟩ := peripheral_shape _ hcy (allp v _ hcy hg)
  rw [length_mapLe] at hlen
  rw [support_mapLe_eq_support] at hface
  exact ho (even_triangle ht q hlen hface)

end Geo

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_geodesic_cycles_and_tuttes_theorem.main) := by
  intro h
  obtain ⟨ℓ,hpos,hp⟩ := h Geo.Vertex Geo.graph Geo.three_connected
  exact Geo.impossible ℓ hpos hp
