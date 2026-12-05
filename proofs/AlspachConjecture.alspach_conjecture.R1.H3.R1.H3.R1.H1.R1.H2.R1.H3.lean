import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! The odd-order two-Hamilton construction. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

theorem join_complement [Fintype V] [DecidableEq V] {m r : Multiset ℕ}
    (a : Realizes G m) (b : Realizes Gᶜ r) : Realizes (completeGraph V) (m + r) := by
  apply join (K := completeGraph V) le_top le_top _ a b
  intro e he
  induction e using Sym2.ind with
  | h u v =>
    change u ≠ v at he
    exact and_iff_right he

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_quads {n a : ℕ} [NeZero n] (pos : 1 ≤ a) (bound : 2*(a+3) < n) :
    Realizes (Circulant n (Finset.Icc a (a+3))) (Multiset.replicate n 4) := by
  let S := Finset.Icc a (a+3)
  let G := Circulant n S
  let u : Fin n := a
  let v : Fin n := (2*a+3 : ℕ)
  let w : Fin n := (a+2 : ℕ)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    omega
  have eq1 : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eq2 : s(u,v) = stepEdge u (a+3) := by simp [stepEdge,u,v,two_mul,add_assoc]
  have eq3 : s(v,w) = stepEdge w (a+1) := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    unfold stepEdge
    congr 1
    change ((_ : ℕ) : Fin n) = ((a+2 : ℕ) : Fin n) + ((a+1 : ℕ) : Fin n)
    rw [← Nat.cast_add, show 2*a+3 = (a+2)+(a+1) by omega]
  have eq4 : s(w,(0 : Fin n)) = stepEdge 0 (a+2) := by simp [w,stepEdge]
  have adj (x y p : Fin n) (d : ℕ) (hd : d ∈ S) (eq : s(x,y) = stepEdge p d) : G.Adj x y :=
    (circulant_edge_iff short _).mpr ⟨d,hd,p,eq⟩
  let p : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq1)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq2)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq3)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq4) .nil)))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have uv : u.val = a := Nat.mod_eq_of_lt (by omega)
    have vv : v.val = 2*a+3 := Nat.mod_eq_of_lt (by omega)
    have wv : w.val = a+2 := Nat.mod_eq_of_lt (by omega)
    simp [p, Fin.ext_iff,uv,vv,wv]
    omega
  let c : Cycle G := ⟨0,p,hc⟩
  let o := fun d : ℕ => if d = a+3 then u else if d = a+1 then w else 0
  apply develop short c o
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq1,eq2,eq3,eq4]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+3,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+1,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+2,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    rcases (show d=a ∨ d=a+3 ∨ d=a+1 ∨ d=a+2 by omega) with rfl|rfl|rfl|rfl <;> simp [o]

end TwoHams
end

/- Triples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

private def triangle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (a : G.Adj u v) (b : G.Adj v w) (c : G.Adj w u) : Cycle G where
  base := u
  walk := .cons a (.cons b (.cons c .nil))
  isCycle := by
    have uv := a.ne
    have vw := b.ne
    have wu := c.ne
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp [Walk.edges_cons, Walk.support_cons, *]
    tauto

theorem difference_triple {n a b c : ℕ} [NeZero n] (short : Short n {a,b,c})
    (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (u v w A B C : Fin n)
    (ea : s(u,v) = stepEdge A a) (eb : s(v,w) = stepEdge B b)
    (ec : s(w,u) = stepEdge C c) :
    Realizes (Circulant n {a,b,c}) (Multiset.replicate n 3) := by
  let G := Circulant n {a,b,c}
  have uv : G.Adj u v := (circulant_edge_iff short _).mpr ⟨a,by simp,A,ea⟩
  have vw : G.Adj v w := (circulant_edge_iff short _).mpr ⟨b,by simp,B,eb⟩
  have wu : G.Adj w u := (circulant_edge_iff short _).mpr ⟨c,by simp,C,ec⟩
  let orig := fun d : ℕ => if d = a then A else if d = b then B else C
  apply develop short (triangle uv vw wu) orig
  intro e
  change e ∈ [s(u,v),s(v,w),s(w,u)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton]
  simp only [ea, eb, ec, orig]
  grind

theorem additive_triple {n a b : ℕ} [NeZero n] (ha : 0 < a) (hb : 0 < b)
    (ab : a ≠ b) (hs : 2*(a+b) < n) :
    Realizes (Circulant n {a,b,a+b}) (Multiset.replicate n 3) := by
  have short : Short n {a,b,a+b} := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact difference_triple short ab (by omega) (by omega)
    0 a (a+b : ℕ) 0 a 0 (by simp [stepEdge]) (by simp [stepEdge])
    (by simp [stepEdge])

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

theorem hamTail_of_coprime (odd : Odd n) {w h : ℕ} (total : w+h = n/2)
    (coprime : ∀ d, w < d → d ≤ n/2 → d.Coprime n) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← complement_interval w (by omega)]
  let S := Finset.Icc (w+1) (n/2)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have card : S.card = h := by simp [S]; omega
  rw [← card]
  exact coprime_hams S short fun d hd => coprime d (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hd).2

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

theorem hamTail_of_pairs (odd : Odd n) (pairs : ConsecutivePairs n) {w h : ℕ}
    (total : w+h = n/2) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) := by
  rw [← complement_interval w (by omega)]
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
    obtain ⟨k,hk⟩ := odd
    have half : n/2 = k := by omega
    by_cases hz : h = 0
    · have empty : Finset.Icc (w+1) (n/2) = ∅ := by
        apply Finset.Icc_eq_empty_of_lt; omega
      rw [empty,hz]
      simpa using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
    by_cases one : h = 1
    · have single : Finset.Icc (w+1) (n/2) = {k} := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
      rw [single,one,Multiset.replicate_one]
      have unit : k.Coprime n := by
        rw [hk, Nat.coprime_mul_right_add_right]
        exact Nat.coprime_one_right _
      exact single_ham (by omega) unit
    let A : Finset ℕ := {w+1,w+2}
    let B := Finset.Icc (w+3) (n/2)
    have union : A ∪ B = Finset.Icc (w+1) (n/2) := by
      ext d; simp only [A,B,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have disj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro d da db
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at da
      have := (Finset.mem_Icc.mp db).1
      change w+3 ≤ d at this
      omega
    have short : Short n (A ∪ B) := by
      rw [union]
      intro d hd
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
      omega
    have pair := pairs (w+1) (by omega) (by omega)
    have rest := ih (h-2) (by omega) (w := w+2) (by omega)
    have both := join_jumps short disj pair rest
    rw [union, ← Multiset.replicate_add, show 2+(h-2) = h by omega] at both
    exact both

theorem hamTail_prime (odd : Odd n) (prime : Nat.Prime n) {w h : ℕ} (total : w+h = n/2) :
    Realizes (Circulant n (Finset.Icc 1 w))ᶜ (Multiset.replicate h n) :=
  hamTail_of_coprime odd total fun _ lo hi =>
    (Nat.coprime_of_lt_prime (by omega) (by have := prime.pos; omega) prime).symm

theorem all_hamilton_prime (odd : Odd n) (prime : Nat.Prime n) :
    Realizes (completeGraph (Fin n)) (Multiset.replicate (n/2) n) := by
  have g : Circulant n (Finset.Icc 1 0) = ⊥ := by
    ext; simp [Circulant]
  simpa only [g, compl_bot, completeGraph_eq_top] using hamTail_prime odd prime (w := 0) (h := n/2) (by omega)

theorem one_triangle_orbit_prime (odd : Odd n) (prime : Nat.Prime n) (hn : 11 ≤ n) :
    Realizes (completeGraph (Fin n))
      (Multiset.replicate n 3 + Multiset.replicate (n/2-3) n) := by
  have eq : ({1,2,3} : Finset ℕ) = Finset.Icc 1 3 := by decide
  apply join_complement (G := Circulant n {1,2,3})
  · exact additive_triple (a := 1) (b := 2) (by decide) (by decide) (by decide) (by omega)
  · rw [eq]
    exact hamTail_prime odd prime (by omega)

end TwoHams
end

/- Tables -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

namespace Table

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def follow (u b : V) : List V → Option (G.Walk u b)
  | [] => if h : G.Adj u b then some (.cons h .nil) else none
  | v :: vs => if h : G.Adj u v then (follow v b vs).map (.cons h) else none

def cycle? : List V → Option (Cycle G)
  | [] => none
  | b :: vs => do
    let p ← follow G b b vs
    if h : p.edges.Nodup ∧ ¬ p.Nil ∧ p.support.tail.Nodup then
      return ⟨b,p,by rw [Walk.isCycle_def, Walk.isTrail_def]; simpa only [ne_eq, Walk.eq_nil_iff_nil] using h⟩
    else none

def cycles (rows : List (List V)) := rows.filterMap (cycle? G)

theorem realizes [Fintype V] (rows : List (List V)) (m : Multiset ℕ)
    (coverage : ∀ x y, G.Adj x y →
      ((cycles G rows).filter fun c => decide (s(x,y) ∈ c.edges)).length = 1)
    (sizes : ((cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) : Realizes G m := by
  have hc : IsCycleDecomposition G (cycles G rows : Multiset _) := by
    intro e he
    induction e using Sym2.ind with
    | h x y => exact coverage x y (mem_edgeFinset.mp he)
  unfold Realizes
  refine ⟨(cycles G rows : Multiset (Cycle G)), ?_, ?_⟩
  · convert hc using 0
    congr!
  · simpa only [lengths, Multiset.map_coe] using sizes

end Table

end TwoHams
end

/- Starters -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

def rawSteps (S : Finset ℕ) (o : ℕ → ℕ) :=
  S.image fun d => s(o d,o d+d)

theorem develop_window {k n : ℕ} [NeZero n] {S : Finset ℕ}
    (hk : k ≤ n) (short : Short n S) (c : Cycle (completeGraph (Fin k))) (o : ℕ → ℕ)
    (table : c.edges.toFinset.image (Sym2.map Fin.val) = rawSteps S o) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  let f : completeGraph (Fin k) →g completeGraph (Fin n) := {
    toFun := Fin.castLE hk
    map_rel' := fun h e => h (Fin.ext (congrArg (Fin.val (n := n)) e)) }
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val (n := n)) h)
  let p := c.walk.map f
  have castEdge (a : Sym2 (Fin k)) :
      Sym2.map (fun x : ℕ => (x : Fin n)) (Sym2.map Fin.val a) = Sym2.map f a := by
    induction a using Sym2.ind with
    | h u v =>
      have cast_eq (i : Fin k) : (i.val : Fin n) = f i :=
        Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_le hk))
      simp only [Sym2.map_mk,cast_eq]
  have castStep (d : ℕ) :
      Sym2.map (fun x : ℕ => (x : Fin n)) s(o d,o d+d) = stepEdge (o d : Fin n) d := by
    simp [stepEdge]
  have edges (e : Sym2 (Fin n)) :
      e ∈ p.edges ↔ ∃ d ∈ S, e = stepEdge (o d : Fin n) d := by
    change e ∈ (c.walk.map f).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    constructor
    · rintro ⟨a,ha,rfl⟩
      have mem : Sym2.map Fin.val a ∈ rawSteps S o :=
        table ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp mem
      exact ⟨d,hd,(castEdge a).symm.trans ((congrArg _ eq.symm).trans (castStep d))⟩
    · rintro ⟨d,hd,rfl⟩
      have mem : s(o d,o d+d) ∈ c.edges.toFinset.image (Sym2.map Fin.val) :=
        table.symm ▸ Finset.mem_image_of_mem _ hd
      obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp mem
      exact ⟨a,List.mem_toFinset.mp ha,(castEdge a).symm.trans ((congrArg _ eq).trans (castStep d))⟩
  let G := Circulant n S
  have allEdges : ∀ e ∈ p.edges, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨d,hd,h⟩ := (edges e).mp he
    exact (circulant_edge_iff short _).mpr ⟨d,hd,_,h⟩
  let starter : Cycle G := ⟨_,p.transfer G allEdges,(c.isCycle.map inj).transfer allEdges⟩
  have len : starter.length = c.length := (p.length_transfer _).trans (c.walk.length_map f)
  rw [← len]
  apply develop short starter (fun d => (o d : Fin n))
  intro e
  change e ∈ (p.transfer G allEdges).edges ↔ _
  simpa only [Walk.edges_transfer] using edges e

private def square : Cycle (completeGraph (Fin 6)) :=
  (Table.cycle? _ [0,1,5,3]).get (by decide)

theorem unit_square_orbit {n : ℕ} [NeZero n] (hn : 9 ≤ n) :
    Realizes (Circulant n {1,2,3,4}) (Multiset.replicate n 4) := by
  let o : ℕ → ℕ := fun d => if d = 2 then 3 else if d = 4 then 1 else 0
  have short : Short n {1,2,3,4} := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  exact develop_window (by omega : 6 ≤ n) short square o (by dsimp [o]; decide)

private def pentagon : Cycle (completeGraph (Fin 9)) :=
  (Table.cycle? _ [0,6,8,7,4]).get (by decide)

theorem unit_pentagon_orbit {n : ℕ} [NeZero n] (hn : 13 ≤ n) :
    Realizes (Circulant n {1,2,3,4,6}) (Multiset.replicate n 5) := by
  let o : ℕ → ℕ := fun d => if d = 1 then 7 else if d = 2 then 6 else if d = 3 then 4 else 0
  have short : Short n {1,2,3,4,6} := by
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  exact develop_window (by omega : 9 ≤ n) short pentagon o (by dsimp [o]; decide)

end TwoHams
end

/- OrbitFamilies -/
section
open SimpleGraph

namespace TwoHams

theorem complete_by_units {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) (units : ∀ d ∈ Finset.Icc 1 (n/2) \ S, d.Coprime n)
    {m : Multiset ℕ} (base : Realizes (Circulant n S) m) :
    Realizes (completeGraph (Fin n)) (m + Multiset.replicate (n/2-S.card) n) := by
  let U := Finset.Icc 1 (n/2)
  have full : Circulant n U = completeGraph (Fin n) := by
    have eq := complement_interval (n := n) 0 (Nat.zero_le _)
    have empty : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : Short n U := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have union : S ∪ (U \ S) = U := Finset.union_sdiff_of_subset sub
  have sh : Short n (U \ S) := fun d hd => short d (Finset.mem_sdiff.mp hd).1
  have add := join_jumps (union.symm ▸ short) Finset.disjoint_sdiff
    base (coprime_hams (U \ S) sh units)
  rw [union,full,Finset.card_sdiff_of_subset sub] at add
  simpa [U] using add

theorem one_square_orbit_prime {n : ℕ} [NeZero n] (odd : Odd n) (hp : Nat.Prime n) (hn : 15 ≤ n) :
    Realizes (completeGraph (Fin n))
      (Multiset.replicate n 4 + Multiset.replicate (n/2-4) n) := by
  have hu (d : ℕ) (hd : d ∈ Finset.Icc 1 (n/2) \ {1,2,3,4}) : d.Coprime n := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have sub : {1,2,3,4} ⊆ Finset.Icc 1 (n/2) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    apply Finset.mem_Icc.mpr
    omega
  simpa only [show ({1,2,3,4} : Finset ℕ).card = 4 by decide] using
    complete_by_units odd _ sub hu (unit_square_orbit (by omega))

theorem one_pentagon_orbit_prime {n : ℕ} [NeZero n] (odd : Odd n) (hp : Nat.Prime n) (hn : 15 ≤ n) :
    Realizes (completeGraph (Fin n))
      (Multiset.replicate n 5 + Multiset.replicate (n/2-5) n) := by
  have hu (d : ℕ) (hd : d ∈ Finset.Icc 1 (n/2) \ {1,2,3,4,6}) : d.Coprime n := by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm
  have sub : {1,2,3,4,6} ⊆ Finset.Icc 1 (n/2) := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    apply Finset.mem_Icc.mpr
    omega
  simpa only [show ({1,2,3,4,6} : Finset ℕ).card = 5 by decide] using
    complete_by_units odd _ sub hu (unit_pentagon_orbit (by omega))

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

def middle (n : ℕ) (a : Multiset ℕ) := a.filter fun x => 6 ≤ x ∧ x < n

def Ancestor (n : ℕ) (a : Multiset ℕ) : Prop :=
  (middle n a).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)

theorem normal_form {n : ℕ} {a : Multiset ℕ} (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) :
    a = parts (a.count 3) (a.count 4) (a.count 5) + middle n a + rep (a.count n) n := by
  ext x
  simp only [parts, rep, middle, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_filter]
  by_cases hx : x ∈ a
  · obtain ⟨lo, hi⟩ := bounds x hx
    split_ifs <;> grind
  · have h := Multiset.count_eq_zero.mpr hx
    split_ifs <;> simp_all

theorem middle_sum_lt {n : ℕ} {a : Multiset ℕ} (hn : 0 < n)
    (h : (middle n a).card ≤ 1) : (middle n a).sum < n := by
  rcases Nat.eq_zero_or_pos (middle n a).card with hz | hp
  · simp_all
  · obtain ⟨k, hk⟩ := Multiset.card_eq_one.mp (show (middle n a).card = 1 by omega)
    have hmem : k ∈ middle n a := by simp [hk]
    have hlt := (Multiset.mem_filter.mp hmem).2.2
    simpa [hk] using hlt

theorem choose_two_odd {n : ℕ} (hn : Odd n) : n.choose 2 = n * (n / 2) := by
  obtain ⟨k, rfl⟩ := hn
  rw [Nat.choose_two_right]
  have h : 2 * k + 1 - 1 = k * 2 := by omega
  rw [h, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  congr 1
  omega

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

theorem residual_width {n : ℕ} {a : Multiset ℕ} (ho : Odd n) (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2)
    (anc : Ancestor n a) :
    ∃ w : ℕ, 3 * (a.count 3 % n) + 4 * (a.count 4 % n) + 5 * (a.count 5 % n) +
      (middle n a).sum = w * n ∧ w ≤ 8 ∧ (a.count 5 ≤ 2 → w ≤ 7) := by
  have h := congrArg Multiset.sum (normal_form hn bounds)
  simp only [Multiset.sum_add, sum_parts, rep, Multiset.sum_replicate, smul_eq_mul,
    total, choose_two_odd ho] at h
  let c := fun i => a.count i
  change n * (n / 2) = 3*c 3 + 4*c 4 + 5*c 5 + (middle n a).sum + c n*n at h
  let e := 3*(c 3 % n) + 4*(c 4 % n) + 5*(c 5 % n) + (middle n a).sum
  let b := 3*(c 3 / n) + 4*(c 4 / n) + 5*(c 5 / n) + c n
  have splitSum : n * (n / 2) = e + n*b := by
    rw [h]
    dsimp [e, b]
    have h3 := Nat.mod_add_div (c 3) n
    have h4 := Nat.mod_add_div (c 4) n
    have h5 := Nat.mod_add_div (c 5) n
    nlinarith only [h3, h4, h5]
  have hdvd : n ∣ e := (Nat.dvd_add_iff_left (Nat.dvd_mul_right n b)).mpr
    (splitSum ▸ Nat.dvd_mul_right n (n / 2))
  obtain ⟨w, hw⟩ := hdvd
  refine ⟨w, hw.trans (Nat.mul_comm ..), ?_⟩
  have pos : 0 < n := by omega
  have h3 := Nat.mod_lt (c 3) pos
  have h4 := Nat.mod_lt (c 4) pos
  have h5 := Nat.mod_lt (c 5) pos
  have l3 := Nat.mod_le (c 3) n
  have l4 := Nat.mod_le (c 4) n
  have l5 := Nat.mod_le (c 5) n
  have small := middle_sum_lt pos anc.1
  obtain ⟨_, A, B, C, _, _⟩ := anc
  change 3 ≤ c 5 → 2*c 4+6 ≤ n at A
  change 2 ≤ c 5 → 3*c 3+10 ≤ n at B
  change 1 ≤ c 4 → 1 ≤ c 5 → 3*c 3+9 ≤ n at C
  have low (hl : c 5 ≤ 2) : e < n * 8 := by dsimp [e]; omega
  have high : e < n * 9 := by
    by_cases hl : c 5 ≤ 2
    · have := low hl; omega
    · dsimp [e]; omega
  constructor
  · rw [hw] at high
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left high)
  · intro hl
    have hlow := low hl
    rw [hw] at hlow
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hlow)

end TwoHams
end

/- Selection -/
section
namespace TwoHams

structure Selection (w p q r d : ℕ) (few other : Prop) where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  t : ℕ
  u : ℕ
  v : ℕ
  h : ℕ
  p_eq : p = i+t
  q_eq : q = j+u
  r_eq : r = k+v
  d_eq : d = l+h
  size : ℕ
  width : size = w + 3*i + 4*j + 5*k + l
  range : 2 ≤ size ∧ size ≤ 8
  low : few → size ≤ 7
  tiny : size ≤ 3 → t = 0 ∧ u = 0 ∧ v = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : size = 2 → l = 1
  large : 4 ≤ size → 2 ≤ h ∧ l = 0
  types : (few → v = 0) ∧ (¬ few → t = 0 ∧ u = 0)
  exception : size = 5 → 0 < j ∨ 0 < k ∨ other

theorem select_blocks {w p q r d : ℕ} {few other : Prop}
    (hw : w ≤ 8) (hlow : few → w ≤ 7) (hd : 2 ≤ d)
    (types : (few → r = 0) ∧ (¬ few → p = 0 ∧ q = 0))
    (nontri : q = 0 → r = 0 → other)
    (pos : other → 0 < w) (triWidth : ¬ other → w ≤ 2) :
    Nonempty (Selection w p q r d few other) := by
  classical
  obtain ⟨rf, pq⟩ := types
  by_cases big : 4 ≤ w
  · refine ⟨⟨0,0,0,0,p,q,r,d,by omega,by omega,by omega,by omega,w,by omega,
      by omega,hlow,?_,?_,?_,⟨rf,pq⟩,?_⟩⟩
    all_goals grind
  by_cases hq : 0 < q
  · refine ⟨⟨0,1,0,0,p,q-1,r,d,by omega,by omega,by omega,by omega,w+4,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  by_cases hr : 0 < r
  · refine ⟨⟨0,0,1,0,p,q,r-1,d,by omega,by omega,by omega,by omega,w+5,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  have ho := nontri (by omega) (by omega)
  have hpw := pos ho
  by_cases hp : 0 < p
  · refine ⟨⟨1,0,0,0,p-1,q,r,d,by omega,by omega,by omega,by omega,w+3,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  by_cases addHam : w ≤ 2
  · refine ⟨⟨0,0,0,1,p,q,r,d-1,by omega,by omega,by omega,by omega,w+1,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind
  · refine ⟨⟨0,0,0,0,p,q,r,d,by omega,by omega,by omega,by omega,w,by omega,
      by omega,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals grind

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

structure Partition (n : ℕ) (a : Multiset ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  l : ℕ
  t : ℕ
  q : ℕ
  r : ℕ
  h : ℕ
  w : ℕ
  split : a = smallList n x y z l (middle n a) + bulk n t q r h
  sum_small : (smallList n x y z l (middle n a)).sum = w*n
  widths : 2 ≤ w ∧ w ≤ 8
  few_width : a.count 5 ≤ 2 → w ≤ 7
  tiny : w ≤ 3 → t = 0 ∧ q = 0 ∧ r = 0 ∧ 1 ≤ h ∧ l ≤ 1
  two : w = 2 → l = 1
  large : 4 ≤ w → 2 ≤ h ∧ l = 0
  types : (a.count 5 ≤ 2 → r = 0) ∧ (¬ a.count 5 ≤ 2 → t = 0 ∧ q = 0)
  exception : w = 5 → 0 < y + z + (middle n a).sum

private theorem count_split (c n i t : ℕ) (ht : c / n = i + t) :
    c = (c % n + i*n) + t*n := by
  have := Nat.mod_add_div c n
  rw [ht, Nat.mul_add] at this
  simpa [Nat.mul_comm, Nat.add_assoc] using this.symm

private theorem reassemble (n x y z d i j k l t q r h : ℕ) (E : Multiset ℕ)
    (A : x = x % n + i*n + t*n) (B : y = y % n + j*n + q*n)
    (C : z = z % n + k*n + r*n) (D : d = l+h) :
    parts x y z + E + rep d n =
    smallList n (x%n+i*n) (y%n+j*n) (z%n+k*n) l E + bulk n t q r h := by
  unfold parts smallList bulk
  unfold parts
  nth_rw 1 [A]
  nth_rw 1 [B]
  nth_rw 1 [C]
  rw [D]
  simp only [rep, Multiset.replicate_add]
  abel

private theorem middle_zero {n : ℕ} {a : Multiset ℕ} (h : (middle n a).card ≤ 1)
    (hs : (middle n a).sum = 0) : middle n a = 0 := by
  by_contra hn
  have hc : (middle n a).card ≠ 0 := by simpa using hn
  obtain ⟨v, hv⟩ := Multiset.card_eq_one.mp (show (middle n a).card = 1 by omega)
  have hm : v ∈ middle n a := by simp [hv]
  have := (Multiset.mem_filter.mp hm).2.1
  simp [hv] at hs
  omega

theorem msLemma {n : ℕ} {a : Multiset ℕ} (ho : Odd n) (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2)
    (hams : 2 ≤ a.count n) (anc : Ancestor n a)
    (nonpure : ¬ ∃ x d, a = rep x 3 + rep d n) : Nonempty (Partition n a) := by
  let c := fun i => a.count i
  let E := middle n a
  let other := 0 < c 4 % n + c 5 % n + E.sum
  have posN : 0 < n := by omega
  obtain ⟨w, hw, hwidth, hfew⟩ := residual_width ho hn bounds total anc
  change 3*(c 3 % n)+4*(c 4 % n)+5*(c 5 % n)+E.sum = w*n at hw
  have types : (c 5 ≤ 2 → c 5 / n = 0) ∧ (¬ c 5 ≤ 2 → c 3 / n = 0 ∧ c 4 / n = 0) := by
    obtain ⟨_, A, B, _, _, _⟩ := anc
    change 3 ≤ c 5 → 2*c 4+6 ≤ n at A
    change 2 ≤ c 5 → 3*c 3+10 ≤ n at B
    exact ⟨fun _ => Nat.div_eq_of_lt (by omega), fun _ =>
      ⟨Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)⟩⟩
  have nontri (hq : c 4 / n = 0) (hr : c 5 / n = 0) : other := by
    by_contra! hf
    change ¬ 0 < c 4 % n + c 5 % n + E.sum at hf
    have A := Nat.mod_add_div (c 4) n
    have B := Nat.mod_add_div (c 5) n
    rw [hq, Nat.mul_zero] at A
    rw [hr, Nat.mul_zero] at B
    have h4 : a.count 4 = 0 := show c 4 = 0 by omega
    have h5 : a.count 5 = 0 := show c 5 = 0 by omega
    have he := middle_zero anc.1 (show E.sum = 0 by omega)
    exact nonpure ⟨a.count 3, a.count n, (normal_form hn bounds).trans (by simp [parts, h4, h5, he, rep])⟩
  have pos (h : other) : 0 < w := by
    change 0 < c 4 % n + c 5 % n + E.sum at h
    by_contra! hz
    have : w = 0 := by omega
    simp [this] at hw
    omega
  have triWidth (h : ¬ other) : w ≤ 2 := by
    change ¬ 0 < c 4 % n + c 5 % n + E.sum at h
    have : w*n < 3*n := by have := Nat.mod_lt (c 3) posN; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
  obtain ⟨s⟩ := select_blocks hwidth hfew hams types nontri pos triWidth
  refine ⟨⟨c 3 % n + s.i*n, c 4 % n + s.j*n, c 5 % n + s.k*n, s.l,
    s.t, s.u, s.v, s.h, s.size, ?_, ?_, s.range, s.low, s.tiny, s.two,
    s.large, s.types, ?_⟩⟩
  · exact (normal_form hn bounds).trans (reassemble _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (count_split _ _ _ _ s.p_eq) (count_split _ _ _ _ s.q_eq)
      (count_split _ _ _ _ s.r_eq) s.d_eq)
  · simp only [smallList, Multiset.sum_add, sum_parts, rep, Multiset.sum_replicate,
      smul_eq_mul, s.width]
    change 3 * _ + 4 * _ + 5 * _ + E.sum + _ = _
    nlinarith only [hw]
  · intro hs
    rcases s.exception hs with hj | hk | he
    · have := Nat.mul_pos hj posN; omega
    · have := Nat.mul_pos hk posN; omega
    · change 0 < c 4 % n + c 5 % n + E.sum at he
      change 0 < _ + _ + E.sum
      omega

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

def SmallConstruction (n : ℕ) [NeZero n] : Prop :=
  ∀ (w x y z : ℕ) (E : Multiset ℕ), 3 ≤ w → w ≤ 8 → 2*w+1 ≤ n →
    E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w = 5 → 0 < y+z+E.sum) →
    (smallList n x y z 0 E).sum = w*n →
    Realizes (Circulant n (jumps w)) (smallList n x y z 0 E)

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem square_blocks {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q))) (rep (q*n) 4) := by
  induction q with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ q ih =>
    have rest := ih (by omega)
    let lo := b+4*q+1
    have sq := consecutive_quads (n := n) (a := lo) (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc lo (lo+3) =
        Finset.Icc (b+1) (b+4*(q+1)) := by ext d; simp [lo]; omega
    have short : Short n (Finset.Icc (b+1) (b+4*(q+1))) := by
      intro d hd; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd; omega
    have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc lo (lo+3)) := by
      rw [Finset.disjoint_left]
      intro d h h'
      have := (Finset.mem_Icc.mp h).2
      have := (Finset.mem_Icc.mp h').1
      dsimp [lo] at this
      omega
    have both := join_jumps (union.symm ▸ short) disj rest sq
    rw [union] at both
    rw [show (q+1)*n = q*n+n by ring, rep, Multiset.replicate_add]
    exact both

theorem available_graph {n : ℕ} [NeZero n] (odd : Odd n) (S : Finset ℕ)
    (sub : S ⊆ Finset.Icc 1 (n/2)) :
    Circulant n (Finset.Icc 1 (n/2) \ S) = (Circulant n S)ᶜ := by
  let U := Finset.Icc 1 (n/2)
  have full : Circulant n U = completeGraph (Fin n) := by
    have eq := complement_interval (n := n) 0 (Nat.zero_le _)
    have empty : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
    simpa only [U, Nat.zero_add, empty, compl_bot, completeGraph_eq_top] using eq
  have short : Short n U := by
    intro d hd
    obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd
    obtain ⟨k,hk⟩ := odd
    omega
  have sh := fun d (hd : d ∈ U \ S) => short d (Finset.mem_sdiff.mp hd).1
  have ss := fun d (hd : d ∈ S) => short d (sub hd)
  ext u v
  change s(u,v) ∈ (Circulant n (U \ S)).edgeSet ↔ u ≠ v ∧ s(u,v) ∉ (Circulant n S).edgeSet
  rw [circulant_edge_iff sh,circulant_edge_iff ss]
  constructor
  · intro h
    have ha := (circulant_edge_iff sh _).mpr h
    obtain ⟨d,hd,p,eq⟩ := h
    refine ⟨(show (Circulant n (U \ S)).Adj u v from ha).ne,?_⟩
    rintro ⟨f,hf,q,eq'⟩
    have := (step_unique (sh d hd) (ss f hf) (eq.symm.trans eq')).2
    exact (Finset.mem_sdiff.mp hd).2 (this ▸ hf)
  · rintro ⟨hne,hn⟩
    have ha : (Circulant n U).Adj u v := full ▸ hne
    obtain ⟨d,hd,p,eq⟩ := (circulant_edge_iff short s(u,v)).mp ha
    exact ⟨d,Finset.mem_sdiff.mpr ⟨hd,fun ds => hn ⟨d,ds,p,eq⟩⟩,p,eq⟩

theorem prime_square_complement {n w q h : ℕ} [NeZero n] (odd : Odd n) (prime : Nat.Prime n)
    (hw : 4 ≤ w) (hh : 2 ≤ h) (total : w+4*q+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 q 0 h) := by
  let S := jumps w
  let U := Finset.Icc 1 (n/2)
  let Q := Finset.Icc (w+h+1) (w+h+4*q)
  have bounds (d : ℕ) (hd : d ∈ S) : 1 ≤ d ∧ d ≤ w+1 := by
    dsimp [S,jumps] at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sc : S.card = w := by
    dsimp [S,jumps]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
      simp; omega
    · simp
  have su : S ⊆ U := by intro d hd; have := bounds d hd; apply Finset.mem_Icc.mpr; omega
  let T := U \ S
  have qt : Q ⊆ T := by
    intro d dq
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp dq
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    intro ds
    have := bounds d ds
    omega
  have qc : Q.card = 4*q := by simp [Q]
  have hc : (T \ Q).card = h := by
    rw [Finset.card_sdiff_of_subset qt,qc,show T.card = U.card-S.card from Finset.card_sdiff_of_subset su,sc]
    simp [U]; omega
  have union : Q ∪ (T \ Q) = T := Finset.union_sdiff_of_subset qt
  have short : Short n T := by
    intro d dt
    obtain ⟨_,hi⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp dt).1
    obtain ⟨k,hk⟩ := odd
    omega
  have qs : Realizes (Circulant n Q) (rep (q*n) 4) := square_blocks _ _ (by obtain ⟨k,hk⟩ := odd; omega)
  have hs := coprime_hams (T \ Q)
    (fun d hd => short d (Finset.mem_sdiff.mp hd).1) (fun d hd => by
      have bd := short d (Finset.mem_sdiff.mp hd).1
      exact (Nat.coprime_of_lt_prime (by omega) (by omega) prime).symm)
  have both := join_jumps (union.symm ▸ short) Finset.disjoint_sdiff qs hs
  rw [union, hc, show Circulant n T = (Circulant n S)ᶜ from available_graph odd S su] at both
  simpa [bulk,parts,rep,S] using both

end TwoHams
end

/- PairComplements -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_pairs_prime {n : ℕ} [NeZero n] (hp : n.Prime) : ConsecutivePairs n := by
  intro d pos room
  have sh : Short n {d,d+1} := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    omega
  have units := coprime_hams {d,d+1} sh (fun x hx => by
    obtain ⟨a,b⟩ := sh x hx
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm)
  rwa [Finset.card_pair (by omega : d ≠ d+1)] at units

private theorem pair_adj {n a b : ℕ} [NeZero n] (ha : 0 < a ∧ a < n) (hb : 0 < b ∧ b < n)
    (x y : Fin n) : (Circulant n {a,b}).Adj x y ↔
    (x-y = ↑a ∨ x-y = ↑b) ∨ (y-x = ↑a ∨ y-x = ↑b) := by
  change (x ≠ y ∧ _) ↔ _
  have av : ((a : Fin n)).val = a := Nat.mod_eq_of_lt ha.2
  have bv : ((b : Fin n)).val = b := Nat.mod_eq_of_lt hb.2
  simp only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff,av,bv]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rintro rfl
  simp only [sub_self,Fin.val_zero] at h
  omega

theorem distance_two_pair {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (a : ℕ) (pos : 0 < a) (room : 2*(a+2) < n) :
    Realizes (Circulant n {a,a+2}) (rep 2 n) := by
  have unit : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
  let f (x : Fin n) := 2*x
  have fi : Function.Injective f := by
    intro x y h
    have modEq : 2*x.val ≡ 2*y.val [MOD n] := by
      have h' := congrArg Fin.val h
      simpa [f,Nat.ModEq,Fin.val_mul,show (2 : Fin n).val = 2 from Nat.mod_eq_of_lt (show 2 < n by omega)] using h'
    exact Fin.ext ((modEq.cancel_left_of_coprime unit.symm).eq_of_lt_of_lt x.isLt y.isLt)
  have mul (d u v : ℕ) (hd : 0 < d) (bd : 2*(d+1) < n)
      (uv : {u,v} = ({a,a+2} : Finset ℕ))
      (hu : 0 < u ∧ u < n) (hv : 0 < v ∧ v < n)
      (sign : (f (d : Fin n) = ↑u ∧ f ((d+1 : ℕ) : Fin n) = ↑v) ∨
        (f (d : Fin n) = -↑u ∧ f ((d+1 : ℕ) : Fin n) = -↑v)) :
      Realizes (Circulant n {a,a+2}) (rep 2 n) := by
    rw [← uv]
    have diff (x y : Fin n) : f x - f y = f (x-y) := (mul_sub ..).symm
    apply relabel (G := Circulant n {d,d+1}) _ (pairs d hd bd)
    refine { toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), map_rel_iff' := ?_ }
    intro x y
    change (Circulant n {u,v}).Adj (f x) (f y) ↔ _
    rw [pair_adj hu hv,pair_adj (by omega) (by omega),diff,diff]
    rcases sign with ⟨ua,va⟩|⟨ua,va⟩
    · simp only [← ua,← va,fi.eq_iff]
    · have fd (x y : Fin n) (k b : ℕ) (eq : f (k : Fin n) = -↑b) :
          f (x-y) = ↑b ↔ y-x = ↑k := by
        rw [← fi.eq_iff (a := y-x) (b := (k : Fin n)),eq,← diff,← diff]
        rw [← neg_sub (f x) (f y), neg_inj]
      rw [fd _ _ _ _ ua,fd _ _ _ _ va,fd _ _ _ _ ua,fd _ _ _ _ va,or_comm]
  have cast (t : ℕ) : f (t : Fin n) = ((2*t : ℕ) : Fin n) := by
    apply Fin.ext
    simp [f,Fin.val_mul,Fin.val_natCast]
  obtain ⟨k,hk⟩ := odd
  by_cases even : a%2=0
  · apply mul (a/2) a (a+2) (by omega) (by omega) rfl (by omega) (by omega)
    left
    constructor <;> rw [cast] <;> congr 1 <;> omega
  · let d := (n-(a+2))/2
    have u : 2*d+(a+2) = n := by dsimp [d]; omega
    have v : 2*(d+1)+a = n := by omega
    apply mul d (a+2) a (by dsimp [d]; omega) (by omega) (Finset.pair_comm ..) (by omega) (by omega)
    right
    constructor
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,u,Fin.natCast_self]
    · rw [cast,← add_eq_zero_iff_eq_neg,← Nat.cast_add,v,Fin.natCast_self]

variable {n : ℕ} [NeZero n]

theorem squares_then_hams (odd : Odd n) (pairs : ConsecutivePairs n)
    (b q h : ℕ) (total : b+4*q+h = n/2) :
    Realizes (Circulant n (Finset.Icc (b+1) (n/2))) (rep (q*n) 4 + rep h n) := by
  obtain ⟨k,hk⟩ := odd
  have sq := square_blocks (n := n) b q (by omega)
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs total
  rw [← complement_interval _ (by omega)] at tail
  have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc (b+4*q+1) (n/2) =
      Finset.Icc (b+1) (n/2) := by ext; simp; omega
  have short : Short n (Finset.Icc (b+1) (n/2)) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    omega
  have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc (b+4*q+1) (n/2)) := by
    rw [Finset.disjoint_left]; intro j hj hj'
    have := Finset.mem_Icc.mp hj
    have := Finset.mem_Icc.mp hj'
    omega
  exact union ▸ join_jumps (union.symm ▸ short) disj sq tail

theorem squares_of_pairs (odd : Odd n) (pairs : ConsecutivePairs n)
    (w q h : ℕ) (hw : 4 ≤ w) (hh : 2 ≤ h) (total : w+4*q+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 q 0 h) := by
  by_cases gap : w=5 ∨ w=6
  · obtain ⟨k,hk⟩ := odd
    let U := Finset.Icc 1 (n/2)
    let A : Finset ℕ := {w,w+2}
    let B := Finset.Icc (w+2+1) (n/2)
    have sub : jumps w ⊆ U := by
      intro d hd
      simp only [jumps,if_pos gap,Finset.mem_insert,Finset.mem_Icc] at hd
      apply Finset.mem_Icc.mpr; omega
    have un : A ∪ B = U \ jumps w := by
      ext d
      simp only [A,B,U,jumps,if_pos gap,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,
        Finset.mem_singleton,Finset.mem_Icc]
      omega
    have sh : Short n (U \ jumps w) := by
      intro d hd
      have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
      omega
    have disj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro d da db
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at da
      have := (Finset.mem_Icc.mp db).1
      omega
    have front := distance_two_pair ⟨k,hk⟩ pairs w (by omega) (by omega)
    have rest := squares_then_hams ⟨k,hk⟩ pairs (w+2) q (h-2) (by omega)
    have both := join_jumps (un.symm ▸ sh) disj front rest
    rw [un,show Circulant n (U \ jumps w) = (Circulant n (jumps w))ᶜ from available_graph ⟨k,hk⟩ _ sub] at both
    rw [show rep 2 n + (rep (q*n) 4 + rep (h-2) n) = rep (q*n) 4 + (rep 2 n + rep (h-2) n) by ac_rfl] at both
    simpa only [bulk,parts,Nat.zero_mul,rep,Multiset.replicate_zero,zero_add,add_zero,
      ← Multiset.replicate_add,show 2+(h-2)=h by omega] using both
  · rw [jumps,if_neg gap,← complement_interval w (by omega)]
    simpa only [bulk,parts,Nat.zero_mul,rep,Multiset.replicate_zero,zero_add,add_zero] using
      squares_then_hams odd pairs w q h total

end TwoHams
end

/- MixedRows -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleRow where
  a : ℕ
  b : ℕ
  c : ℕ

structure SquareRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

structure HamiltonRow where
  a : ℕ
  b : ℕ

def TriangleRow.labels (R : TriangleRow) := [R.a,R.b,R.c]
def SquareRow.labels (R : SquareRow) := [R.a,R.b,R.c,R.d]
def HamiltonRow.labels (R : HamiltonRow) := if R.b = 0 then [R.a] else [R.a,R.b]

def TriangleRow.valid (R : TriangleRow) (N : ℕ) := R.a+R.b=R.c ∨ R.a+R.b+R.c=N
def SquareRow.valid (R : SquareRow) := R.a+R.b=R.c+R.d
def HamiltonRow.valid (R : HamiltonRow) (N : ℕ) :=
  if R.b=0 then R.a.Coprime N else R.b=R.a+1 ∨ R.b=R.a+2 ∨ R.a.Coprime N ∧ R.b.Coprime N

instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by unfold TriangleRow.valid; infer_instance
instance SquareRow.decidableValid (R : SquareRow) : Decidable R.valid := by unfold SquareRow.valid; infer_instance
instance HamiltonRow.decidableValid (R : HamiltonRow) (N : ℕ) : Decidable (R.valid N) := by unfold HamiltonRow.valid; split <;> infer_instance

variable {n : ℕ} [NeZero n]

theorem TriangleRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (R : TriangleRow) (ok : R.valid N)
    (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep n 3) := by
  rcases R with ⟨a,b,c⟩
  simp [labels] at nd sh ⊢
  have sa := sh a (by simp)
  have sb := sh b (by simp)
  have sc := sh c (by simp)
  rcases ok with eq|eq
  · change a+b=c at eq
    subst c
    exact additive_triple sa.1 sb.1 nd.1.1 sc.2
  · change a+b+c=N at eq
    have sum : a+b+c=n := by omega
    have cycle := difference_triple sh nd.1.1 nd.2 nd.1.2 (0 : Fin n) a (a+b : ℕ) 0 a (a+b : ℕ)
      (by simp [stepEdge]) (by simp [stepEdge]) (by
        have h : ((a+b : ℕ) : Fin n)+(c : Fin n)=0 := by rw [← Nat.cast_add,sum,Fin.natCast_self]
        simp only [stepEdge,h])
    exact cycle

theorem SquareRow.realizes (R : SquareRow) (ok : R.valid) (nd : R.labels.Nodup)
    (sh : Short n R.labels.toFinset) : Realizes (Circulant n R.labels.toFinset) (rep n 4) := by
  rcases R with ⟨a,b,c,d⟩
  change a+b=c+d at ok
  simp [labels] at nd sh ⊢
  let S : Finset ℕ := {a,b,c,d}
  let G := Circulant n S
  let u : Fin n := ↑a
  let v : Fin n := ↑(a+b)
  let w : Fin n := ↑c
  have ea : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eb : s(u,v) = stepEdge u b := by simp [u,v,stepEdge]
  have ec : s(w,(0 : Fin n)) = stepEdge 0 c := by simp [w,stepEdge]
  have ed : s(v,w) = stepEdge w d := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    change s(w,((a+b : ℕ) : Fin n)) = s(w,((c : Fin n)+(d : Fin n)))
    rw [← Nat.cast_add,ok]
  have adj (x y p : Fin n) (k : ℕ) (hk : k ∈ S) (e : s(x,y) = stepEdge p k) : G.Adj x y :=
    (circulant_edge_iff sh s(x,y)).mpr ⟨k,hk,p,e⟩
  let path : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (by simp [S]) ea) (.cons (adj _ _ _ _ (by simp [S]) eb)
      (.cons (adj _ _ _ _ (by simp [S]) ed) (.cons (adj _ _ _ _ (by simp [S]) ec) .nil)))
  have cyc : path.IsCycle := by
    have ha := sh a (by simp)
    have hb := sh b (by simp)
    have hc := sh c (by simp)
    have hd := sh d (by simp)
    have va : u.val=a := Nat.mod_eq_of_lt (show a<n by omega)
    have vb : v.val=a+b := Nat.mod_eq_of_lt (show a+b<n by omega)
    have vc : w.val=c := Nat.mod_eq_of_lt (show c<n by omega)
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    simp [path,Fin.ext_iff,va,vb,vc]
    omega
  let cycle : Cycle G := ⟨_,path,cyc⟩
  let origin (k : ℕ) : Fin n := if k=b then u else if k=d then w else 0
  apply develop sh cycle origin
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false,ea,eb,ec,ed,Finset.mem_insert,Finset.mem_singleton]
  simp only [origin]
  grind

theorem HamiltonRow.realizes {N : ℕ} (order : N=0 ∨ N=n) (odd : Odd n) (pairs : ConsecutivePairs n)
    (R : HamiltonRow) (ok : R.valid N) (nd : R.labels.Nodup) (sh : Short n R.labels.toFinset) :
    Realizes (Circulant n R.labels.toFinset) (rep R.labels.length n) := by
  rcases R with ⟨a,b⟩
  have unit (x : ℕ) (h : x.Coprime N) : x.Coprime n := by
    rcases order with rfl|rfl
    · simpa using (show x=1 by simpa using h) ▸ Nat.coprime_one_left n
    · exact h
  by_cases z : b=0
  · simp [valid,z] at ok
    simp [labels,z,rep] at sh ⊢
    exact single_ham (sh a (by simp)) (unit a ok)
  · simp [valid,labels,z] at ok sh nd ⊢
    rcases ok with eq|eq|⟨ha,hb⟩
    · subst b
      exact pairs a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact distance_two_pair odd pairs a (sh a (by simp)).1 (sh (a+2) (by simp)).2
    · have both := coprime_hams {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

end TwoHams
end

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem closed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = stepEdge (o i) (d i)) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := Circulant n S
  have sh : Short n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (circulant_edge_iff sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : stepEdge (o i) (d i) = stepEdge (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (step_unique (short i) (short (i+1)) he).2
    exact (by decide : ∀ j : Fin 5, j ≠ j+1) i bad
  let p : G.Walk (x 0) (x 0) :=
    .cons (adj 0) (.cons (adj 1) (.cons (adj 2) (.cons (adj 3) (.cons (adj 4) .nil))))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have h01 := one 0
    have h12 := one 1
    have h23 := one 2
    have h34 := one 3
    have h40 := one 4
    have h02 := two 0
    have h13 := two 1
    have h24 := two 2
    have h30 := two 3
    have h41 := two 4
    change x 4 ≠ x 0 at h40
    change x 3 ≠ x 0 at h30
    change x 4 ≠ x 1 at h41
    constructor
    · change [x 1,x 2,x 3,x 4,x 0].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil]
      grind
    · exact (by decide : 3 ≤ 5)
  let c : Cycle G := ⟨_,p,hc⟩
  let start := fun k => o (Function.invFun d k)
  apply develop sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = stepEdge (start k) k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨d i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by
        simpa only [start, Function.leftInverse_invFun di i] using hi.trans (step i)⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i,by simpa only [start,Function.leftInverse_invFun di i, step] using he⟩
  rw [← src]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

theorem signed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply closed_quintuple d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]

end TwoHams
end

/- PentagonPlans -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure PentagonRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace PentagonRow

def labels (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def balanced (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.balanced := inferInstanceAs (Decidable (_ = _))

theorem realizes {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.balanced)
    (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.labels := by fin_cases i <;> simp [d,labels]
  have distinct : Function.Injective d := by
    simp [labels] at nd
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let positive : Fin 5 → Bool := ![true,true,true,false,false]
  let v (i : Fin 5) : Fin n := if positive i then ↑(d i) else -↑(d i)
  have bal := congrArg (fun t : ℕ => (t : Fin n)) ok
  change ((P.a+P.b+P.c : ℕ) : Fin n) = ((P.d+P.e : ℕ) : Fin n) at bal
  push_cast at bal
  have sum : v 0+v 1+v 2+v 3+v 4 = 0 := by
    change (P.a : Fin n)+P.b+P.c+-P.d+-P.e = 0
    rw [bal]; abel
  have S : Finset.univ.image d = P.labels.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ signed_quintuple d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem pentagon_rows {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.balanced) (nd : (L.flatMap PentagonRow.labels).Nodup)
    (sh : Short n (L.flatMap PentagonRow.labels).toFinset) :
    Realizes (Circulant n (L.flatMap PentagonRow.labels).toFinset) (rep (L.length*n) 5) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.realizes (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.labels.toFinset (L.flatMap PentagonRow.labels).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,rep,Multiset.replicate_add]
    exact join_jumps sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ jumps w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

theorem PentagonPlan.realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (P : PentagonPlan) (w r h : ℕ) (ok : P.Valid w r) (hw : 4 ≤ w) (hh : 2 ≤ h)
    (total : w+5*r+h = n/2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h) := by
  obtain ⟨k,hk⟩ := odd
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  let H := Finset.Icc (B+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have frontUnion : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have bounded (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ B := by
    unfold jumps at hd
    dsimp [B]
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := fun {d} hd => by
    have := bounded d hd
    dsimp [B] at this
    apply Finset.mem_Icc.mpr; omega
  have union : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have b := bounded d hd
      simp [hd]; omega
    · dsimp [B]
      simp [hd]; omega
  have short : Short n (U \ jumps w) := by
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  have shA : Short n A := fun d hd => short d (union ▸ Finset.mem_union_left H hd)
  have shQD : Short n (Q ∪ D) := frontUnion.symm ▸ shA
  have dq : Disjoint Q D := by
    rw [Finset.disjoint_left]
    intro d hd dd
    have h := (List.nodup_append.mp nd).2.2
    apply h _ (List.mem_toFinset.mp hd) d _ rfl
    simpa [D] using dd
  have front := pentagon_rows P.rows balanced (List.nodup_append.mp nd).1
    (fun d hd => shQD d (Finset.mem_union_left D hd))
  have su := shQD P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := shQD P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have pair : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa only [D,eq] using pairs P.u su.1 (by omega : 2*(P.u+1)<n)
    · simpa only [D,eq] using distance_two_pair ⟨k,hk⟩ pairs P.u su.1 (by omega : 2*(P.u+2)<n)
  have packed := join_jumps shQD dq front pair
  rw [frontUnion,len] at packed
  have tail := hamTail_of_pairs ⟨k,hk⟩ pairs (w:=B) (h:=h-2) (by dsimp [B]; omega)
  rw [← complement_interval _ (by dsimp [B]; omega)] at tail
  have disj : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro d da dh
    have a := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp da).1).2
    have b := (Finset.mem_Icc.mp dh).1
    omega
  have full := join_jumps (union.symm ▸ short) disj packed tail
  rw [union,available_graph ⟨k,hk⟩ _ sub] at full
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_assoc,
    ← Multiset.replicate_add,show 2+(h-2)=h by omega] using full

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

end TwoHams
end

/- LangfordTriangles -/
section
namespace TwoHams

def TriangleBlock (d m : ℕ) : Prop := ∃ L : List TriangleRow,
  L.length = m ∧ (∀ P ∈ L, P.a+P.b=P.c) ∧ (L.flatMap TriangleRow.labels).Nodup ∧
    (L.flatMap TriangleRow.labels).toFinset = Finset.Icc (d+1) (d+3*m)

theorem LangfordBands.triangleBlock {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands (d+1) m b) :
    TriangleBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : TriangleRow :=
    let z := (b i.1).diff i.2
    ⟨z,d+m+(b i.1).lo i.2,d+m+(b i.1).hi i.2⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.a+P.b=P.c := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [row,PairBand.diff] at *
    omega
  have nd : (L.flatMap TriangleRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp [TriangleRow.labels,row]; omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [TriangleRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List TriangleRow) : (A.flatMap TriangleRow.labels).length = 3*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [TriangleRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

theorem odd_langford_triangles {d m : ℕ} (hd : 4 ≤ d+1) (room : 2*(d+1)-1 ≤ m)
    (cong : m%4 = (2*(d+1)-1)%4) : TriangleBlock d m := by
  obtain ⟨b,cert⟩ := odd_langford_bands hd room cong
  exact cert.triangleBlock

end TwoHams
end

/- MixedPlans -/
section
open SimpleGraph

namespace TwoHams

private theorem assemble_rows {n : ℕ} [NeZero n] {α : Type} (lab : α → List ℕ)
    (weight : α → ℕ) (k : ℕ) (L : List α)
    (one : ∀ a ∈ L, (lab a).Nodup → Short n (lab a).toFinset →
      Realizes (Circulant n (lab a).toFinset) (rep (weight a) k))
    (nd : (L.flatMap lab).Nodup) (sh : Short n (L.flatMap lab).toFinset) :
    Realizes (Circulant n (L.flatMap lab).toFinset) (rep (L.map weight).sum k) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons a L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append'] at nd
    have front := one a List.mem_cons_self nd.1 (fun x hx => sh _ (Finset.mem_union_left _ hx))
    have rest := ih (fun b h => one b (List.mem_cons_of_mem _ h)) nd.2.1
      (fun x hx => sh _ (Finset.mem_union_right _ hx))
    have disjoint : Disjoint (lab a).toFinset (L.flatMap lab).toFinset :=
      Finset.disjoint_left.mpr fun _ h h' => nd.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
    simpa only [List.map_cons,List.sum_cons,rep,Multiset.replicate_add] using join_jumps sh disjoint front rest

structure MixedPlan where
  triangles : List TriangleRow
  squares : List SquareRow
  hams : List HamiltonRow

def MixedPlan.labels (P : MixedPlan) :=
  P.triangles.flatMap TriangleRow.labels ++
    (P.squares.flatMap SquareRow.labels ++ P.hams.flatMap HamiltonRow.labels)

def MixedPlan.Valid (P : MixedPlan) (N w t q h : ℕ) :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum = h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    P.labels.Nodup ∧ P.labels.toFinset = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w

instance MixedPlan.decidableValid (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.Valid N w t q h) := by
  unfold MixedPlan.Valid
  infer_instance

private theorem sum_const {α : Type} (L : List α) (n : ℕ) :
    (L.map fun _ => n).sum = L.length*n := by induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem MixedPlan.prefix_graph {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    {N w t q h : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q h)
    (room : 2*(w+3*t+4*q+h)<n) :
    Realizes (Circulant n (Finset.Icc 1 (w+3*t+4*q+h) \ jumps w)) (bulk n t q 0 h) := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := ok
  let A := (P.triangles.flatMap TriangleRow.labels).toFinset
  let B := (P.squares.flatMap SquareRow.labels).toFinset
  let C := (P.hams.flatMap HamiltonRow.labels).toFinset
  have un : A ∪ (B ∪ C) = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w := by
    simpa [labels,A,B,C] using cov
  have sh : Short n (A ∪ (B ∪ C)) := by
    rw [un]
    intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    omega
  simp only [labels,List.nodup_append'] at nd
  have sa : Short n A := fun d hd => sh _ (Finset.mem_union_left _ hd)
  have sbc : Short n (B ∪ C) := fun d hd => sh _ (Finset.mem_union_right _ hd)
  have da : Disjoint A (B ∪ C) := by
    apply Finset.disjoint_left.mpr
    intro d hd h
    apply nd.2.2 (List.mem_toFinset.mp hd)
    simpa only [List.mem_append,Finset.mem_union,B,C,List.mem_toFinset] using h
  have db : Disjoint B C := Finset.disjoint_left.mpr fun _ h h' =>
    nd.2.1.2.2 (List.mem_toFinset.mp h) (List.mem_toFinset.mp h')
  have tri := assemble_rows TriangleRow.labels (fun _ => n) 3 P.triangles
    (fun a ha => a.realizes order (tv a ha)) nd.1 sa
  have sq := assemble_rows SquareRow.labels (fun _ => n) 4 P.squares
    (fun a ha => a.realizes (qv a ha)) nd.2.1.1 (fun d hd => sbc _ (Finset.mem_union_left _ hd))
  have ham := assemble_rows HamiltonRow.labels (fun a => a.labels.length) n P.hams
    (fun a ha => a.realizes order odd pairs (hv a ha)) nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := join_jumps sh da tri (join_jumps sbc db sq ham)
  rw [un,nh,sum_const,sum_const,nt,nq] at all
  simpa [bulk,parts,rep,add_assoc] using all

theorem MixedPlan.complete {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    {N w t q h q₀ h₀ : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (dq : q₀ ≤ q) (dh : h₀ ≤ h) (total : w+3*t+4*q+h = n/2) (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  let b := w+3*t+4*q₀+h₀
  obtain ⟨z,hz⟩ := odd
  have base := P.prefix_graph ⟨z,hz⟩ pairs order ok (by omega)
  have rest := squares_then_hams ⟨z,hz⟩ pairs b (q-q₀) (h-h₀) (by dsimp [b]; omega)
  let A := Finset.Icc 1 b \ jumps w
  let H := Finset.Icc (b+1) (n/2)
  let U := Finset.Icc 1 (n/2)
  have bound (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ b := by
    unfold jumps at hd; dsimp [b]; split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have sub : jumps w ⊆ U := by intro d hd; have := bound d hd; apply Finset.mem_Icc.mpr; dsimp [b] at this; omega
  have un : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have := bound d hd
      simp [hd]; omega
    · dsimp [b]; simp [hd]; omega
  have sh : Short n (U \ jumps w) := by intro d hd; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1; omega
  have dis : Disjoint A H := by
    rw [Finset.disjoint_left]; intro j ja jh
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ja).1).2
    have := (Finset.mem_Icc.mp jh).1
    omega
  have full := join_jumps (un.symm ▸ sh) dis base rest
  rw [un,available_graph ⟨z,hz⟩ _ sub] at full
  simp only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,add_zero] at full ⊢
  rw [show q*n=q₀*n+(q-q₀)*n by rw [← Nat.add_mul]; congr 1; omega,
    show h=h₀+(h-h₀) by omega,Multiset.replicate_add,Multiset.replicate_add]
  convert full using 1; ac_rfl

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- MixedExtend -/
section
namespace TwoHams

def MixedPlan.check (P : MixedPlan) (N w t q h : ℕ) : Prop :=
  P.triangles.length=t ∧ P.squares.length=q ∧ (P.hams.map (fun a => a.labels.length)).sum=h ∧
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧ (∀ x ∈ P.hams, x.valid N) ∧
    sameLabels P.labels (availableLabels w (w+3*t+4*q+h))

instance MixedPlan.decidableCheck (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.check N w t q h) := by unfold MixedPlan.check; infer_instance

theorem MixedPlan.valid_of_check {P : MixedPlan} {N w t q h : ℕ} (test : P.check N w t q h) :
    P.Valid N w t q h := by
  obtain ⟨nt,nq,nh,tv,qv,hv,sorted⟩ := test
  obtain ⟨nd,eq⟩ := verified_labels sorted
  exact ⟨nt,nq,nh,tv,qv,hv,nd,eq⟩

theorem MixedPlan.with_triangle_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2)
    (block : TriangleBlock (w+3*s+2) m) : ∃ Q : MixedPlan, Q.Valid 0 w (s+m) 0 2 := by
  obtain ⟨nt,nq,nh,tv,qv,hv,nd,cov⟩ := old
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : MixedPlan := { P with triangles := L ++ P.triangles }
  have labels : Q.labels = L.flatMap TriangleRow.labels ++ P.labels := by
    simp [Q,MixedPlan.labels,List.append_assoc]
  have oldB (x : ℕ) (hx : x ∈ P.labels) : x ≤ w+3*s+2 := by
    have t := List.mem_toFinset.mpr hx
    rw [cov] at t
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp t).1).2
    omega
  have newB (x : ℕ) (hx : x ∈ L.flatMap TriangleRow.labels) : w+3*s+2 < x := by
    have t := List.mem_toFinset.mpr hx
    rw [cover] at t
    exact (Finset.mem_Icc.mp t).1
  refine ⟨Q,?_,nq,nh,?_,qv,hv,?_,?_⟩
  · simp [Q,nt,ll,Nat.add_comm]
  · intro r hr
    rcases List.mem_append.mp hr with rL|rP
    · exact Or.inl (balanced r rL)
    · exact tv r rP
  · rw [labels,List.nodup_append']
    exact ⟨fresh,nd,fun x hx h' => (Nat.not_lt.mpr (oldB x h')) (newB x hx)⟩
  · rw [labels,List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

end TwoHams
end

namespace TwoHams

def Exceptional (n w t h : ℕ) : Prop :=
  w = 7 ∧ h = 2 ∧ ((n = 25 ∧ t = 1) ∨ (n = 31 ∧ t = 2))

end TwoHams

/- MixedSmallCases -/
section
open SimpleGraph
namespace TwoHams.MixedSmall

private theorem from_certificate {n N w t q h a b : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (cert : ∃ P : MixedPlan, P.Valid N w t a b) (order : N=0 ∨ N=n)
    (qa : a ≤ q) (hb : b ≤ h) (total : w+3*t+4*q+h=n/2) (room : w+1 ≤ w+3*t+4*a+b) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  obtain ⟨P,ok⟩ := cert
  exact P.complete odd pairs order ok qa hb total room

private theorem c7_1_2_2_0 : ∃ P : MixedPlan, P.Valid 0 7 1 2 2 := by
  refine ⟨⟨[⟨8,12,20⟩],
      [⟨9,19,10,18⟩, ⟨11,17,13,15⟩],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_8_0 : ∃ P : MixedPlan, P.Valid 0 7 1 0 8 := by
  refine ⟨⟨[⟨8,9,17⟩],
      [],
      [⟨10,11⟩, ⟨12,13⟩, ⟨14,15⟩, ⟨16,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_3_27 : ∃ P : MixedPlan, P.Valid 27 7 1 0 3 := by
  refine ⟨⟨[⟨8,9,10⟩],
      [],
      [⟨11,12⟩, ⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_4_29 : ∃ P : MixedPlan, P.Valid 29 7 1 0 4 := by
  refine ⟨⟨[⟨8,9,12⟩],
      [],
      [⟨10,11⟩, ⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_5_31 : ∃ P : MixedPlan, P.Valid 31 7 1 0 5 := by
  refine ⟨⟨[⟨8,9,14⟩],
      [],
      [⟨10,11⟩, ⟨12,13⟩, ⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_6_33 : ∃ P : MixedPlan, P.Valid 33 7 1 0 6 := by
  refine ⟨⟨[⟨8,9,16⟩],
      [],
      [⟨10,11⟩, ⟨12,13⟩, ⟨14,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_7_35 : ∃ P : MixedPlan, P.Valid 35 7 1 0 7 := by
  refine ⟨⟨[⟨8,9,17⟩],
      [],
      [⟨10,11⟩, ⟨12,13⟩, ⟨14,15⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_4_0 : ∃ P : MixedPlan, P.Valid 0 7 1 1 4 := by
  refine ⟨⟨[⟨8,9,17⟩],
      [⟨10,13,11,12⟩],
      [⟨14,15⟩, ⟨16,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_2_33 : ∃ P : MixedPlan, P.Valid 33 7 1 1 2 := by
  refine ⟨⟨[⟨8,9,16⟩],
      [⟨10,13,11,12⟩],
      [⟨14,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_3_35 : ∃ P : MixedPlan, P.Valid 35 7 1 1 3 := by
  refine ⟨⟨[⟨8,9,17⟩],
      [⟨10,13,11,12⟩],
      [⟨14,15⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_2_2_0 : ∃ P : MixedPlan, P.Valid 0 7 2 2 2 := by
  refine ⟨⟨[⟨8,15,23⟩, ⟨9,13,22⟩],
      [⟨10,21,11,20⟩, ⟨12,19,14,17⟩],
      [⟨16,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_8_0 : ∃ P : MixedPlan, P.Valid 0 7 2 0 8 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩],
      [],
      [⟨12,13⟩, ⟨14,15⟩, ⟨16,18⟩, ⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_3_33 : ∃ P : MixedPlan, P.Valid 33 7 2 0 3 := by
  refine ⟨⟨[⟨8,9,16⟩, ⟨10,11,12⟩],
      [],
      [⟨13,15⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_4_35 : ∃ P : MixedPlan, P.Valid 35 7 2 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,14⟩],
      [],
      [⟨12,13⟩, ⟨15,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_5_37 : ∃ P : MixedPlan, P.Valid 37 7 2 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,16⟩],
      [],
      [⟨12,13⟩, ⟨14,15⟩, ⟨18,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_6_39 : ∃ P : MixedPlan, P.Valid 39 7 2 0 6 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,18⟩],
      [],
      [⟨12,13⟩, ⟨14,15⟩, ⟨16,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_7_41 : ∃ P : MixedPlan, P.Valid 41 7 2 0 7 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,20⟩],
      [],
      [⟨12,13⟩, ⟨14,15⟩, ⟨16,18⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_4_0 : ∃ P : MixedPlan, P.Valid 0 7 2 1 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩],
      [⟨12,15,13,14⟩],
      [⟨16,18⟩, ⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_2_39 : ∃ P : MixedPlan, P.Valid 39 7 2 1 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,18⟩],
      [⟨12,15,13,14⟩],
      [⟨16,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_3_41 : ∃ P : MixedPlan, P.Valid 41 7 2 1 3 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,20⟩],
      [⟨12,15,13,14⟩],
      [⟨16,18⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 3 1 2 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [⟨14,17,15,16⟩],
      [⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 3 0 6 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [],
      [⟨14,16⟩, ⟨15,17⟩, ⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_2_37 : ∃ P : MixedPlan, P.Valid 37 7 3 0 2 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,13,15⟩, ⟨11,12,14⟩],
      [],
      [⟨16,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_3_39 : ∃ P : MixedPlan, P.Valid 39 7 3 0 3 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,18⟩, ⟨12,13,14⟩],
      [],
      [⟨15,16⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_4_41 : ∃ P : MixedPlan, P.Valid 41 7 3 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,20⟩, ⟨12,13,16⟩],
      [],
      [⟨14,15⟩, ⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_5_43 : ∃ P : MixedPlan, P.Valid 43 7 3 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,18⟩],
      [],
      [⟨14,15⟩, ⟨16,19⟩, ⟨20,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 4 1 2 := by
  refine ⟨⟨[⟨8,17,25⟩, ⟨9,13,22⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [⟨15,19,16,18⟩],
      [⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 4 0 6 := by
  refine ⟨⟨[⟨8,17,25⟩, ⟨9,13,22⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [],
      [⟨15,16⟩, ⟨18,19⟩, ⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_2_43 : ∃ P : MixedPlan, P.Valid 43 7 4 0 2 := by
  refine ⟨⟨[⟨8,13,21⟩, ⟨9,11,20⟩, ⟨10,14,19⟩, ⟨12,15,16⟩],
      [],
      [⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_3_45 : ∃ P : MixedPlan, P.Valid 45 7 4 0 3 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,20⟩, ⟨14,15,16⟩],
      [],
      [⟨18,19⟩, ⟨22,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_4_47 : ∃ P : MixedPlan, P.Valid 47 7 4 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,22⟩, ⟨14,15,18⟩],
      [],
      [⟨16,19⟩, ⟨20,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_5_49 : ∃ P : MixedPlan, P.Valid 49 7 4 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,24⟩, ⟨14,15,20⟩],
      [],
      [⟨16,18⟩, ⟨19,22⟩, ⟨23,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 5 1 2 := by
  refine ⟨⟨[⟨8,20,28⟩, ⟨9,18,27⟩, ⟨10,14,24⟩, ⟨11,15,26⟩, ⟨12,13,25⟩],
      [⟨16,23,17,22⟩],
      [⟨19,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 5 0 6 := by
  refine ⟨⟨[⟨8,20,28⟩, ⟨9,18,27⟩, ⟨10,14,24⟩, ⟨11,15,26⟩, ⟨12,13,25⟩],
      [],
      [⟨16,17⟩, ⟨19,21⟩, ⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_2_49 : ∃ P : MixedPlan, P.Valid 49 7 5 0 2 := by
  refine ⟨⟨[⟨8,16,24⟩, ⟨9,14,23⟩, ⟨10,12,22⟩, ⟨11,18,20⟩, ⟨13,15,21⟩],
      [],
      [⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_3_51 : ∃ P : MixedPlan, P.Valid 51 7 5 0 3 := by
  refine ⟨⟨[⟨8,17,25⟩, ⟨9,15,24⟩, ⟨10,18,23⟩, ⟨12,19,20⟩, ⟨14,16,21⟩],
      [],
      [⟨11,13⟩, ⟨22,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_4_53 : ∃ P : MixedPlan, P.Valid 53 7 5 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,25⟩, ⟨14,15,24⟩, ⟨16,18,19⟩],
      [],
      [⟨20,22⟩, ⟨23,26⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_5_55 : ∃ P : MixedPlan, P.Valid 55 7 5 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,25⟩, ⟨14,15,26⟩, ⟨16,19,20⟩],
      [],
      [⟨18,23⟩, ⟨22,24⟩, ⟨27,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 6 1 2 := by
  refine ⟨⟨[⟨8,23,31⟩, ⟨9,21,30⟩, ⟨10,19,29⟩, ⟨11,15,26⟩, ⟨12,16,28⟩, ⟨13,14,27⟩],
      [⟨17,25,18,24⟩],
      [⟨20,22⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 6 0 6 := by
  refine ⟨⟨[⟨8,23,31⟩, ⟨9,21,30⟩, ⟨10,19,29⟩, ⟨11,15,26⟩, ⟨12,16,28⟩, ⟨13,14,27⟩],
      [],
      [⟨17,18⟩, ⟨20,22⟩, ⟨24,25⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_2_55 : ∃ P : MixedPlan, P.Valid 55 7 6 0 2 := by
  refine ⟨⟨[⟨8,19,27⟩, ⟨9,17,26⟩, ⟨10,15,25⟩, ⟨11,20,24⟩, ⟨12,21,22⟩, ⟨14,18,23⟩],
      [],
      [⟨13,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_3_57 : ∃ P : MixedPlan, P.Valid 57 7 6 0 3 := by
  refine ⟨⟨[⟨8,20,28⟩, ⟨9,18,27⟩, ⟨10,16,26⟩, ⟨11,14,25⟩, ⟨12,21,24⟩, ⟨15,19,23⟩],
      [],
      [⟨13,22⟩, ⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_4_59 : ∃ P : MixedPlan, P.Valid 59 7 6 0 4 := by
  refine ⟨⟨[⟨8,21,29⟩, ⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,15,26⟩, ⟨12,13,25⟩, ⟨16,20,23⟩],
      [],
      [⟨14,24⟩, ⟨18,22⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_5_61 : ∃ P : MixedPlan, P.Valid 61 7 6 0 5 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,13,25⟩, ⟨14,15,29⟩, ⟨16,18,27⟩, ⟨19,20,22⟩],
      [],
      [⟨23,24⟩, ⟨26,28⟩, ⟨30,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 7 1 2 := by
  refine ⟨⟨[⟨8,26,34⟩, ⟨9,24,33⟩, ⟨10,22,32⟩, ⟨11,20,31⟩, ⟨12,16,28⟩, ⟨13,17,30⟩, ⟨14,15,29⟩],
      [⟨21,27,23,25⟩],
      [⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 7 0 4 := by
  refine ⟨⟨[⟨8,19,27⟩, ⟨9,17,26⟩, ⟨10,21,31⟩, ⟨11,18,29⟩, ⟨12,20,32⟩, ⟨13,15,28⟩, ⟨14,16,30⟩],
      [],
      [⟨22,24⟩, ⟨23,25⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_2_61 : ∃ P : MixedPlan, P.Valid 61 7 7 0 2 := by
  refine ⟨⟨[⟨8,22,30⟩, ⟨9,20,29⟩, ⟨10,18,28⟩, ⟨11,23,27⟩, ⟨12,14,26⟩, ⟨16,21,24⟩, ⟨17,19,25⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_3_63 : ∃ P : MixedPlan, P.Valid 63 7 7 0 3 := by
  refine ⟨⟨[⟨8,23,31⟩, ⟨9,21,30⟩, ⟨10,19,29⟩, ⟨11,17,28⟩, ⟨12,15,27⟩, ⟨13,24,26⟩, ⟨18,20,25⟩],
      [],
      [⟨14,16⟩, ⟨22,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 8 1 2 := by
  refine ⟨⟨[⟨8,29,37⟩, ⟨9,27,36⟩, ⟨10,25,35⟩, ⟨11,23,34⟩, ⟨12,21,33⟩, ⟨13,17,30⟩, ⟨14,18,32⟩, ⟨15,16,31⟩],
      [⟨22,28,24,26⟩],
      [⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 8 0 4 := by
  refine ⟨⟨[⟨8,24,32⟩, ⟨9,25,34⟩, ⟨10,21,31⟩, ⟨11,19,30⟩, ⟨12,16,28⟩, ⟨13,20,33⟩, ⟨14,15,29⟩, ⟨17,18,35⟩],
      [],
      [⟨22,23⟩, ⟨26,27⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_2_67 : ∃ P : MixedPlan, P.Valid 67 7 8 0 2 := by
  refine ⟨⟨[⟨8,25,33⟩, ⟨9,23,32⟩, ⟨10,21,31⟩, ⟨11,19,30⟩, ⟨12,14,26⟩, ⟨13,16,29⟩, ⟨15,24,28⟩, ⟨18,22,27⟩],
      [],
      [⟨17,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_3_69 : ∃ P : MixedPlan, P.Valid 69 7 8 0 3 := by
  refine ⟨⟨[⟨8,26,34⟩, ⟨9,24,33⟩, ⟨10,22,32⟩, ⟨11,20,31⟩, ⟨12,18,30⟩, ⟨13,16,29⟩, ⟨14,27,28⟩, ⟨21,23,25⟩],
      [],
      [⟨15,17⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 9 1 2 := by
  refine ⟨⟨[⟨8,32,40⟩, ⟨9,30,39⟩, ⟨10,28,38⟩, ⟨11,26,37⟩, ⟨12,24,36⟩, ⟨13,18,31⟩, ⟨14,21,35⟩, ⟨15,19,34⟩, ⟨16,17,33⟩],
      [⟨20,25,22,23⟩],
      [⟨27,29⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 9 0 4 := by
  refine ⟨⟨[⟨8,30,38⟩, ⟨9,27,36⟩, ⟨10,21,31⟩, ⟨11,18,29⟩, ⟨12,20,32⟩, ⟨13,22,35⟩, ⟨14,23,37⟩, ⟨15,19,34⟩, ⟨16,17,33⟩],
      [],
      [⟨24,25⟩, ⟨26,28⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_2_73 : ∃ P : MixedPlan, P.Valid 73 7 9 0 2 := by
  refine ⟨⟨[⟨8,28,36⟩, ⟨9,26,35⟩, ⟨10,24,34⟩, ⟨11,22,33⟩, ⟨12,20,32⟩, ⟨13,14,27⟩, ⟨15,16,31⟩, ⟨18,25,30⟩, ⟨21,23,29⟩],
      [],
      [⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_3_75 : ∃ P : MixedPlan, P.Valid 75 7 9 0 3 := by
  refine ⟨⟨[⟨8,29,37⟩, ⟨9,27,36⟩, ⟨10,25,35⟩, ⟨11,23,34⟩, ⟨12,21,33⟩, ⟨13,15,28⟩, ⟨14,18,32⟩, ⟨19,26,30⟩, ⟨20,24,31⟩],
      [],
      [⟨17,22⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 10 1 2 := by
  refine ⟨⟨[⟨8,35,43⟩, ⟨9,33,42⟩, ⟨10,31,41⟩, ⟨11,29,40⟩, ⟨12,27,39⟩, ⟨13,21,34⟩, ⟨14,24,38⟩, ⟨15,17,32⟩, ⟨16,20,36⟩, ⟨18,19,37⟩],
      [⟨22,26,23,25⟩],
      [⟨28,30⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 10 0 4 := by
  refine ⟨⟨[⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,26,36⟩, ⟨11,21,32⟩, ⟨12,23,35⟩, ⟨13,24,37⟩, ⟨14,16,30⟩, ⟨15,19,34⟩, ⟨17,22,39⟩, ⟨18,20,38⟩],
      [],
      [⟨25,27⟩, ⟨28,29⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_2_79 : ∃ P : MixedPlan, P.Valid 79 7 10 0 2 := by
  refine ⟨⟨[⟨8,19,27⟩, ⟨9,26,35⟩, ⟨10,21,31⟩, ⟨11,18,29⟩, ⟨12,24,36⟩, ⟨13,25,38⟩, ⟨14,28,37⟩, ⟨15,17,32⟩, ⟨16,30,33⟩, ⟨22,23,34⟩],
      [],
      [⟨20,39⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_3_81 : ∃ P : MixedPlan, P.Valid 81 7 10 0 3 := by
  refine ⟨⟨[⟨8,17,25⟩, ⟨9,15,24⟩, ⟨10,28,38⟩, ⟨11,26,37⟩, ⟨12,27,39⟩, ⟨13,33,35⟩, ⟨14,22,36⟩, ⟨16,18,34⟩, ⟨19,30,32⟩, ⟨21,29,31⟩],
      [],
      [⟨20,40⟩, ⟨23,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short7_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 1 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 2 ≤ q
  · exact from_certificate odd pairs c7_1_2_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
  · by_cases tails : 8 ≤ h
    · exact from_certificate odd pairs c7_1_0_8_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
    rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (exc ⟨rfl,by omega,by obtain ⟨z,hz⟩ := odd; omega⟩).elim
    · exact from_certificate odd pairs c7_1_0_3_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_0_4_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_0_5_31 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_0_6_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_0_7_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · by_cases tails : 4 ≤ h
    · exact from_certificate odd pairs c7_1_1_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
    rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
    · exact from_certificate odd pairs c7_1_1_2_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_1_1_3_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 2 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 2 ≤ q
  · exact from_certificate odd pairs c7_2_2_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
  · by_cases tails : 8 ≤ h
    · exact from_certificate odd pairs c7_2_0_8_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
    rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 ∨ h=6 ∨ h=7 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (exc ⟨rfl,by omega,by obtain ⟨z,hz⟩ := odd; omega⟩).elim
    · exact from_certificate odd pairs c7_2_0_3_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_0_4_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_0_5_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_0_6_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_0_7_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · by_cases tails : 4 ≤ h
    · exact from_certificate odd pairs c7_2_1_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
    rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
    · exact from_certificate odd pairs c7_2_1_2_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
    · exact from_certificate odd pairs c7_2_1_3_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 3 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c7_3_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c7_3_0_2_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_3_0_3_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_3_0_4_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_3_0_5_43 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 4 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c7_4_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c7_4_0_2_43 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_4_0_3_45 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_4_0_4_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_4_0_5_49 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_5 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*5+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 5 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 5 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_5_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c7_5_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c7_5_0_2_49 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_5_0_3_51 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_5_0_4_53 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_5_0_5_55 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_6 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*6+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 6 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 6 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_6_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c7_6_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c7_6_0_2_55 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_6_0_3_57 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_6_0_4_59 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_6_0_5_61 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_7 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*7+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 7 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 7≠1 ∧ 7≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 7 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_7_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c7_7_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c7_7_0_2_61 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_7_0_3_63 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_8 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*8+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 8 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 8≠1 ∧ 8≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 8 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_8_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c7_8_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c7_8_0_2_67 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_8_0_3_69 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_9 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*9+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 9 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 9≠1 ∧ 9≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 9 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_9_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c7_9_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c7_9_0_2_73 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_9_0_3_75 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short7_10 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 7+3*10+4*q+h=n/2)
    (exc : ¬ Exceptional n 7 10 h) (extra : 7=8 → q=0 ∧ h=2 ∧ 10≠1 ∧ 10≠2) :
    Realizes (Circulant n (jumps 7))ᶜ (bulk n 10 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c7_10_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c7_10_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c7_10_0_2_79 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c7_10_0_3_81 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

theorem realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w t q h : ℕ) (hw : 7 ≤ w) (up : w ≤ 7) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ Exceptional n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact short7_1 odd pairs q h hh total exc extra
    · exact short7_2 odd pairs q h hh total exc extra
    · exact short7_3 odd pairs q h hh total exc extra
    · exact short7_4 odd pairs q h hh total exc extra
    · exact short7_5 odd pairs q h hh total exc extra
    · exact short7_6 odd pairs q h hh total exc extra
    · exact short7_7 odd pairs q h hh total exc extra
    · exact short7_8 odd pairs q h hh total exc extra
    · exact short7_9 odd pairs q h hh total exc extra
    · exact short7_10 odd pairs q h hh total exc extra

end TwoHams.MixedSmall
end

/- MixedSchedule -/
section
namespace TwoHams.MixedTable

def seed (w t : ℕ) :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then 0 else a+1+(v+3-a%4)%4

def grows (w t : ℕ) :=
  let s := seed w t
  s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s

def Base (w t : ℕ) := ∃ P : MixedPlan, P.Valid 0 w t 0 2

theorem extend_to_all {w : ℕ} (lookup : ∀ t, 4 ≤ w → w ≤ 8 → (t=0 ∨ 2*w-4<t) → ¬ grows w t → Base w t)
    {t : ℕ} (hw : 4 ≤ w) (up : w ≤ 8) (ht : t=0 ∨ 2*w-4<t) : Base w t := by
  by_cases large : grows w t
  · let s := seed w t
    have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := large
    have span : s=0 ∨ 2*w-4<s := by dsimp [s,seed]; split_ifs <;> omega
    have le : s ≤ 2*w := by dsimp [s,seed]; split_ifs <;> omega
    have early : ¬ grows w s := by unfold grows; omega
    obtain ⟨P,ok⟩ := lookup _ hw up span early
    have cong : (t-s)%4 = (2*((w+3*s+2)+1)-1)%4 := by
      dsimp [s,seed] at room ⊢
      split_ifs at room ⊢ <;> omega
    have block := odd_langford_triangles (by omega : 4 ≤ w+3*s+2+1) room.2 cong
    obtain ⟨Q,hQ⟩ := MixedPlan.with_triangle_block ok block
    exact ⟨Q,by simpa only [Nat.add_sub_of_le room.1] using hQ⟩
  · exact lookup t hw up ht large

end TwoHams.MixedTable
end

/- MixedPrefix7 -/
section
namespace TwoHams.MixedTable

private def unpackPrefixTriangle (code : ℕ) : TriangleRow :=
  ⟨code/512,code%512,code/512+code%512⟩

private def plan7_0 : MixedPlan := ⟨([] : List ℕ).map unpackPrefixTriangle,[],[⟨8,9⟩]⟩

private theorem prefixBase7_0 : Base 7 0 :=
  ⟨plan7_0,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_11 : MixedPlan := ⟨([4120, 4634, 5148, 5661, 6171, 6676, 7190, 7699, 8213, 8729, 9239] : List ℕ).map unpackPrefixTriangle,[],[⟨30,31⟩]⟩

private theorem prefixBase7_11 : Base 7 11 :=
  ⟨plan7_11,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_12 : MixedPlan := ⟨([4123, 4630, 5146, 5666, 6169, 6686, 7196, 7709, 8215, 8728, 9236, 9749] : List ℕ).map unpackPrefixTriangle,[],[⟨32,33⟩]⟩

private theorem prefixBase7_12 : Base 7 12 :=
  ⟨plan7_12,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_13 : MixedPlan := ⟨([4129, 4634, 5148, 5652, 6178, 6688, 7197, 7707, 8216, 8723, 9246, 10775, 11289] : List ℕ).map unpackPrefixTriangle,[],[⟨37,39⟩]⟩

private theorem prefixBase7_13 : Base 7 13 :=
  ⟨plan7_13,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_14 : MixedPlan := ⟨([4138, 4646, 5147, 5660, 6175, 6689, 7203, 7710, 8212, 8728, 9242, 9749, 11293, 11801] : List ℕ).map unpackPrefixTriangle,[],[⟨32,34⟩]⟩

private theorem prefixBase7_14 : Base 7 14 :=
  ⟨plan7_14,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_15 : MixedPlan := ⟨([4136, 4624, 5156, 5665, 6179, 6693, 7197, 7707, 8738, 9247, 9754, 10261, 11296, 11806, 12316] : List ℕ).map unpackPrefixTriangle,[],[⟨38,39⟩]⟩

private theorem prefixBase7_15 : Base 7 15 :=
  ⟨plan7_15,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_16 : MixedPlan := ⟨([4120, 4638, 5162, 5675, 6188, 6681, 7199, 7715, 8229, 8738, 9245, 9755, 10268, 10788, 11297, 11802] : List ℕ).map unpackPrefixTriangle,[],[⟨40,41⟩]⟩

private theorem prefixBase7_16 : Base 7 16 :=
  ⟨plan7_16,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_17 : MixedPlan := ⟨([4124, 4656, 5155, 5658, 6190, 6698, 7197, 7724, 8226, 8743, 9247, 9769, 10273, 10782, 11296, 11800,
    12827] : List ℕ).map unpackPrefixTriangle,[],[⟨38,40⟩]⟩

private theorem prefixBase7_17 : Base 7 17 :=
  ⟨plan7_17,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_18 : MixedPlan := ⟨([4138, 4648, 5153, 5669, 6188, 6701, 7192, 7727, 8217, 8739, 9244, 9764, 10279, 10784, 11293, 11807,
    13346, 13854] : List ℕ).map unpackPrefixTriangle,[],[⟨61,63⟩]⟩

private theorem prefixBase7_18 : Base 7 18 :=
  ⟨plan7_18,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_20 : MixedPlan := ⟨([4156, 4648, 5179, 5667, 6197, 6698, 7204, 7732, 8223, 8738, 9261, 9757, 10281, 10795, 11308, 11815,
    12320, 12833, 13340, 13854] : List ℕ).map unpackPrefixTriangle,[],[⟨37,38⟩]⟩

private theorem prefixBase7_20 : Base 7 20 :=
  ⟨plan7_20,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_21 : MixedPlan := ⟨([4137, 4644, 5158, 5690, 6200, 6710, 7220, 7712, 8222, 8759, 9269, 9779, 10284, 10781, 11307, 11813,
    12327, 12834, 13343, 13859, 14369] : List ℕ).map unpackPrefixTriangle,[],[⟨40,42⟩]⟩

private theorem prefixBase7_21 : Base 7 21 :=
  ⟨plan7_21,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_22 : MixedPlan := ⟨([4140, 4646, 5183, 5686, 6203, 6713, 7223, 7716, 8224, 8762, 9247, 9781, 10270, 10795, 11310, 11809,
    12325, 12841, 13346, 13859, 14375, 14893] : List ℕ).map unpackPrefixTriangle,[],[⟨40,42⟩]⟩

private theorem prefixBase7_22 : Base 7 22 :=
  ⟨plan7_22,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_24 : MixedPlan := ⟨([4128, 4646, 5164, 5696, 6199, 6722, 7227, 7726, 8257, 8767, 9269, 9767, 10292, 10788, 11298, 11827,
    12333, 12835, 13362, 13867, 14385, 14881, 15408, 15909] : List ℕ).map unpackPrefixTriangle,[],[⟨41,42⟩]⟩

private theorem prefixBase7_24 : Base 7 24 :=
  ⟨plan7_24,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_25 : MixedPlan := ⟨([4172, 4682, 5192, 5682, 6188, 6698, 7216, 7717, 8251, 8757, 9249, 9786, 10300, 10797, 11310, 11817,
    12345, 12854, 13359, 13860, 14379, 14897, 15399, 15906, 16419] : List ℕ).map unpackPrefixTriangle,[],[⟨38,40⟩]⟩

private theorem prefixBase7_25 : Base 7 25 :=
  ⟨plan7_25,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_26 : MixedPlan := ⟨([4175, 4658, 5191, 5707, 6188, 6692, 7230, 7734, 8249, 8771, 9251, 9789, 10286, 10799, 11302, 11816,
    12346, 12845, 13363, 13861, 14391, 14891, 15408, 15906, 16426, 16948] : List ℕ).map unpackPrefixTriangle,[],[⟨39,41⟩]⟩

private theorem prefixBase7_26 : Base 7 26 :=
  ⟨plan7_26,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_28 : MixedPlan := ⟨([4133, 4684, 5174, 5711, 6185, 6699, 7241, 7735, 8251, 8769, 9255, 9795, 10298, 10800, 11313, 11814,
    12332, 12866, 13374, 13860, 14382, 14908, 15410, 15924, 16424, 16947, 17455, 17962] : List ℕ).map unpackPrefixTriangle,[],[⟨92,93⟩]⟩

private theorem prefixBase7_28 : Base 7 28 :=
  ⟨plan7_28,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_29 : MixedPlan := ⟨([4183, 4661, 5204, 5714, 6224, 6708, 7218, 7731, 8246, 8772, 9255, 9776, 10311, 10807, 11320, 11813,
    12360, 12861, 13355, 13887, 14382, 14907, 15407, 15930, 16425, 16938, 17457, 17964, 18477] : List ℕ).map unpackPrefixTriangle,[],[⟨38,40⟩]⟩

private theorem prefixBase7_29 : Base 7 29 :=
  ⟨plan7_29,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_30 : MixedPlan := ⟨([4149, 4697, 5207, 5717, 6227, 6737, 7247, 7732, 8266, 8775, 9262, 9772, 10289, 10807, 11302, 11818,
    12342, 12848, 13363, 13867, 14376, 14910, 15416, 15913, 16434, 16962, 17466, 17965, 18471, 18991] : List ℕ).map unpackPrefixTriangle,[],[⟨57,59⟩]⟩

private theorem prefixBase7_30 : Base 7 30 :=
  ⟨plan7_30,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_32 : MixedPlan := ⟨([4137, 4695, 5167, 5720, 6211, 6746, 7208, 7769, 8254, 8750, 9299, 9794, 10315, 10808, 11315, 11818,
    12369, 12845, 13386, 13888, 14380, 14901, 15410, 15943, 16445, 16939, 17460, 17979, 18480, 18999, 19516, 20026] : List ℕ).map unpackPrefixTriangle,[],[⟨68,69⟩]⟩

private theorem prefixBase7_32 : Base 7 32 :=
  ⟨plan7_32,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_33 : MixedPlan := ⟨([4155, 4663, 5163, 5726, 6236, 6746, 7256, 7766, 8253, 8755, 9298, 9778, 10298, 10818, 11305, 11849,
    12353, 12849, 13356, 13878, 14416, 14890, 15406, 15920, 16459, 16948, 17480, 17976, 18479, 19006, 19516, 20013,
    20537] : List ℕ).map unpackPrefixTriangle,[],[⟨93,95⟩]⟩

private theorem prefixBase7_33 : Base 7 33 :=
  ⟨plan7_33,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_34 : MixedPlan := ⟨([4197, 4707, 5181, 5689, 6239, 6749, 7259, 7769, 8250, 8770, 9271, 9778, 10330, 10808, 11317, 11864,
    12334, 12872, 13372, 13900, 14388, 14913, 15422, 15939, 16448, 16950, 17452, 17967, 18480, 18986, 19499, 20031,
    20525, 21051] : List ℕ).map unpackPrefixTriangle,[],[⟨49,51⟩]⟩

private theorem prefixBase7_34 : Base 7 34 :=
  ⟨plan7_34,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_36 : MixedPlan := ⟨([4162, 4664, 5193, 5737, 6195, 6705, 7265, 7775, 8284, 8800, 9307, 9788, 10334, 10837, 11319, 11820,
    12342, 12857, 13362, 13869, 14395, 14909, 15429, 15953, 16452, 16967, 17472, 18000, 18485, 19014, 19502, 20015,
    20528, 21044, 21579, 22074] : List ℕ).map unpackPrefixTriangle,[],[⟨102,103⟩]⟩

private theorem prefixBase7_36 : Base 7 36 :=
  ⟨plan7_36,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_37 : MixedPlan := ⟨([4192, 4709, 5172, 5734, 6230, 6704, 7260, 7737, 8287, 8804, 9305, 9792, 10287, 10843, 11327, 11834,
    12372, 12855, 13405, 13875, 14381, 14918, 15420, 15918, 16449, 16945, 17461, 17979, 18501, 19010, 19506, 20047,
    20555, 21060, 21578, 22087, 22604] : List ℕ).map unpackPrefixTriangle,[],[⟨54,56⟩]⟩

private theorem prefixBase7_37 : Base 7 37 :=
  ⟨plan7_37,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_38 : MixedPlan := ⟨([4153, 4704, 5170, 5735, 6254, 6735, 7216, 7788, 8280, 8758, 9280, 9829, 10320, 10804, 11358, 11865,
    12355, 12868, 13370, 13875, 14421, 14909, 15416, 15947, 16461, 16962, 17495, 17966, 18515, 19014, 19515, 20031,
    20535, 21068, 21573, 22088, 22602, 23093] : List ℕ).map unpackPrefixTriangle,[],[⟨47,49⟩]⟩

private theorem prefixBase7_38 : Base 7 38 :=
  ⟨plan7_38,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_40 : MixedPlan := ⟨([4217, 4684, 5184, 5747, 6216, 6767, 7277, 7793, 8296, 8767, 9314, 9823, 10302, 10825, 11364, 11846,
    12342, 12850, 13363, 13915, 14415, 14907, 15427, 15928, 16441, 16988, 17491, 17975, 18497, 19012, 19537, 20039,
    20546, 21078, 21564, 22085, 22580, 23098, 23605, 24125] : List ℕ).map unpackPrefixTriangle,[],[⟨48,49⟩]⟩

private theorem prefixBase7_40 : Base 7 40 :=
  ⟨plan7_40,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_41 : MixedPlan := ⟨([4220, 4730, 5230, 5706, 6209, 6729, 7225, 7743, 8299, 8768, 9288, 9826, 10345, 10861, 11360, 11832,
    12348, 12858, 13362, 13891, 14429, 14945, 15459, 15923, 16471, 16991, 17474, 18000, 18502, 18998, 19545, 20017,
    20532, 21067, 21565, 22084, 22597, 23099, 23614, 24119, 24629] : List ℕ).map unpackPrefixTriangle,[],[⟨112,114⟩]⟩

private theorem prefixBase7_41 : Base 7 41 :=
  ⟨plan7_41,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_42 : MixedPlan := ⟨([4164, 4733, 5228, 5703, 6196, 6773, 7240, 7793, 8302, 8811, 9320, 9794, 10329, 10864, 11356, 11833,
    12348, 12863, 13379, 13918, 14414, 14909, 15429, 15922, 16435, 16958, 17506, 18020, 18487, 19023, 19529, 20026,
    20545, 21066, 21563, 22069, 22615, 23115, 23629, 24120, 24630, 25158] : List ℕ).map unpackPrefixTriangle,[],[⟨127,129⟩]⟩

private theorem prefixBase7_42 : Base 7 42 :=
  ⟨plan7_42,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_44 : MixedPlan := ⟨([4170, 4666, 5191, 5691, 6262, 6776, 7285, 7744, 8245, 8759, 9320, 9804, 10306, 10806, 11370, 11869,
    12401, 12914, 13413, 13886, 14443, 14960, 15451, 15977, 16476, 16959, 17468, 18010, 18515, 19017, 19533, 20052,
    20537, 21091, 21560, 22084, 22593, 23127, 23632, 24125, 24628, 25173, 25688, 26190] : List ℕ).map unpackPrefixTriangle,[],[⟨102,103⟩]⟩

private theorem prefixBase7_44 : Base 7 44 :=
  ⟨plan7_44,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_45 : MixedPlan := ⟨([4225, 4735, 5251, 5760, 6202, 6767, 7264, 7742, 8309, 8802, 9301, 9792, 10312, 10809, 11329, 11832,
    12348, 12881, 13383, 13877, 14424, 14957, 15451, 15940, 16466, 17003, 17469, 18020, 18518, 19033, 19560, 20022,
    20570, 21094, 21567, 22085, 22604, 23113, 23607, 24130, 24651, 25147, 25694, 26186, 26691] : List ℕ).map unpackPrefixTriangle,[],[⟨132,134⟩]⟩

private theorem prefixBase7_45 : Base 7 45 :=
  ⟨plan7_45,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_46 : MixedPlan := ⟨([4211, 4676, 5255, 5704, 6201, 6764, 7229, 7805, 8314, 8823, 9283, 9841, 10304, 10859, 11338, 11877,
    12343, 12893, 13378, 13940, 14434, 14918, 15442, 15932, 16438, 17010, 17505, 18026, 18542, 19044, 19551, 20046,
    20545, 21054, 21591, 22075, 22604, 23129, 23615, 24144, 24632, 25169, 25694, 26200, 26714, 27194] : List ℕ).map unpackPrefixTriangle,[],[⟨71,73⟩]⟩

private theorem prefixBase7_46 : Base 7 46 :=
  ⟨plan7_46,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_48 : MixedPlan := ⟨([4160, 4722, 5260, 5760, 6279, 6733, 7241, 7813, 8251, 8829, 9278, 9847, 10338, 10830, 11374, 11839,
    12345, 12866, 13416, 13926, 14401, 14960, 15452, 15948, 16473, 16997, 17469, 17994, 18545, 19044, 19514, 20074,
    20564, 21097, 21573, 22076, 22599, 23122, 23622, 24143, 24659, 25156, 25694, 26197, 26680, 27203, 27745, 28248] : List ℕ).map unpackPrefixTriangle,[],[⟨152,153⟩]⟩

private theorem prefixBase7_48 : Base 7 48 :=
  ⟨plan7_48,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_49 : MixedPlan := ⟨([4244, 4667, 5254, 5694, 6204, 6783, 7262, 7757, 8259, 8836, 9277, 9842, 10365, 10862, 11330, 11851,
    12400, 12930, 13375, 13917, 14458, 14932, 15456, 15936, 16499, 16966, 17465, 17996, 18519, 19061, 19560, 20068,
    20549, 21057, 21603, 22094, 22608, 23141, 23634, 24169, 24647, 25146, 25685, 26214, 26710, 27226, 27745, 28234,
    28753] : List ℕ).map unpackPrefixTriangle,[],[⟨116,118⟩]⟩

private theorem prefixBase7_49 : Base 7 49 :=
  ⟨plan7_49,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_50 : MixedPlan := ⟨([4156, 4678, 5228, 5769, 6208, 6715, 7261, 7764, 8270, 8779, 9283, 9814, 10362, 10813, 11380, 11889,
    12399, 12865, 13440, 13955, 14417, 14974, 15426, 15987, 16508, 16954, 17533, 18024, 18546, 19047, 19551, 20039,
    20592, 21081, 21591, 22118, 22625, 23138, 23629, 24164, 24649, 25171, 25669, 26218, 26725, 27210, 27728, 28222,
    28760, 29247] : List ℕ).map unpackPrefixTriangle,[],[⟨149,151⟩]⟩

private theorem prefixBase7_50 : Base 7 50 :=
  ⟨plan7_50,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_52 : MixedPlan := ⟨([4176, 4702, 5271, 5729, 6216, 6803, 7313, 7823, 8332, 8841, 9350, 9859, 10368, 10877, 11386, 11895,
    12405, 12861, 13381, 13898, 14423, 14923, 15437, 15990, 16514, 16989, 17472, 17990, 18492, 19036, 19583, 20031,
    20546, 21104, 21582, 22089, 22595, 23116, 23641, 24126, 24661, 25153, 25713, 26193, 26695, 27219, 27758, 28260,
    28740, 29266, 29795, 30287] : List ℕ).map unpackPrefixTriangle,[],[⟨90,91⟩]⟩

private theorem prefixBase7_52 : Base 7 52 :=
  ⟨plan7_52,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_53 : MixedPlan := ⟨([4160, 4741, 5270, 5698, 6213, 6743, 7317, 7764, 8322, 8842, 9350, 9860, 10322, 10823, 11395, 11838,
    12368, 12886, 13401, 13885, 14404, 14967, 15470, 16008, 16447, 17010, 17530, 18011, 18535, 19051, 19546, 20086,
    20585, 21075, 21597, 22094, 22604, 23138, 23668, 24158, 24651, 25205, 25708, 26186, 26737, 27242, 27721, 28269,
    28784, 29281, 29775, 30278, 30821] : List ℕ).map unpackPrefixTriangle,[],[⟨65,67⟩]⟩

private theorem prefixBase7_53 : Base 7 53 :=
  ⟨plan7_53,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_54 : MixedPlan := ⟨([4169, 4764, 5274, 5698, 6250, 6796, 7236, 7815, 8322, 8808, 9357, 9800, 10391, 10816, 11389, 11847,
    12408, 12875, 13382, 13935, 14410, 14958, 15427, 15996, 16510, 17012, 17486, 18047, 18515, 19006, 19561, 20037,
    20569, 21079, 21584, 22106, 22629, 23126, 23675, 24159, 24664, 25153, 25684, 26221, 26739, 27215, 27711, 28253,
    28779, 29297, 29799, 30306, 30812, 31308] : List ℕ).map unpackPrefixTriangle,[],[⟨166,168⟩]⟩

private theorem prefixBase7_54 : Base 7 54 :=
  ⟨plan7_54,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_56 : MixedPlan := ⟨([4174, 4775, 5200, 5724, 6225, 6738, 7297, 7837, 8344, 8853, 9362, 9811, 10380, 10902, 11419, 11915,
    12355, 12864, 13396, 13956, 14455, 14935, 15465, 15978, 16483, 17038, 17504, 18046, 18505, 19019, 19554, 20044,
    20581, 21089, 21615, 22129, 22642, 23119, 23669, 24168, 24698, 25159, 25694, 26182, 26690, 27208, 27748, 28228,
    28749, 29272, 29803, 30277, 30794, 31340, 31809, 32341] : List ℕ).map unpackPrefixTriangle,[],[⟨173,174⟩]⟩

private theorem prefixBase7_56 : Base 7 56 :=
  ⟨plan7_56,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_57 : MixedPlan := ⟨([4225, 4763, 5288, 5725, 6214, 6818, 7328, 7838, 8307, 8778, 9328, 9863, 10346, 10911, 11405, 11923,
    12356, 12942, 13451, 13907, 14480, 14924, 15432, 15950, 16498, 17020, 17487, 17986, 18512, 19029, 19551, 20056,
    20551, 21059, 21600, 22144, 22635, 23161, 23651, 24167, 24660, 25157, 25690, 26237, 26741, 27217, 27746, 28254,
    28759, 29304, 29761, 30305, 30839, 31332, 31830, 32329, 32857] : List ℕ).map unpackPrefixTriangle,[],[⟨75,77⟩]⟩

private theorem prefixBase7_57 : Base 7 57 :=
  ⟨plan7_57,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_58 : MixedPlan := ⟨([4271, 4778, 5288, 5779, 6313, 6817, 7277, 7790, 8264, 8859, 9369, 9824, 10310, 10895, 11404, 11913,
    12385, 12932, 13442, 13890, 14409, 14919, 15435, 16014, 16458, 17014, 17494, 17988, 18508, 19061, 19540, 20055,
    20588, 21116, 21573, 22132, 22622, 23144, 23647, 24162, 24656, 25221, 25727, 26211, 26701, 27249, 27729, 28239,
    28779, 29266, 29774, 30293, 30812, 31351, 31858, 32339, 32835, 33382] : List ℕ).map unpackPrefixTriangle,[],[⟨89,91⟩]⟩

private theorem prefixBase7_58 : Base 7 58 :=
  ⟨plan7_58,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_60 : MixedPlan := ⟨([4274, 4787, 5286, 5704, 6317, 6727, 7343, 7753, 8363, 8871, 9297, 9886, 10322, 10829, 11397, 11889,
    12420, 12939, 13455, 13978, 14414, 14937, 15446, 15972, 16480, 17008, 17557, 18031, 18570, 19079, 19570, 20058,
    20560, 21101, 21596, 22121, 22603, 23157, 23659, 24159, 24652, 25198, 25687, 26182, 26732, 27263, 27741, 28275,
    28757, 29309, 29764, 30312, 30811, 31301, 31847, 32350, 32865, 33359, 33866, 34405] : List ℕ).map unpackPrefixTriangle,[],[⟨122,123⟩]⟩

private theorem prefixBase7_60 : Base 7 60 :=
  ⟨plan7_60,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_61 : MixedPlan := ⟨([4248, 4780, 5261, 5706, 6323, 6826, 7342, 7845, 8291, 8791, 9314, 9819, 10321, 10913, 11428, 11866,
    12382, 12923, 13394, 13929, 14429, 14987, 15506, 15960, 16454, 17052, 17480, 18044, 18521, 19019, 19589, 20065,
    20618, 21109, 21615, 22087, 22668, 23182, 23683, 24209, 24703, 25167, 25707, 26234, 26727, 27209, 27724, 28252,
    28750, 29293, 29773, 30303, 30803, 31361, 31844, 32342, 32848, 33400, 33876, 34400, 34885] : List ℕ).map unpackPrefixTriangle,[],[⟨167,169⟩]⟩

private theorem prefixBase7_61 : Base 7 61 :=
  ⟨plan7_61,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_62 : MixedPlan := ⟨([4263, 4793, 5292, 5798, 6246, 6821, 7344, 7789, 8284, 8815, 9301, 9889, 10403, 10920, 11364, 11924,
    12437, 12944, 13405, 13907, 14434, 14924, 15522, 16027, 16456, 17008, 17489, 18015, 18549, 19050, 19534, 20120,
    20581, 21138, 21636, 22115, 22602, 23134, 23629, 24154, 24712, 25168, 25720, 26225, 26703, 27243, 27773, 28293,
    28756, 29254, 29831, 30305, 30841, 31366, 31832, 32352, 32855, 33362, 33883, 34375, 34902, 35417] : List ℕ).map unpackPrefixTriangle,[],[⟨73,75⟩]⟩

private theorem prefixBase7_62 : Base 7 62 :=
  ⟨plan7_62,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_64 : MixedPlan := ⟨([4205, 4773, 5206, 5714, 6223, 6828, 7252, 7842, 8351, 8860, 9293, 9803, 10398, 10832, 11349, 11916,
    12375, 12961, 13404, 13897, 14414, 14985, 15509, 15953, 16467, 16986, 17544, 18061, 18504, 19094, 19566, 20110,
    20594, 21111, 21608, 22173, 22652, 23191, 23626, 24216, 24692, 25233, 25705, 26200, 26756, 27274, 27737, 28293,
    28769, 29328, 29818, 30338, 30855, 31361, 31865, 32390, 32896, 33382, 33919, 34435, 34919, 35441, 35939, 36428] : List ℕ).map unpackPrefixTriangle,[],[⟨125,126⟩]⟩

private theorem prefixBase7_64 : Base 7 64 :=
  ⟨plan7_64,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_65 : MixedPlan := ⟨([4188, 4779, 5250, 5805, 6220, 6741, 7263, 7814, 8362, 8889, 9395, 9886, 10339, 10921, 11347, 11884,
    12375, 12974, 13390, 13978, 14418, 15013, 15444, 16008, 16475, 17035, 17487, 18053, 18528, 19103, 19553, 20057,
    20644, 21144, 21625, 22097, 22629, 23187, 23672, 24179, 24688, 25195, 25703, 26239, 26770, 27238, 27789, 28308,
    28766, 29302, 29776, 30350, 30842, 31358, 31873, 32393, 32893, 33366, 33909, 34394, 34909, 35402, 35946, 36425,
    36980] : List ℕ).map unpackPrefixTriangle,[],[⟨75,77⟩]⟩

private theorem prefixBase7_65 : Base 7 65 :=
  ⟨plan7_65,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_66 : MixedPlan := ⟨([4174, 4693, 5314, 5820, 6233, 6838, 7251, 7770, 8336, 8843, 9357, 9875, 10417, 10850, 11449, 11951,
    12381, 12899, 13491, 13989, 14459, 14954, 15513, 16044, 16548, 16970, 17516, 18007, 18523, 19107, 19552, 20122,
    20630, 21112, 21592, 22164, 22642, 23120, 23627, 24195, 24704, 25245, 25736, 26228, 26753, 27254, 27732, 28292,
    28784, 29276, 29778, 30351, 30815, 31308, 31844, 32382, 32877, 33384, 33871, 34407, 34949, 35405, 35950, 36433,
    36966, 37487] : List ℕ).map unpackPrefixTriangle,[],[⟨113,115⟩]⟩

private theorem prefixBase7_66 : Base 7 66 :=
  ⟨plan7_66,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_68 : MixedPlan := ⟨([4208, 4778, 5198, 5830, 6227, 6833, 7264, 7872, 8298, 8812, 9398, 9843, 10424, 10844, 11381, 11952,
    12453, 12880, 13460, 13983, 14439, 14933, 15510, 15962, 16539, 17007, 17571, 18027, 18604, 19044, 19554, 20070,
    20642, 21161, 21647, 22100, 22680, 23200, 23634, 24211, 24652, 25220, 25761, 26199, 26747, 27240, 27797, 28278,
    28807, 29293, 29826, 30327, 30806, 31325, 31877, 32357, 32897, 33371, 33932, 34420, 34893, 35417, 35921, 36449,
    36963, 37470, 37967, 38526] : List ℕ).map unpackPrefixTriangle,[],[⟨212,213⟩]⟩

private theorem prefixBase7_68 : Base 7 68 :=
  ⟨plan7_68,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_69 : MixedPlan := ⟨([4273, 4704, 5288, 5802, 6258, 6784, 7274, 7863, 8294, 8814, 9402, 9920, 10333, 10940, 11376, 11960,
    12479, 12989, 13449, 14003, 14466, 15035, 15533, 15963, 16564, 16974, 17512, 18008, 18521, 19038, 19542, 20065,
    20579, 21084, 21657, 22119, 22683, 23200, 23700, 24207, 24721, 25247, 25751, 26228, 26774, 27215, 27790, 28277,
    28781, 29303, 29804, 30323, 30807, 31353, 31851, 32357, 32917, 33415, 33887, 34381, 34945, 35413, 35980, 36433,
    36954, 37474, 37971, 38500, 38992] : List ℕ).map unpackPrefixTriangle,[],[⟨82,84⟩]⟩

private theorem prefixBase7_69 : Base 7 69 :=
  ⟨plan7_69,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_70 : MixedPlan := ⟨([4301, 4688, 5327, 5742, 6266, 6737, 7284, 7764, 8395, 8903, 9404, 9924, 10392, 10834, 11440, 11859,
    12459, 12890, 13478, 14015, 14448, 14975, 15453, 15950, 16491, 17000, 17554, 18099, 18573, 19082, 19592, 20137,
    20594, 21112, 21672, 22108, 22616, 23189, 23657, 24206, 24739, 25241, 25695, 26243, 26722, 27283, 27761, 28278,
    28773, 29339, 29781, 30327, 30845, 31329, 31872, 32358, 32901, 33424, 33909, 34430, 34912, 35407, 35940, 36443,
    36951, 37484, 37974, 38529, 39023, 39548] : List ℕ).map unpackPrefixTriangle,[],[⟨184,186⟩]⟩

private theorem prefixBase7_70 : Base 7 70 :=
  ⟨plan7_70,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_72 : MixedPlan := ⟨([4244, 4697, 5327, 5834, 6256, 6769, 7251, 7760, 8401, 8798, 9297, 9812, 10438, 10947, 11364, 11862,
    12445, 12974, 13441, 14002, 14477, 14964, 15465, 16031, 16490, 17050, 17560, 18082, 18581, 19108, 19638, 20072,
    20598, 21102, 21684, 22187, 22615, 23205, 23634, 24225, 24739, 25173, 25773, 26229, 26751, 27283, 27736, 28293,
    28762, 29303, 29832, 30340, 30843, 31392, 31897, 32370, 32893, 33419, 33893, 34412, 34918, 35465, 35936, 36473,
    37004, 37506, 38038, 38544, 39032, 39531, 40051, 40541] : List ℕ).map unpackPrefixTriangle,[],[⟨91,92⟩]⟩

private theorem prefixBase7_72 : Base 7 72 :=
  ⟨plan7_72,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_73 : MixedPlan := ⟨([4290, 4725, 5277, 5727, 6226, 6787, 7290, 7888, 8395, 8901, 9423, 9839, 10431, 10940, 11366, 11894,
    12402, 12971, 13487, 13996, 14506, 15041, 15449, 15957, 16544, 17079, 17516, 18106, 18609, 19065, 19546, 20049,
    20589, 21099, 21591, 22201, 22710, 23132, 23651, 24176, 24755, 25243, 25684, 26225, 26728, 27233, 27794, 28329,
    28763, 29317, 29811, 30369, 30823, 31355, 31871, 32388, 32919, 33368, 33944, 34402, 34902, 35471, 35980, 36487,
    36960, 37469, 37988, 38501, 39017, 39534, 40075, 40531, 41085] : List ℕ).map unpackPrefixTriangle,[],[⟨178,180⟩]⟩

private theorem prefixBase7_73 : Base 7 73 :=
  ⟨plan7_73,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_74 : MixedPlan := ⟨([4187, 4723, 5333, 5746, 6279, 6873, 7380, 7772, 8403, 8907, 9403, 9864, 10442, 10900, 11458, 11972,
    12495, 13004, 13500, 13998, 14479, 14951, 15528, 16069, 16469, 17056, 17564, 18093, 18548, 19088, 19567, 20063,
    20593, 21142, 21683, 22179, 22612, 23162, 23635, 24242, 24658, 25176, 25765, 26202, 26711, 27282, 27766, 28264,
    28778, 29304, 29789, 30335, 30814, 31363, 31877, 32382, 32870, 33376, 33890, 34446, 34905, 35429, 35980, 36464,
    36950, 37485, 37998, 38505, 39012, 39532, 40033, 40593, 41098, 41591] : List ℕ).map unpackPrefixTriangle,[],[⟨121,123⟩]⟩

private theorem prefixBase7_74 : Base 7 74 :=
  ⟨plan7_74,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_76 : MixedPlan := ⟨([4197, 4754, 5345, 5832, 6284, 6747, 7385, 7785, 8404, 8814, 9310, 9931, 10363, 10855, 11458, 11967,
    12484, 12998, 13496, 14012, 14515, 15020, 15534, 16006, 16473, 17076, 17556, 18112, 18591, 19039, 19549, 20161,
    20566, 21181, 21612, 22135, 22635, 23125, 23730, 24177, 24675, 25229, 25776, 26269, 26759, 27250, 27738, 28302,
    28787, 29313, 29794, 30383, 30865, 31324, 31831, 32378, 32874, 33376, 33894, 34420, 34985, 35461, 35951, 36510,
    37028, 37512, 38013, 38488, 39009, 39524, 40064, 40602, 41099, 41609, 42068, 42634] : List ℕ).map unpackPrefixTriangle,[],[⟨117,118⟩]⟩

private theorem prefixBase7_76 : Base 7 76 :=
  ⟨plan7_76,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_77 : MixedPlan := ⟨([4213, 4787, 5338, 5848, 6266, 6746, 7388, 7891, 8308, 8925, 9303, 9847, 10445, 10960, 11370, 11977,
    12397, 12989, 13499, 13938, 14454, 14961, 15537, 16033, 16588, 17008, 17593, 18084, 18532, 19130, 19557, 20091,
    20566, 21119, 21697, 22212, 22668, 23190, 23689, 24184, 24728, 25279, 25748, 26293, 26719, 27234, 27750, 28254,
    28760, 29344, 29853, 30329, 30863, 31342, 31855, 32415, 32857, 33409, 33916, 34467, 34924, 35424, 35944, 36459,
    36994, 37473, 38023, 38531, 39005, 39578, 40091, 40606, 41052, 41557, 42099, 42595, 43099] : List ℕ).map unpackPrefixTriangle,[],[⟨210,212⟩]⟩

private theorem prefixBase7_77 : Base 7 77 :=
  ⟨plan7_77,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_78 : MixedPlan := ⟨([4290, 4841, 5351, 5720, 6273, 6881, 7282, 7901, 8337, 8919, 9428, 9937, 10446, 10955, 11350, 11883,
    12381, 12992, 13502, 13979, 14442, 14951, 15484, 16076, 16557, 17083, 17560, 18032, 18521, 19107, 19592, 20108,
    20571, 21089, 21599, 22108, 22723, 23134, 23735, 24228, 24703, 25236, 25743, 26274, 26744, 27282, 27750, 28328,
    28782, 29328, 29814, 30330, 30887, 31322, 31901, 32377, 32918, 33433, 33897, 34474, 34958, 35493, 35966, 36450,
    36951, 37525, 38021, 38516, 39013, 39535, 40036, 40567, 41069, 41576, 42142, 42656, 43104, 43643] : List ℕ).map unpackPrefixTriangle,[],[⟨113,115⟩]⟩

private theorem prefixBase7_78 : Base 7 78 :=
  ⟨plan7_78,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_80 : MixedPlan := ⟨([4302, 4806, 5294, 5841, 6368, 6874, 7397, 7852, 8424, 8856, 9348, 9856, 10465, 10879, 11368, 11954,
    12384, 13013, 13417, 13918, 14445, 14937, 15473, 15960, 16487, 16987, 17537, 18132, 18642, 19066, 19557, 20145,
    20625, 21200, 21706, 22126, 22620, 23195, 23748, 24175, 24767, 25232, 25699, 26295, 26775, 27243, 27829, 28328,
    28787, 29357, 29875, 30303, 30882, 31397, 31846, 32381, 32861, 33414, 33967, 34404, 34930, 35474, 36010, 36508,
    37025, 37514, 38018, 38517, 39002, 39566, 40034, 40564, 41066, 41612, 42107, 42593, 43141, 43632, 44140, 44685] : List ℕ).map unpackPrefixTriangle,[],[⟨189,190⟩]⟩

private theorem prefixBase7_80 : Base 7 80 :=
  ⟨plan7_80,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_81 : MixedPlan := ⟨([4210, 4849, 5238, 5737, 6247, 6836, 7370, 7861, 8407, 8939, 9322, 9920, 10337, 10974, 11459, 11880,
    12508, 12912, 13485, 13917, 14533, 14940, 15539, 16062, 16478, 17067, 17506, 18010, 18632, 19045, 19569, 20070,
    20686, 21126, 21640, 22116, 22710, 23135, 23694, 24203, 24779, 25223, 25777, 26295, 26780, 27244, 27781, 28334,
    28771, 29328, 29785, 30318, 30905, 31389, 31894, 32347, 32927, 33429, 33968, 34400, 34980, 35457, 36007, 36500,
    37022, 37541, 38054, 38553, 39084, 39594, 40082, 40579, 41071, 41640, 42091, 42626, 43131, 43629, 44151, 44696,
    45201] : List ℕ).map unpackPrefixTriangle,[],[⟨160,162⟩]⟩

private theorem prefixBase7_81 : Base 7 81 :=
  ⟨plan7_81,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_82 : MixedPlan := ⟨([4218, 4849, 5348, 5753, 6267, 6890, 7405, 7892, 8422, 8920, 9437, 9855, 10446, 10976, 11465, 11887,
    12483, 13004, 13438, 14049, 14469, 14993, 15524, 16090, 16583, 17020, 17536, 18040, 18609, 19142, 19554, 20182,
    20571, 21199, 21664, 22157, 22699, 23142, 23702, 24234, 24682, 25230, 25758, 26271, 26812, 27236, 27757, 28298,
    28767, 29292, 29806, 30298, 30816, 31357, 31860, 32396, 32871, 33395, 33981, 34491, 34933, 35435, 36013, 36456,
    37003, 37469, 37993, 38497, 39056, 39516, 40048, 40561, 41089, 41573, 42102, 42610, 43107, 43657, 44151, 44638,
    45204, 45711] : List ℕ).map unpackPrefixTriangle,[],[⟨242,244⟩]⟩

private theorem prefixBase7_82 : Base 7 82 :=
  ⟨plan7_82,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_84 : MixedPlan := ⟨([4326, 4769, 5359, 5755, 6389, 6765, 7409, 7800, 8333, 8937, 9310, 9955, 10403, 10898, 11484, 11901,
    12501, 13010, 13538, 13940, 14539, 14956, 15510, 16038, 16608, 17002, 17596, 18113, 18655, 19039, 19573, 20163,
    20584, 21110, 21604, 22184, 22728, 23248, 23723, 24242, 24730, 25184, 25710, 26308, 26737, 27315, 27834, 28359,
    28769, 29385, 29789, 30313, 30822, 31343, 31874, 32380, 32889, 33409, 33907, 34453, 34923, 35480, 35968, 36499,
    37053, 37477, 37991, 38573, 39045, 39538, 40094, 40584, 41086, 41610, 42153, 42627, 43184, 43647, 44130, 44700,
    45175, 45708, 46172, 46691] : List ℕ).map unpackPrefixTriangle,[],[⟨204,205⟩]⟩

private theorem prefixBase7_84 : Base 7 84 :=
  ⟨plan7_84,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_85 : MixedPlan := ⟨([4237, 4746, 5303, 5882, 6254, 6799, 7398, 7876, 8318, 8807, 9445, 9952, 10465, 10972, 11501, 12004,
    12393, 13035, 13494, 14043, 14570, 14973, 15582, 16081, 16590, 17090, 17631, 18037, 18529, 19139, 19554, 20113,
    20611, 21143, 21636, 22123, 22623, 23226, 23671, 24172, 24735, 25192, 25760, 26325, 26735, 27245, 27812, 28304,
    28796, 29382, 29887, 30321, 30877, 31347, 31945, 32426, 32862, 33376, 33965, 34479, 34984, 35456, 36028, 36537,
    36970, 37469, 38028, 38512, 39089, 39526, 40073, 40617, 41083, 41607, 42083, 42617, 43126, 43647, 44146, 44711,
    45157, 45684, 46180, 46722, 47238] : List ℕ).map unpackPrefixTriangle,[],[⟨146,148⟩]⟩

private theorem prefixBase7_85 : Base 7 85 :=
  ⟨plan7_85,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_86 : MixedPlan := ⟨([4204, 4866, 5240, 5791, 6268, 6788, 7379, 7921, 8441, 8924, 9319, 9961, 10470, 10979, 11488, 11870,
    12507, 12912, 13417, 14060, 14461, 15080, 15501, 16062, 16583, 17092, 17602, 18024, 18636, 19130, 19603, 20176,
    20591, 21105, 21623, 22150, 22737, 23137, 23740, 24197, 24703, 25226, 25755, 26227, 26772, 27250, 27776, 28286,
    28855, 29362, 29854, 30409, 30863, 31416, 31839, 32355, 32864, 33432, 33948, 34450, 34966, 35525, 35984, 36487,
    37004, 37565, 38052, 38569, 39091, 39573, 40034, 40611, 41078, 41601, 42093, 42664, 43131, 43692, 44205, 44650,
    45163, 45733, 46254, 46693, 47214, 47738] : List ℕ).map unpackPrefixTriangle,[],[⟨100,102⟩]⟩

private theorem prefixBase7_86 : Base 7 86 :=
  ⟨plan7_86,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_88 : MixedPlan := ⟨([4200, 4707, 5231, 5735, 6334, 6911, 7363, 7790, 8445, 8949, 9458, 9967, 10476, 11003, 11494, 12003,
    12410, 13022, 13532, 14041, 14487, 14967, 15570, 16002, 16595, 17003, 17608, 18117, 18650, 19136, 19689, 20155,
    20636, 21088, 21639, 22133, 22641, 23160, 23670, 24232, 24678, 25220, 25726, 26213, 26765, 27291, 27797, 28342,
    28886, 29331, 29879, 30347, 30848, 31399, 31867, 32356, 32927, 33377, 33950, 34428, 34961, 35466, 35971, 36530,
    36991, 37519, 37986, 38573, 39048, 39553, 40089, 40563, 41069, 41626, 42168, 42638, 43188, 43654, 44203, 44730,
    45189, 45684, 46249, 46766, 47279, 47786, 48272, 48806] : List ℕ).map unpackPrefixTriangle,[],[⟨105,106⟩]⟩

private theorem prefixBase7_88 : Base 7 88 :=
  ⟨plan7_88,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_89 : MixedPlan := ⟨([4349, 4825, 5334, 5897, 6400, 6894, 7278, 7866, 8294, 8801, 9455, 9860, 10480, 10989, 11399, 11895,
    12389, 13042, 13533, 13963, 14463, 14953, 15573, 16113, 16587, 16994, 17623, 18061, 18642, 19052, 19681, 20088,
    20620, 21222, 21626, 22142, 22680, 23139, 23705, 24276, 24750, 25201, 25820, 26249, 26754, 27285, 27781, 28338,
    28864, 29331, 29867, 30401, 30892, 31437, 31900, 32356, 32938, 33470, 33899, 34501, 35022, 35457, 35998, 36458,
    37000, 37514, 37999, 38509, 39072, 39528, 40053, 40576, 41103, 41618, 42096, 42644, 43197, 43635, 44200, 44719,
    45159, 45729, 46259, 46746, 47287, 47732, 48278, 48761, 49275] : List ℕ).map unpackPrefixTriangle,[],[⟨165,167⟩]⟩

private theorem prefixBase7_89 : Base 7 89 :=
  ⟨plan7_89,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_90 : MixedPlan := ⟨([4347, 4842, 5376, 5894, 6251, 6790, 7422, 7821, 8335, 8962, 9444, 9864, 10398, 10875, 11514, 12029,
    12394, 13027, 13553, 13966, 14497, 15005, 15567, 15974, 16617, 16995, 17511, 18020, 18570, 19055, 19595, 20128,
    20710, 21141, 21698, 22124, 22710, 23255, 23770, 24248, 24752, 25250, 25805, 26318, 26846, 27237, 27873, 28345,
    28836, 29396, 29836, 30388, 30851, 31415, 31911, 32366, 32892, 33450, 33945, 34469, 35019, 35473, 35945, 36498,
    36979, 37496, 38059, 38522, 39078, 39549, 40136, 40616, 41141, 41570, 42179, 42605, 43134, 43683, 44159, 44661,
    45206, 45680, 46198, 46764, 47208, 47744, 48257, 48761, 49265, 49816] : List ℕ).map unpackPrefixTriangle,[],[⟨114,116⟩]⟩

private theorem prefixBase7_90 : Base 7 90 :=
  ⟨plan7_90,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_92 : MixedPlan := ⟨([4361, 4785, 5223, 5781, 6317, 6904, 7405, 7924, 8442, 8926, 9454, 9834, 10466, 10966, 11516, 11903,
    12513, 12910, 13428, 13945, 14591, 15082, 15553, 16119, 16576, 17028, 17512, 18032, 18539, 19118, 19601, 20197,
    20599, 21146, 21747, 22204, 22726, 23151, 23785, 24178, 24758, 25203, 25720, 26213, 26763, 27336, 27803, 28286,
    28818, 29306, 29814, 30317, 30924, 31433, 31959, 32413, 32876, 33382, 34008, 34482, 35028, 35534, 35980, 36489,
    37033, 37573, 38054, 38544, 39063, 39623, 40125, 40601, 41093, 41596, 42120, 42630, 43131, 43704, 44149, 44715,
    45252, 45673, 46180, 46755, 47284, 47744, 48315, 48781, 49327, 49795, 50338, 50846] : List ℕ).map unpackPrefixTriangle,[],[⟨129,130⟩]⟩

private theorem prefixBase7_92 : Base 7 92 :=
  ⟨plan7_92,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_93 : MixedPlan := ⟨([4325, 4723, 5267, 5866, 6255, 6787, 7409, 7952, 8321, 8944, 9344, 9926, 10370, 11015, 11528, 11889,
    12511, 13036, 13562, 14080, 14450, 15058, 15609, 16094, 16516, 17001, 17526, 18162, 18535, 19102, 19597, 20111,
    20665, 21126, 21611, 22142, 22668, 23150, 23687, 24183, 24790, 25285, 25771, 26339, 26745, 27303, 27796, 28268,
    28846, 29288, 29876, 30424, 30931, 31415, 31950, 32358, 32962, 33433, 34000, 34463, 35015, 35547, 36055, 36524,
    37040, 37538, 38065, 38517, 39068, 39575, 40061, 40634, 41149, 41673, 42162, 42683, 43204, 43708, 44200, 44650,
    45168, 45669, 46271, 46714, 47224, 47732, 48265, 48749, 49322, 49791, 50330, 50848, 51333] : List ℕ).map unpackPrefixTriangle,[],[⟨205,207⟩]⟩

private theorem prefixBase7_93 : Base 7 93 :=
  ⟨plan7_93,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_94 : MixedPlan := ⟨([4214, 4872, 5223, 5743, 6415, 6917, 7417, 7801, 8464, 8915, 9482, 9832, 10472, 10921, 11366, 11892,
    12395, 12937, 13429, 14002, 14441, 15012, 15495, 16128, 16617, 17004, 17616, 18130, 18600, 19164, 19658, 20218,
    20600, 21140, 21689, 22231, 22643, 23191, 23781, 24194, 24703, 25213, 25766, 26338, 26752, 27250, 27845, 28396,
    28854, 29375, 29850, 30396, 30919, 31415, 31905, 32474, 32938, 33497, 33950, 34413, 34961, 35438, 36046, 36502,
    37006, 37570, 38044, 38603, 39104, 39556, 40089, 40629, 41160, 41578, 42157, 42682, 43203, 43721, 44181, 44696,
    45190, 45725, 46243, 46763, 47302, 47760, 48275, 48752, 49281, 49810, 50348, 50843, 51319, 51896] : List ℕ).map unpackPrefixTriangle,[],[⟨138,140⟩]⟩

private theorem prefixBase7_94 : Base 7 94 :=
  ⟨plan7_94,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_97 : MixedPlan := ⟨([4248, 4866, 5265, 5921, 6405, 6821, 7437, 7796, 8463, 8967, 9357, 10006, 10367, 10870, 11510, 11998,
    12399, 12943, 13582, 14031, 14445, 14981, 15587, 16012, 16494, 17042, 17638, 18069, 18552, 19158, 19658, 20112,
    20610, 21142, 21677, 22197, 22769, 23272, 23664, 24273, 24814, 25274, 25843, 26335, 26775, 27375, 27860, 28404,
    28801, 29403, 29859, 30444, 30909, 31461, 31849, 32472, 32963, 33462, 33930, 34427, 34990, 35553, 35962, 36569,
    36972, 37563, 38096, 38513, 39036, 39578, 40113, 40641, 41178, 41641, 42103, 42694, 43123, 43641, 44157, 44719,
    45188, 45675, 46274, 46706, 47265, 47788, 48325, 48797, 49269, 49800, 50304, 50864, 51348, 51865, 52350, 52870,
    53354] : List ℕ).map unpackPrefixTriangle,[],[⟨164,166⟩]⟩

private theorem prefixBase7_97 : Base 7 97 :=
  ⟨plan7_97,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_98 : MixedPlan := ⟨([4368, 4783, 5308, 5921, 6431, 6830, 7430, 7798, 8442, 8979, 9493, 9997, 10488, 11015, 11393, 11962,
    12420, 12930, 13446, 14071, 14446, 14995, 15542, 15995, 16619, 17087, 17667, 18026, 18657, 19065, 19696, 20161,
    20625, 21173, 21733, 22140, 22637, 23285, 23677, 24315, 24822, 25204, 25749, 26316, 26783, 27369, 27867, 28275,
    28844, 29353, 29891, 30315, 30912, 31349, 31872, 32370, 32887, 33517, 33986, 34447, 35013, 35448, 36013, 36582,
    36999, 37594, 38084, 38561, 39118, 39560, 40115, 40592, 41097, 41618, 42205, 42627, 43209, 43684, 44180, 44657,
    45183, 45718, 46232, 46703, 47309, 47819, 48290, 48803, 49320, 49821, 50298, 50827, 51308, 51852, 52366, 52916,
    53360, 53886] : List ℕ).map unpackPrefixTriangle,[],[⟨279,281⟩]⟩

private theorem prefixBase7_98 : Base 7 98 :=
  ⟨plan7_98,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_101 : MixedPlan := ⟨([4206, 4796, 5418, 5772, 6421, 6909, 7448, 7855, 8426, 8817, 9490, 9851, 10510, 10902, 11409, 12057,
    12422, 12944, 13433, 13950, 14555, 15130, 15476, 16084, 16636, 17018, 17573, 18076, 18557, 19190, 19680, 20222,
    20739, 21119, 21759, 22130, 22784, 23177, 23775, 24226, 24803, 25304, 25779, 26272, 26873, 27313, 27885, 28353,
    28887, 29415, 29899, 30382, 30832, 31457, 31910, 32385, 32877, 33524, 34031, 34424, 34949, 35469, 36080, 36495,
    37077, 37561, 38077, 38632, 39112, 39552, 40154, 40565, 41075, 41658, 42138, 42615, 43144, 43714, 44249, 44725,
    45194, 45700, 46228, 46796, 47253, 47796, 48291, 48823, 49358, 49775, 50300, 50840, 51364, 51871, 52394, 52920,
    53379, 53967, 54411, 54919, 55494] : List ℕ).map unpackPrefixTriangle,[],[⟨176,178⟩]⟩

private theorem prefixBase7_101 : Base 7 101 :=
  ⟨plan7_101,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_102 : MixedPlan := ⟨([4287, 4892, 5392, 5899, 6340, 6822, 7413, 7923, 8349, 8991, 9409, 9863, 10511, 11032, 11387, 11897,
    12477, 13077, 13454, 13955, 14470, 14970, 15512, 16137, 16647, 17024, 17668, 18136, 18579, 19136, 19581, 20229,
    20689, 21125, 21617, 22256, 22654, 23180, 23666, 24203, 24790, 25344, 25819, 26334, 26842, 27375, 27758, 28415,
    28791, 29296, 29917, 30452, 30831, 31482, 31996, 32459, 32952, 33412, 33972, 34511, 35033, 35565, 35960, 36519,
    37090, 37611, 38113, 38601, 39077, 39583, 40060, 40676, 41110, 41625, 42211, 42633, 43124, 43692, 44210, 44690,
    45183, 45683, 46278, 46769, 47222, 47804, 48257, 48834, 49288, 49820, 50325, 50864, 51412, 51842, 52419, 52923,
    53386, 53941, 54420, 54901, 55501, 56014] : List ℕ).map unpackPrefixTriangle,[],[⟨141,143⟩]⟩

private theorem prefixBase7_102 : Base 7 102 :=
  ⟨plan7_102,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_105 : MixedPlan := ⟨([4245, 4854, 5428, 5906, 6268, 6960, 7474, 7828, 8330, 8838, 9372, 10018, 10439, 11036, 11422, 12054,
    12564, 13098, 13432, 14092, 14549, 15111, 15621, 16130, 16527, 17149, 17529, 18049, 18572, 19103, 19595, 20206,
    20715, 21265, 21734, 22243, 22690, 23190, 23674, 24281, 24821, 25299, 25765, 26264, 26891, 27252, 27897, 28341,
    28881, 29371, 29921, 30408, 30970, 31360, 31915, 32387, 32951, 33394, 33978, 34525, 34958, 35451, 35975, 36537,
    36989, 37618, 38125, 38526, 39027, 39561, 40080, 40567, 41192, 41660, 42204, 42700, 43248, 43751, 44240, 44756,
    45216, 45695, 46241, 46758, 47274, 47757, 48300, 48866, 49284, 49846, 50360, 50911, 51318, 51865, 52402, 52929,
    53415, 53962, 54479, 54974, 55469, 55938, 56453, 56945, 57461] : List ℕ).map unpackPrefixTriangle,[],[⟨145,147⟩]⟩

private theorem prefixBase7_105 : Base 7 105 :=
  ⟨plan7_105,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_106 : MixedPlan := ⟨([4353, 4752, 5292, 5934, 6447, 6955, 7406, 7897, 8474, 8982, 9411, 10014, 10500, 10938, 11511, 11927,
    12580, 13094, 13461, 14107, 14612, 15144, 15508, 16043, 16633, 17140, 17542, 18077, 18596, 19216, 19741, 20137,
    20731, 21271, 21770, 22132, 22802, 23201, 23820, 24314, 24839, 25323, 25727, 26383, 26755, 27256, 27842, 28281,
    28786, 29427, 29841, 30368, 30966, 31355, 31879, 32394, 32894, 33427, 34033, 34462, 34935, 35495, 35980, 36574,
    37082, 37556, 38030, 38614, 39157, 39552, 40088, 40589, 41089, 41589, 42172, 42652, 43197, 43656, 44272, 44683,
    45235, 45690, 46265, 46788, 47266, 47779, 48271, 48772, 49383, 49829, 50342, 50818, 51333, 51866, 52423, 52861,
    53403, 53897, 54390, 54965, 55411, 56023, 56444, 56982, 57490, 58060] : List ℕ).map unpackPrefixTriangle,[],[⟨191,193⟩]⟩

private theorem prefixBase7_106 : Base 7 106 :=
  ⟨plan7_106,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_109 : MixedPlan := ⟨([4422, 4821, 5420, 5891, 6461, 6916, 7472, 7970, 8511, 9000, 9509, 10011, 10528, 11067, 11556, 11909,
    12476, 12993, 13444, 13947, 14485, 15051, 15558, 16010, 16659, 17098, 17600, 18215, 18708, 19159, 19750, 20206,
    20771, 21145, 21711, 22294, 22785, 23191, 23697, 24207, 24782, 25234, 25856, 26232, 26888, 27258, 27917, 28285,
    28799, 29451, 29947, 30438, 30982, 31353, 32010, 32464, 32947, 33461, 33955, 34423, 34989, 35470, 35984, 36491,
    37032, 37512, 38062, 38530, 39036, 39578, 40062, 40667, 41159, 41688, 42136, 42697, 43205, 43660, 44163, 44777,
    45221, 45716, 46235, 46751, 47251, 47778, 48257, 48806, 49336, 49900, 50336, 50852, 51385, 51879, 52396, 52877,
    53409, 53980, 54493, 54901, 55474, 55926, 56509, 57008, 57514, 57990, 58496, 59037, 59579] : List ℕ).map unpackPrefixTriangle,[],[⟨135,137⟩]⟩

private theorem prefixBase7_109 : Base 7 109 :=
  ⟨plan7_109,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_113 : MixedPlan := ⟨([4279, 4760, 5454, 5957, 6280, 6948, 7489, 7980, 8483, 9018, 9536, 10056, 10400, 11071, 11439, 12069,
    12561, 13099, 13582, 13986, 14612, 14995, 15524, 16037, 16638, 17050, 17575, 18075, 18578, 19196, 19587, 20240,
    20648, 21122, 21763, 22261, 22650, 23275, 23691, 24191, 24854, 25209, 25863, 26268, 26856, 27260, 27877, 28400,
    28939, 29341, 29932, 30439, 30848, 31458, 31907, 32437, 33050, 33500, 34007, 34483, 34948, 35523, 36088, 36629,
    36990, 37578, 38153, 38593, 39115, 39596, 40160, 40714, 41113, 41699, 42176, 42682, 43186, 43693, 44183, 44728,
    45185, 45777, 46220, 46735, 47262, 47826, 48367, 48773, 49373, 49823, 50301, 50811, 51341, 51923, 52369, 52942,
    53486, 53897, 54476, 54983, 55515, 55942, 56470, 56976, 57493, 57994, 58584, 59022, 59605, 60109, 60551, 61146,
    61652] : List ℕ).map unpackPrefixTriangle,[],[⟨341,343⟩]⟩

private theorem prefixBase7_113 : Base 7 113 :=
  ⟨plan7_113,MixedPlan.valid_of_check (by decide +kernel)⟩

theorem bounded7 (t : ℕ) (enough : t=0 ∨ 2*7-4<t) (small : ¬ grows 7 t) : Base 7 t := by
  have bound : t < 121 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  have enumerate : ∀ k : Fin 121, (k.val=0 ∨ 10<k.val) → ¬ grows 7 k.val → k.val ∈ [0, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 88, 89, 90, 92, 93, 94, 97, 98, 101, 102, 105, 106, 109, 113] := by
    simp only [grows,seed]
    decide +kernel
  have list : t ∈ [0, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 28, 29, 30, 32, 33, 34, 36, 37, 38, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 68, 69, 70, 72, 73, 74, 76, 77, 78, 80, 81, 82, 84, 85, 86, 88, 89, 90, 92, 93, 94, 97, 98, 101, 102, 105, 106, 109, 113] := enumerate ⟨t,bound⟩ enough small
  simp only [List.mem_cons, List.not_mem_nil, or_false] at list
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact prefixBase7_0
  · exact prefixBase7_11
  · exact prefixBase7_12
  · exact prefixBase7_13
  · exact prefixBase7_14
  · exact prefixBase7_15
  · exact prefixBase7_16
  · exact prefixBase7_17
  · exact prefixBase7_18
  · exact prefixBase7_20
  · exact prefixBase7_21
  · exact prefixBase7_22
  · exact prefixBase7_24
  · exact prefixBase7_25
  · exact prefixBase7_26
  · exact prefixBase7_28
  · exact prefixBase7_29
  · exact prefixBase7_30
  · exact prefixBase7_32
  · exact prefixBase7_33
  · exact prefixBase7_34
  · exact prefixBase7_36
  · exact prefixBase7_37
  · exact prefixBase7_38
  · exact prefixBase7_40
  · exact prefixBase7_41
  · exact prefixBase7_42
  · exact prefixBase7_44
  · exact prefixBase7_45
  · exact prefixBase7_46
  · exact prefixBase7_48
  · exact prefixBase7_49
  · exact prefixBase7_50
  · exact prefixBase7_52
  · exact prefixBase7_53
  · exact prefixBase7_54
  · exact prefixBase7_56
  · exact prefixBase7_57
  · exact prefixBase7_58
  · exact prefixBase7_60
  · exact prefixBase7_61
  · exact prefixBase7_62
  · exact prefixBase7_64
  · exact prefixBase7_65
  · exact prefixBase7_66
  · exact prefixBase7_68
  · exact prefixBase7_69
  · exact prefixBase7_70
  · exact prefixBase7_72
  · exact prefixBase7_73
  · exact prefixBase7_74
  · exact prefixBase7_76
  · exact prefixBase7_77
  · exact prefixBase7_78
  · exact prefixBase7_80
  · exact prefixBase7_81
  · exact prefixBase7_82
  · exact prefixBase7_84
  · exact prefixBase7_85
  · exact prefixBase7_86
  · exact prefixBase7_88
  · exact prefixBase7_89
  · exact prefixBase7_90
  · exact prefixBase7_92
  · exact prefixBase7_93
  · exact prefixBase7_94
  · exact prefixBase7_97
  · exact prefixBase7_98
  · exact prefixBase7_101
  · exact prefixBase7_102
  · exact prefixBase7_105
  · exact prefixBase7_106
  · exact prefixBase7_109
  · exact prefixBase7_113

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.Base w t := by
      apply MixedTable.extend_to_all _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.bounded7 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.realizes odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
