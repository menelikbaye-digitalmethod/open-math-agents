import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Even-order cycle decompositions. -/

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

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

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

end TwoHams
end

/- ExceptionalPacking -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

end TwoHams
end

/- TrianglePairTails -/
section
open SimpleGraph

namespace TwoHams

theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    have split : A ∪ {d,d+1} = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext x
      simp only [A,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have short : Short n (A ∪ {d,d+1}) := by
      rw [split]
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      omega
    have disj : Disjoint A {d,d+1} := by
      rw [Finset.disjoint_left]
      intro x hx hi
      have := (Finset.mem_Icc.mp hx).2
      simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    have both := join_jumps short disj (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [split] at both
    simpa only [rep,← Multiset.replicate_add,Nat.mul_succ] using both

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EvenPrism -/
section
open SimpleGraph
namespace TwoHams.Prism
private def slot (m i : ℕ) := i/2 + if i%4=0 ∨ i%4=3 then 0 else m

private noncomputable def perm (m : ℕ) : Fin (2*m) ≃ Fin (2*m) :=
  Equiv.ofBijective (fun i => ⟨slot m i.val,by have := i.isLt; unfold slot; split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      have h := congrArg Fin.val eq
      change slot m i.val=slot m j.val at h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold slot at h
      split_ifs at h <;> omega))

private def mate (m x : ℕ) :=
  if x=0 then m-1 else if x=m-1 then 0 else if x=m then 2*m-1 else
    if x=2*m-1 then m else if x < m then x+m else x-m

def matching {m : ℕ} (hm : 3 ≤ m) : (completeGraph (Fin (2*m))).Subgraph where
  verts := Set.univ
  Adj x y := mate m x.val=y.val
  adj_sub := by
    rintro x _ h rfl
    have := x.isLt
    unfold mate at h
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y h
    have := x.isLt
    have := y.isLt
    unfold mate at *
    split_ifs at * <;> omega⟩

theorem perfect {m : ℕ} (hm : 3 ≤ m) : (matching hm).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have := x.isLt
  exact ⟨⟨mate m x.val,by unfold mate; split_ifs <;> omega⟩,rfl,fun y h => Fin.ext (show mate m x.val=y.val from h).symm⟩

private theorem adj_top {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (Circulant (2*m) {m-1,m}).Adj u v ↔
    u.val+m-1=v.val ∨ v.val+m-1=u.val ∨ u.val+m=v.val ∨ v.val+m=u.val ∨
    u.val+m+1=v.val ∨ v.val+m+1=u.val := by
  change (u≠v ∧ ((u-v).val ∈ ({m-1,m} : Finset ℕ) ∨ (v-u).val ∈ ({m-1,m} : Finset ℕ))) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton,ne_eq,Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  rcases lt_or_ge u v with lt|le
  · rw [Fin.coe_sub_iff_lt.mpr lt,Fin.coe_sub_iff_le.mpr lt.le]
    have : u.val < v.val := lt
    omega
  · rcases lt_or_eq_of_le le with lt|rfl
    · rw [Fin.coe_sub_iff_le.mpr lt.le,Fin.coe_sub_iff_lt.mpr lt]
      have : v.val < u.val := lt
      omega
    · simp; omega

theorem incl {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    (matching hm).spanningCoe ≤ Circulant (2*m) {m-1,m} := by
  intro x y h
  rw [adj_top hm]
  change mate m x.val=y.val at h
  unfold mate at h
  split_ifs at h <;> omega

set_option maxHeartbeats 3000000 in
theorem hamilton {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    Realizes (Circulant (2*m) {m-1,m} \ (matching hm).spanningCoe) {2*m} := by
  apply relabel _ (folded_block_cycle (2*m) (by omega))
  refine {toEquiv := perm m, map_rel_iff' := ?_}
  intro i j
  change ((Circulant (2*m) {m-1,m}).Adj (perm m i) (perm m j) ∧
    ¬mate m (slot m i.val)=slot m j.val) ↔ blockStep (2*m) i.val j.val ∨ blockStep (2*m) j.val i.val
  rw [adj_top hm]
  change ((slot m i.val+m-1=slot m j.val ∨ slot m j.val+m-1=slot m i.val ∨
    slot m i.val+m=slot m j.val ∨ slot m j.val+m=slot m i.val ∨
    slot m i.val+m+1=slot m j.val ∨ slot m j.val+m+1=slot m i.val) ∧ _) ↔ _
  have := i.isLt
  have := j.isLt
  unfold slot mate blockStep
  split_ifs <;> omega

end TwoHams.Prism
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

/- SheetLift -/
section
namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

/- CyclicLayers -/
section
namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

/- CoreSwitch -/
section
namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

end TwoHams.Cayley
end

/- LayerTransport -/
section
namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

/- TorusBase -/
section
namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

end TwoHams.Cayley
end

/- LayerCoordinates -/
section
namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

/- EvenCayleySeeds -/
section
namespace TwoHams.Cayley

private def edgeOK {X : Type*} [DecidableEq X] (a b : Equiv.Perm X) (h v : X → Bool)
    (k : Bool) (x y : X) : Bool :=
  (h x==k && a x==y) || (h y==k && a y==x) ||
  (v x==k && b x==y) || (v y==k && b y==x)

private def from_paths {X : Type*} [DecidableEq X] (a b : Equiv.Perm X)
    (h v : X → Bool) (path : Bool → Fin 12 → X)
    (degree : ∀ x, bit (h x)+bit (h (a.symm x))+bit (v x)+bit (v (b.symm x))=2)
    (onto : ∀ k x, ∃ i, path k i=x)
    (steps : ∀ k i, edgeOK a b h v k (path k i) (path k (i+1))) : Coloring a b where
  ca := h
  cb := v
  degree := degree
  spans k P hor ver x y := by
    obtain ⟨i,rfl⟩ := onto k x
    obtain ⟨j,rfl⟩ := onto k y
    apply move_oneOrbit (n:=12) (d:=1) (by decide) (fun i => P (path k i)) _ i j
    intro i
    change P (path k i) ↔ P (path k (i+1))
    have ok := steps k i
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩
    · exact e ▸ hor _ c
    · exact (e ▸ hor _ c).symm
    · exact e ▸ ver _ c
    · exact (e ▸ ver _ c).symm

private theorem grow_core {X : Type*} [Finite X]
    {r₀ s₀ r s : ℕ} (rpos : 0 < r₀) (spos : 0 < s₀)
    (rhow : r=r₀+2*((r-r₀)/2)) (showS : s=s₀+2*((s-s₀)/2))
    {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (D : Coloring (layer r₀ rpos (along s₀ a)) (along r₀ (layer s₀ spos b)))
    (cm : ∀ k, ∃ y, D.ca (⟨r₀-1,by omega⟩,y)=k)
    (cross : ∀ k, ∃ i : Fin r₀, ∃ y, D.cb (i,⟨s₀-1,by omega⟩,y)=k) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨T,keep⟩ := (D.toSheet _ cm).more rpos (layer_oneOrbit _ ob) rhow
  let E := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, E.ca (⟨s₀-1,by omega⟩,p)=k := by
    obtain ⟨i,y,h⟩ := cross k
    refine ⟨(⟨i.val,by have := i.isLt; omega⟩,y),?_⟩
    change T.v i.val (⟨s₀-1,by omega⟩,y)=k
    exact (keep _ i.isLt _).trans (by simpa [Coloring.toSheet] using h)
  obtain ⟨U,_⟩ := (E.toSheet _ seam).more spos (layer_oneOrbit _ oa) showS
  exact ⟨U.coloring (by omega)⟩

namespace Seed1

private abbrev X := Fin 4 × Fin 3 × Fin 1
private abbrev a := move (n:=1) 1
private abbrev A := layer 4 (by decide) (along 3 a)
private abbrev B := along 4 (layer 3 (by decide) a)
private def h (x : X) : Bool := (1337 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def v (x : X) : Bool := (2646 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(3,0,0),(2,0,0),(2,2,0),(2,1,0),(3,1,0),(3,2,0),(0,2,0),(1,2,0),(1,0,0),(1,1,0),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0),(1,2,0),(2,2,0),(3,2,0),(3,0,0),(3,1,0),(0,1,0),(0,2,0)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 4 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=4) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 1, h (3,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 4, ∃ y : Fin 1, v (i,2,y)=k
    decide +kernel

end Seed1

namespace Seed2

private abbrev X := Fin 2 × Fin 3 × Fin 2
private abbrev a := move (n:=2) 1
private abbrev A := layer 2 (by decide) (along 3 a)
private abbrev B := along 2 (layer 3 (by decide) a)
private def h (x : X) : Bool := (2157 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def v (x : X) : Bool := (1446 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(1,0,1),(0,0,1),(0,2,0),(1,2,0),(0,2,1),(0,1,1),(1,1,0),(1,0,0),(1,2,1),(1,1,1),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,2,0),(1,1,0),(0,1,0),(0,2,0),(1,2,1),(0,2,1)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=2) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 2, h (1,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 2, ∃ y : Fin 2, v (i,2,y)=k
    decide +kernel

end Seed2

end TwoHams.Cayley
end

/- EvenSheet -/
section
namespace TwoHams.Cayley
variable {X : Type*} [Finite X] [DecidableEq X]

private theorem cut_orbit {u : Equiv.Perm X} (o : OneOrbit u) (a : X)
    (P : X → Prop) (step : ∀ y, y≠a → (P y ↔ P (u y))) (x y : X) : P x ↔ P y := by
  let R (z : X) := P z ↔ P a
  have prev (z : X) (hz : R z) : R (u.symm z) := by
    by_cases e : u.symm z=a
    · exact e ▸ Iff.rfl
    · exact (step _ e).trans (by simpa using hz : P (u (u.symm z)) ↔ P a)
  exact (o.symm.forward prev (x:=a) Iff.rfl x).trans (o.symm.forward prev (x:=a) Iff.rfl y).symm

theorem sheet_two {u tw : Equiv.Perm X} (ou : OneOrbit u) (ot : OneOrbit tw)
    (x : X) (ne : x ≠ u x) (comm : tw (u x)=u (tw x)) (away : ∃ y, y≠x ∧ y≠u x) :
    ∃ S : Sheet 2 u tw, ∀ k, ∃ y, S.v 1 y=k := by
  let H (i : ℕ) (y : X) := if i=0 then true else !(decide (y=x ∨ y=u x))
  let V (i : ℕ) (y : X) := decide (y=if i=0 then tw x else x)
  have twPre (a y : X) : tw.symm y=a ↔ y=tw a := by
    rw [←tw.injective.eq_iff,tw.apply_symm_apply]
  have uPre (a y : X) : u.symm y=a ↔ y=u a := by
    rw [←u.injective.eq_iff,u.apply_symm_apply]
  refine ⟨⟨H,V,?_,?_,?_⟩,?_⟩
  · intro i hi y
    interval_cases i
    · simp only [H,V,incoming,if_true,if_false,show 2-1=1 by decide,one_ne_zero,
        twPre,uPre,comm,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      have neq := tw.injective.ne ne
      rw [comm] at neq
      split_ifs <;> grind
    · simp only [H,V,incoming,one_ne_zero,if_false,show 1-1=0 by decide,if_true,uPre,
        bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split_ifs <;> grind
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,hy,hy'⟩ := away
      exact ⟨y,by simp [H,hy,hy']⟩
  · intro k P hor wrap ver i hi j hj y z
    cases k
    · have row (r : ℕ) (hr : r < 2) := cut_orbit ou (if r=0 then tw x else x) (P r)
        (fun t ht => ver r hr t (by simp [V,ht]))
      have link : P 1 x ↔ P 0 (tw x) := wrap x (by simp [H])
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 (tw x) := by
        interval_cases r
        · exact row 0 (by decide) t _
        · exact (row 1 (by decide) t x).trans link
      exact (all i hi y).trans (all j hj z).symm
    · have across (t : X) : P 0 t ↔ P 1 t := hor 0 t (by decide) rfl
      have along (t : X) (h : t≠x) (h' : t≠u x) : P 0 t ↔ P 0 (tw t) :=
        (across t).trans (wrap t (by simp [H,h,h']))
      have link : P 0 x ↔ P 0 (u x) :=
        (across x).trans ((ver 1 (by decide) x (by simp [V])).trans (across _).symm)
      have row := switch_connected tw u ot x (P 0) along link
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 x := by
        interval_cases r
        · exact row t x
        · exact (across t).symm.trans (row t x)
      exact (all i hi y).trans (all j hj z).symm
  · intro k
    cases k
    · exact ⟨u x,by simpa [V] using ne.symm⟩
    · exact ⟨x,by simp [V]⟩

end TwoHams.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

end TwoHams.Cayley
end

/- EvenConsecutive -/
section
namespace TwoHams.Cayley
open Fin.NatCast

private theorem small_move {m d : ℕ} [NeZero m] (small : m=1 ∨ m=2) (hd : d.Coprime m) :
    move (n:=m) d=move 1 := by
  apply Equiv.ext
  intro x
  change x+(d : Fin m) = x+((1 : ℕ) : Fin m)
  congr 1
  apply Fin.ext
  simp only [Fin.val_natCast]
  rcases small with rfl|rfl
  · omega
  · obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp hd
    omega

private theorem core_even_first {m r s a b : ℕ} [NeZero m] (re : Even r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m)
    (bound1 : m=1 → 4 ≤ r ∧ 3 ≤ s) (bound2 : m=2 → 3 ≤ s) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  by_cases one : m=1
  · obtain ⟨br,bs⟩ := bound1 one
    rw [small_move (Or.inl one) ua,small_move (Or.inl one) ub]
    subst m
    exact Seed1.extend re so br bs
  by_cases two : m=2
  · have bs := bound2 two
    rw [small_move (Or.inr two) ua,small_move (Or.inr two) ub]
    subst m
    exact Seed2.extend re so (by obtain ⟨i,hi⟩ := re; omega) bs
  have large : 3 ≤ m := by have := NeZero.pos m; omega
  have nz : (0 : Fin m) ≠ move b 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away : ∃ z : Fin m, z≠0 ∧ z≠move b 0 := by
    let S : Finset (Fin m) := {0,move b 0}
    have size : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {move b 0}
      simpa [S] using (show (insert (0 : Fin m) {move b 0} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨D,keep⟩ := sheet_two (move_oneOrbit ub) (move_oneOrbit ua) 0 nz
    (by simp [move,add_comm]) away
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  obtain ⟨T,old⟩ := D.more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C := T.coloring hr
  have seam (k) : ∃ p, C.swap.ca p=k := by
    obtain ⟨z,h⟩ := keep k
    exact ⟨(⟨1,by omega⟩,z),(old 1 (by decide) _).trans h⟩
  obtain ⟨U,_⟩ := (C.swap.single seam).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

theorem consecutive_hamilton_even {n : ℕ} [NeZero n] (even : Even n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have rd : r ≤ d+1 := Nat.le_of_dvd (by omega) rb
  have sd : s ≤ d := Nat.le_of_dvd pos sa
  have rsm : r*s*m=n := order.symm
  have core : Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
    have both : (Even r ∧ Odd s) ∨ (Odd r ∧ Even s) := by
      by_cases ed : Even d
      · have es : Even s := by
          exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed) (even_iff_two_dvd.mp even))
        have or' : Odd r := (show Odd (d+1) by obtain ⟨j,hj⟩ := ed; exact ⟨j,by omega⟩).of_dvd_nat rb
        exact Or.inr ⟨or',es⟩
      · have od := Nat.not_even_iff_odd.mp ed
        have ed' : Even (d+1) := by obtain ⟨j,hj⟩ := od; exact ⟨j+1,by omega⟩
        exact Or.inl ⟨even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed')
          (even_iff_two_dvd.mp even)),od.of_dvd_nat sa⟩
    have bound1 (h : m=1) : 3 ≤ r ∧ 3 ≤ s := by
      have eq : n=r*s := by simpa [h] using order
      constructor
      · by_contra! e
        have le := Nat.mul_le_mul_right s (show r≤2 by omega)
        rw [←eq] at le
        omega
      · by_contra! e
        have le := Nat.mul_le_mul_left r (show s≤2 by omega)
        rw [←eq] at le
        omega
    have bound2 (h : m=2) : 2 ≤ r ∧ 2 ≤ s := by
      constructor
      · by_contra! e
        have u : r=1 := by omega
        simp [u,h] at rsm
        omega
      · by_contra! e
        have u : s=1 := by omega
        simp [u,h] at rsm
        omega
    rcases both with ⟨er,os⟩|⟨or',es⟩
    · apply core_even_first er os hr hs ua ub
      · intro h; have := bound1 h; obtain ⟨i,hi⟩ := er; omega
      · intro h; have := bound2 h; obtain ⟨j,hj⟩ := os; omega
    · obtain ⟨C⟩ := core_even_first es or' hs hr ub ua (fun h => by
        have := bound1 h; obtain ⟨j,hj⟩ := es; omega) (fun h => by
        have := bound2 h; obtain ⟨i,hi⟩ := or'; omega)
      exact ⟨C.swap.pull flip (transpose_first hs _) (transpose_second hr _)⟩
  obtain ⟨C⟩ := core
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- EvenTails -/
section
open SimpleGraph
namespace TwoHams

def jump {n : ℕ} [NeZero n] (x y : Fin n) := min (x-y).val (y-x).val

theorem adj_iff_jump {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 (n/2)) (x y : Fin n) :
    (Circulant n S).Adj x y ↔ jump x y ∈ S := by
  change (x≠y ∧ ((x-y).val ∈ S ∨ (y-x).val ∈ S)) ↔ _
  by_cases eq : x=y
  · subst y
    simp only [jump,sub_self,Fin.val_zero,min_self,ne_eq,not_true_eq_false,false_and]
    refine ⟨False.elim,?_⟩
    intro h
    have := (Finset.mem_Icc.mp (hs h)).1
    omega
  have sum : (x-y).val + (y-x).val=n := by
    rcases lt_or_gt_of_ne eq with h|h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : x.val < y.val := h
      have := y.isLt
      omega
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : y.val < x.val := h
      have := x.isLt
      omega
  rw [and_iff_right eq]
  unfold jump
  constructor
  · rintro (h|h)
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_left (by omega)]
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_right (by omega)]
  · intro h
    rcases le_total (x-y).val (y-x).val with le|le
    · exact Or.inl (min_eq_left le ▸ h)
    · exact Or.inr (min_eq_right le ▸ h)

theorem upper_tail {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) (pos : 1 ≤ h) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  obtain ⟨m,hm⟩ := even
  have en : n=2*m := by omega
  clear hm
  subst n
  have half : 2*m/2=m := by omega
  have pair := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  let U := Finset.Icc (w+1) m
  have su : U ⊆ Finset.Icc 1 (2*m/2) := by intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  rw [half]
  by_cases evenH : Even h
  · obtain ⟨t,ht⟩ := evenH
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have sr : Finset.Icc (w+1) (w+2*t) ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y=m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half,adj_iff_jump sj,Finset.mem_singleton]
    refine ⟨J,diameterMatching_perfect ⟨m,by omega⟩,?_,?_⟩
    · intro x y h
      apply (adj_iff_jump su x y).mpr
      exact Finset.mem_Icc.mpr ⟨by have := (adj x y).mp h; omega,by have := (adj x y).mp h; omega⟩
    · have eq : Circulant (2*m) U \ J.spanningCoe = Circulant (2*m) (Finset.Icc (w+1) (w+2*t)) := by
        ext x y
        change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) ↔ _
        rw [adj_iff_jump su,adj,adj_iff_jump sr]
        simp only [U,Finset.mem_Icc]; omega
      rw [eq,show h=2*t by omega]
      exact even_interval_hams pair _ _ (by omega)
  · let top : Finset ℕ := {m-1,m}
    let A := Finset.Icc (w+1) (w+2*(h/2))
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; simp only [top,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sa : A ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k,hk⟩ := oddH
    have split (d : ℕ) : d∈U ↔ d∈A ∨ d∈top := by
      simp only [U,A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have dis (d : ℕ) : d∈A → d∉top := by
      simp only [A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y∈top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    refine ⟨J,Prism.perfect _,?_,?_⟩
    · intro x y hJ; exact (adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr (incl hJ)))
    · rw [show h=2*(h/2)+1 by omega,rep,Multiset.replicate_add,Multiset.replicate_one]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _
        (even_interval_hams pair _ _ (by omega)) (Prism.hamilton (by omega))
      · intro x y hx
        have ha := (adj_iff_jump sa x y).mp hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inl ha)),fun hJ => dis _ ha (incl hJ)⟩
      · intro x y hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr ((adj_iff_jump st _ _).mp hx.1))),hx.2⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st,adj_iff_jump sa]
          have := (split _).mp ((adj_iff_jump su _ _).mp he.1)
          have := dis (jump x y)
          tauto

end TwoHams

namespace TwoHams
open SimpleGraph

end TwoHams
end

/- EvenSquareTail -/
section
open SimpleGraph
namespace TwoHams

private theorem upper_including_zero {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  rcases Nat.eq_zero_or_pos h with rfl|hpos
  · have eq : Finset.Icc (w+1) (n/2) = {n/2} := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_singleton]; omega
    rw [eq]
    let J := diameterMatching n
    have graph : Circulant n {n/2} = J.spanningCoe := by ext; rfl
    rw [graph]
    exact ⟨J,diameterMatching_perfect even,le_rfl,by
      rw [sdiff_self]; exact ⟨0,by intro e he; simp at he,rfl⟩⟩
  · exact upper_tail even hn total hpos

theorem interval_square_tail_even {n : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (w q h : ℕ) (sum : w+4*q+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Circulant n (Finset.Icc 1 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (Finset.Icc 1 w)) (bulk n 0 q 0 h) := by
  let b := w+4*q
  let A := Circulant n (Finset.Icc 1 w)
  let B := Circulant n (Finset.Icc 1 b)
  let S := Circulant n (Finset.Icc (w+1) b)
  have left : A ≤ B := by
    intro x y hx
    change x≠y ∧ (_ ∈ Finset.Icc 1 b ∨ _ ∈ Finset.Icc 1 b)
    have sub : Finset.Icc 1 w ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right (by dsimp [b]; omega)
    exact ⟨hx.1,hx.2.imp (fun e => sub e) (fun e => sub e)⟩
  have inter : S=B \ A := by
    ext x y
    have form (i j : ℕ) (pos : 0 < i) (bound : j ≤ n/2) :
        (Circulant n (Finset.Icc i j)).Adj x y ↔ min (x-y).val (y-x).val ∈ Finset.Icc i j := by
      exact adj_iff_jump (by intro d hd; have := Finset.mem_Icc.mp hd; apply Finset.mem_Icc.mpr; omega) x y
    change (Circulant n (Finset.Icc (w+1) b)).Adj x y ↔
      ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (Finset.Icc 1 w)).Adj x y)
    rw [form _ _ (by omega) (by dsimp [b]; omega),form _ _ (by decide) (by dsimp [b]; omega),
      form _ _ (by decide) (by omega)]
    simp only [Finset.mem_Icc]; omega
  obtain ⟨J,hJ,jtail,tail⟩ := upper_including_zero even hn (w:=b) (h:=h) sum
  rw [complement_interval b (by dsimp [b]; omega)] at jtail tail
  refine ⟨J,hJ,?_,?_⟩
  · intro x y he
    exact ⟨he.ne,fun hm => (jtail hm).2 (left he)⟩
  · have sq := square_blocks (n:=n) w q (by omega)
    simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] using
      (show Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ A) (rep (q*n) 4+rep h n) by
        apply join (G:=S) (H:=Bᶜ \ J.spanningCoe) _ _ _ sq tail
        · rw [inter]; intro x y hs
          exact ⟨⟨hs.1.ne,fun hm => (jtail hm).2 hs.1⟩,hs.2⟩
        · intro x y ht
          exact ⟨⟨ht.1.1,ht.2⟩,fun ha => ht.1.2 (left ha)⟩
        · intro e he
          induction e using Sym2.ind with
          | h x y =>
            rw [inter]
            change (x≠y ∧ ¬J.Adj x y) ∧ ¬A.Adj x y at he
            change ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
            tauto)

theorem complete_prefix_even {n b w q h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+4*q+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + bulk n 0 q 0 h) := by
  let A := Circulant n (jumps w)
  let B := Circulant n (Finset.Icc 1 b)
  have sb : Finset.Icc 1 b ⊆ Finset.Icc 1 (n/2) := Finset.Icc_subset_Icc_right (by omega)
  have sub : jumps w ⊆ Finset.Icc 1 b := by
    intro d hd
    unfold jumps at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd ⊢ <;> omega
  have left : A ≤ B := by
    intro x y he
    exact (adj_iff_jump sb x y).mpr (sub ((adj_iff_jump (sub.trans sb) x y).mp he))
  have eq : Circulant n (Finset.Icc 1 b \ jumps w) = B \ A := by
    ext x y
    change _ ↔ ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (jumps w)).Adj x y)
    rw [adj_iff_jump (Finset.sdiff_subset.trans sb),adj_iff_jump sb,adj_iff_jump (sub.trans sb)]
    exact Finset.mem_sdiff
  rw [eq] at base
  obtain ⟨J,perfect,incl,tail⟩ := interval_square_tail_even even hn b q h sum
  let G := completeGraph (Fin n) \ J.spanningCoe
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base tail
  · intro x y he; exact ⟨incl he.1,he.2⟩
  · intro x y he; exact ⟨he.1,fun ha => he.2 (left ha)⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      change (G.Adj x y ∧ ¬B.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
      change G.Adj x y ∧ ¬A.Adj x y at he
      tauto

end TwoHams
end

/- EvenOddPair -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

private theorem parity_add_fin {n : ℕ} [NeZero n] (even : Even n) (x y : Fin n) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ even.two_dvd]

private def crosses {n : ℕ} (x y : Fin n) := x.val%2 ≠ y.val%2

private def signedMoves {n : ℕ} [NeZero n] (a b : Fin n) : SimpleGraph (Fin n) where
  Adj x y := crosses x y ∧ ((x.val%2=0 ∧ (y=x+a ∨ y=x+b)) ∨
                              (y.val%2=0 ∧ (x=y+a ∨ x=y+b)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem signed_cycle {n : ℕ} [NeZero n] (even : Even n) (hn : 3 ≤ n)
    (c : Fin n) (ec : c.val%2=0) : Realizes (signedMoves (c-1) (c+1)) {n} := by
  let f (x : Fin n) := if x.val%2=0 then x else x+c
  have parity (x) : (f x).val%2=x.val%2 := by
    dsimp [f]; split
    · rfl
    · rw [parity_add_fin even,Nat.add_mod,ec,Nat.add_zero,Nat.mod_mod]
  have inject : Function.Injective f := by
    intro x y e
    have par := congrArg (fun z : Fin n => z.val%2) e
    rw [parity,parity] at par
    by_cases hx : x.val%2=0 <;> simp_all [f]
  have one : Realizes (Circulant n {1}) {n} := single_ham (by omega) (by simp)
  apply relabel _ one
  refine {toEquiv:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject),map_rel_iff':=?_}
  have unit (x y : Fin n) : (Circulant n {1}).Adj x y ↔ (y=x+1 ∨ x=y+1) := by
    change (x≠y ∧ ((x-y).val∈({1} : Finset ℕ) ∨ (y-x).val∈({1} : Finset ℕ))) ↔ _
    have val : (1 : Fin n).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_singleton,←val,←Fin.ext_iff,sub_eq_iff_eq_add]
    have nz : (1 : Fin n)≠0 := by intro e; rw [e] at val; simp at val
    grind
  have opp {x y : Fin n} (h : y=x+1 ∨ x=y+1) : crosses x y := by
    have first (v : Fin n) : (v+1).val%2≠v.val%2 := by
      rw [parity_add_fin even,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
      omega
    rcases h with rfl|rfl
    · exact (first _).symm
    · exact first _
  intro x y
  rw [unit]
  change (crosses (f x) (f y) ∧ _) ↔ _
  have sym (x y : Fin n) (ex : x.val%2=0) (ey : y.val%2≠0) :
      (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ y=x+1 ∨ x=y+1 := by
    change ((f x).val%2≠(f y).val%2 ∧ (((f x).val%2=0 ∧ _) ∨ ((f y).val%2=0 ∧ _))) ↔ _
    rw [parity x,parity y]
    have ne : x.val%2≠y.val%2 := fun h => ey (h ▸ ex)
    rw [and_iff_right ne]
    simp only [ex,ey,true_and,false_and,or_false]
    simp only [f,if_pos ex,if_neg ey]
    constructor
    · rintro (h|h)
      · right
        calc x = (x+(c-1))-c+1 := by abel
             _ = y+1 := by rw [←h]; abel
      · left
        calc y = (y+c)-c := by abel
             _ = x+1 := by rw [h]; abel
    · rintro (h|h)
      · right; rw [h]; abel
      · left; rw [h]; abel
  by_cases par : crosses x y
  · by_cases hx : x.val%2=0
    · exact sym _ _ hx (by unfold crosses at par; omega)
    · have hy : y.val%2=0 := by unfold crosses at par; omega
      change (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ _
      rw [adj_comm,sym _ _ hy hx,or_comm]
  · constructor
    · intro h; exact (par (by simpa only [crosses,parity] using h.1)).elim
    · intro h; exact (par (opp h)).elim

theorem even_distance_two_odd {n d : ℕ} [NeZero n] (even : Even n) (od : Odd d)
    (pos : 0<d) (room : 2*(d+2)<n) :
    Realizes (Circulant n {d,d+2}) (rep 2 n) := by
  let k : Fin n := ((d+1 : ℕ) : Fin n)
  let a : Fin n := (d : Fin n)
  let b : Fin n := ((d+2 : ℕ) : Fin n)
  have kv : k.val=d+1 := Nat.mod_eq_of_lt (by omega)
  have av : a.val=d := Nat.mod_eq_of_lt (by omega)
  have bv : b.val=d+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨z,hz⟩ := od
  have negEven : (-k).val%2=0 := by
    have h := parity_add_fin even k (-k)
    simp only [add_neg_cancel,Fin.val_zero,Nat.zero_mod,kv] at h
    omega
  have plus := signed_cycle even (by omega) k (by rw [kv]; omega)
  have minus := signed_cycle even (by omega) (-k) negEven
  have ea : k-1=a := by dsimp [k,a]; push_cast; abel
  have eb : k+1=b := by exact (Nat.cast_succ (d+1)).symm
  rw [ea,eb] at plus
  rw [show -k-1= -b by rw [←eb]; abel,show -k+1= -a by rw [←ea]; abel] at minus
  let G := Circulant n {d,d+2}
  have adj (x y : Fin n) : G.Adj x y ↔ (y=x+a ∨ y=x+b) ∨ (x=y+a ∨ x=y+b) := by
    change (x≠y ∧ ((x-y).val∈({d,d+2} : Finset ℕ) ∨ (y-x).val∈({d,d+2} : Finset ℕ))) ↔ _
    have va (z : Fin n) : z.val=d ↔ z=a := by rw [←av,Fin.ext_iff]
    have vb (z : Fin n) : z.val=d+2 ↔ z=b := by rw [←bv,Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton,va,vb,sub_eq_iff_eq_add,add_comm a,add_comm b]
    have an : a≠0 := by intro e; rw [e] at av; simp at av; omega
    have bn : b≠0 := by intro e; rw [e] at bv; simp at bv
    by_cases e : x=y
    · subst y; simp [an,bn]
    · tauto
  have cross {x y : Fin n} (h : G.Adj x y) : crosses x y := by
    obtain ((h|h)|(h|h)) := (adj x y).mp h <;> unfold crosses <;> rw [h,parity_add_fin even] <;> omega
  have apart {x y : Fin n} (p : y=x+a ∨ y=x+b) (q : x=y+a ∨ x=y+b) : False := by
    have no (s t : Fin n) (hs : s.val=d ∨ s.val=d+2) (ht : t.val=d ∨ t.val=d+2)
        (eq : x=(x+s)+t) : False := by
      have e : s+t=0 := add_left_cancel (a:=x) (by simpa [add_assoc] using eq.symm)
      have tot := congrArg Fin.val e
      simp only [Fin.val_add,Fin.val_zero,Nat.mod_eq_of_lt (show s.val+t.val<n by omega)] at tot
      omega
    rcases p with rfl|rfl <;> rcases q with q|q <;> apply no _ _ (by tauto) (by tauto) q
  have criterion (x y : Fin n) :
      ((signedMoves a b).Adj x y ∨ (signedMoves (-b) (-a)).Adj x y) ↔ G.Adj x y := by
    rw [adj]
    change ((crosses x y ∧ _) ∨ (crosses x y ∧ _)) ↔ _
    simp only [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a:=x+a),eq_comm (a:=x+b),
      eq_comm (a:=y+a),eq_comm (a:=y+b)]
    constructor
    · tauto
    · intro h
      have c := cross ((adj x y).mpr h)
      have f : x.val%2=0 ∨ y.val%2=0 := by unfold crosses at c; omega
      tauto
  have dis (x y : Fin n) (p : (signedMoves a b).Adj x y) (q : (signedMoves (-b) (-a)).Adj x y) : False := by
    rcases p with ⟨pc,⟨ex,h⟩|⟨ey,h⟩⟩ <;> rcases q with ⟨_,⟨fx,g⟩|⟨fy,g⟩⟩
    all_goals first | exact pc (by omega) | simp only [←sub_eq_add_neg,eq_sub_iff_add_eq] at g
    all_goals apply apart h; rcases g with g|g <;> first | exact Or.inl g.symm | exact Or.inr g.symm
  have both := join (G:=signedMoves a b) (H:=signedMoves (-b) (-a)) (K:=G)
    (fun {x y} h => (criterion x y).mp (Or.inl h)) (fun {x y} h => (criterion x y).mp (Or.inr h))
    (by intro e he; induction e using Sym2.ind with | h x y =>
          exact ⟨fun q p => dis x y p q,((criterion x y).mpr he).resolve_left⟩) plus minus
  exact both

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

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

end TwoHams
end

/- EvenMixedPlans -/
section
open SimpleGraph
namespace TwoHams

def HamiltonRow.EvenValid (P : HamiltonRow) (N : ℕ) : Prop :=
  if P.b=0 then P.a.Coprime N else P.b=P.a+1 ∨ P.b=P.a+2 ∧ Odd P.a ∨
    P.a.Coprime N ∧ P.b.Coprime N

instance (P : HamiltonRow) (N : ℕ) : Decidable (P.EvenValid N) := by
  unfold HamiltonRow.EvenValid; split <;> infer_instance

theorem HamiltonRow.even_realizes {N n : ℕ} [NeZero n] (even : Even n) (order : N=0 ∨ N=n)
    (P : HamiltonRow) (ok : P.EvenValid N) (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep P.labels.length n) := by
  rcases P with ⟨a,b⟩
  have unit (x : ℕ) (h : x.Coprime N) : x.Coprime n := by
    rcases order with rfl|rfl
    · simpa using (show x=1 by simpa using h) ▸ Nat.coprime_one_left n
    · exact h
  by_cases z : b=0
  · simp [EvenValid,z] at ok
    simp [labels,z,rep] at sh ⊢
    exact single_ham (sh a (by simp)) (unit a ok)
  · simp [EvenValid,labels,z] at ok sh nd ⊢
    rcases ok with eq|⟨eq,od⟩|⟨ha,hb⟩
    · subst b
      exact Cayley.consecutive_hamilton_even even a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact even_distance_two_odd even od (sh a (by simp)).1 (sh (a+2) (by simp)).2
    · have both := coprime_hams {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

theorem MixedPlan.prefix_even {n : ℕ} [NeZero n] 
    {N w t q h : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q h)
    (hamRows : ∀ R ∈ P.hams, R.labels.Nodup → Short n R.labels.toFinset →
      Realizes (Circulant n R.labels.toFinset) (rep R.labels.length n))
    (room : 2*(w+3*t+4*q+h)<n) :
    Realizes (Circulant n (Finset.Icc 1 (w+3*t+4*q+h) \ jumps w)) (bulk n t q 0 h) := by
  obtain ⟨nt,nq,nh,tv,qv,_,nd,cov⟩ := ok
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
    hamRows nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := join_jumps sh da tri (join_jumps sbc db sq ham)
  rw [un,nh,sum_const,sum_const,nt,nq] at all
  simpa [bulk,parts,rep,add_assoc] using all

theorem MixedPlan.complete_even {n N w t q h q₀ h₀ : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (evenRows : ∀ R ∈ P.hams, R.EvenValid N) (dq : q₀ ≤ q) (dh : h₀ ≤ h)
    (total : w+3*t+4*q+h=n/2-1) (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    ExtendsCirculant n w (bulk n t q 0 h) := by
  have base := P.prefix_even order ok
    (fun r hr => r.even_realizes even order (evenRows r hr)) (by omega)
  have all := complete_prefix_even (q:=q-q₀) (h:=h-h₀) even (by omega) (by omega) room base
  simp only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] at all ⊢
  rw [show q*n=q₀*n+(q-q₀)*n by rw [←Nat.add_mul]; congr 1; omega,
    show h=h₀+(h-h₀) by omega,Multiset.replicate_add,Multiset.replicate_add]
  convert all using 1; ac_rfl

end TwoHams
end

/- EvenMixedSchedule -/
section
namespace TwoHams.EvenMixed

def Certificate (N w t q h : ℕ) := ∃ P : MixedPlan, P.Valid N w t q h ∧ ∀ R∈P.hams, R.EvenValid N

theorem Certificate.complete {n N w t q h a b : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n)
    (order : N=0 ∨ N=n) (cert : Certificate N w t a b) (qa : a ≤ q) (hb : b ≤ h)
    (total : w+3*t+4*q+h=n/2-1) (room : w+1 ≤ w+3*t+4*a+b) :
    ExtendsCirculant n w (bulk n t q 0 h) := by
  obtain ⟨P,ok,good⟩ := cert
  exact P.complete_even even hn order ok good qa hb total room

def trade (P : MixedPlan) (remove : List ℕ) (insert : List TriangleRow) (hams : List HamiltonRow) : MixedPlan :=
  ⟨(P.triangles.zipIdx.filterMap fun (r,i) => if i∈remove then none else some r) ++ insert,P.squares,hams⟩

def seed (w t : ℕ) : ℕ :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then (if w=6 then 12 else 0) else a+1+(v+3-a%4)%4

def bounded (w t : ℕ) := t < seed w t ∨ t-seed w t < 2*(w+3*seed w t+3)-1

theorem with_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2) (good : ∀ R∈P.hams, R.EvenValid 0)
    (block : TriangleBlock (w+3*s+2) m) : Certificate 0 w (s+m) 0 2 := by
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
  refine ⟨Q,⟨?_,nq,nh,?_,qv,hv,?_,?_⟩,good⟩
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

end TwoHams.EvenMixed
end

/- EvenMixedWidth7 -/
section
namespace TwoHams.EvenMixed.Width7

private def plan11 : MixedPlan :=
  ⟨[⟨8,24,32⟩, ⟨9,26,35⟩, ⟨10,28,38⟩, ⟨11,29,40⟩, ⟨12,27,39⟩, ⟨13,20,33⟩,
      ⟨14,22,36⟩, ⟨15,19,34⟩, ⟨16,21,37⟩, ⟨17,25,42⟩, ⟨18,23,41⟩],[],[⟨30,31⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify11 : Certificate 0 7 11 0 2 :=
  ⟨plan11, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan12 : MixedPlan :=
  ⟨[⟨8,27,35⟩, ⟨9,22,31⟩, ⟨10,26,36⟩, ⟨11,34,45⟩, ⟨12,25,37⟩, ⟨13,30,43⟩,
      ⟨14,28,42⟩, ⟨15,29,44⟩, ⟨16,23,39⟩, ⟨17,24,41⟩, ⟨18,20,38⟩, ⟨19,21,40⟩],[],[⟨32,33⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify12 : Certificate 0 7 12 0 2 :=
  ⟨plan12, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan13 : MixedPlan :=
  ⟨[⟨8,33,41⟩, ⟨9,26,35⟩, ⟨10,28,38⟩, ⟨11,20,31⟩, ⟨12,34,46⟩, ⟨13,32,45⟩,
      ⟨14,29,43⟩, ⟨15,27,42⟩, ⟨16,24,40⟩, ⟨17,19,36⟩, ⟨18,30,48⟩, ⟨21,23,44⟩,
      ⟨22,25,47⟩],[],[⟨37,39⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify13 : Certificate 0 7 13 0 2 :=
  ⟨plan13, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan14 : MixedPlan :=
  ⟨[⟨8,42,50⟩, ⟨9,38,47⟩, ⟨11,28,39⟩, ⟨12,31,43⟩, ⟨13,33,46⟩, ⟨15,30,45⟩, ⟨16,20,36⟩, ⟨18,26,44⟩, ⟨19,21,40⟩, ⟨22,29,51⟩, ⟨23,25,48⟩, ⟨17,32,49⟩, ⟨14,27,41⟩, ⟨10,24,34⟩],[],[⟨35,37⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify14 : Certificate 0 7 14 0 2 :=
  ⟨plan14, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan15 : MixedPlan :=
  ⟨[⟨8,40,48⟩, ⟨9,16,25⟩, ⟨10,36,46⟩, ⟨11,33,44⟩, ⟨12,35,47⟩, ⟨13,37,50⟩,
      ⟨14,29,43⟩, ⟨15,27,42⟩, ⟨17,34,51⟩, ⟨18,31,49⟩, ⟨19,26,45⟩, ⟨20,21,41⟩,
      ⟨22,32,54⟩, ⟨23,30,53⟩, ⟨24,28,52⟩],[],[⟨38,39⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify15 : Certificate 0 7 15 0 2 :=
  ⟨plan15, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan16 : MixedPlan :=
  ⟨[⟨8,24,32⟩, ⟨9,30,39⟩, ⟨10,42,52⟩, ⟨11,43,54⟩, ⟨12,44,56⟩, ⟨13,25,38⟩,
      ⟨14,31,45⟩, ⟨15,35,50⟩, ⟨16,37,53⟩, ⟨17,34,51⟩, ⟨18,29,47⟩, ⟨19,27,46⟩,
      ⟨20,28,48⟩, ⟨21,36,57⟩, ⟨22,33,55⟩, ⟨23,26,49⟩],[],[⟨40,41⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify16 : Certificate 0 7 16 0 2 :=
  ⟨plan16, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan17 : MixedPlan :=
  ⟨[⟨8,28,36⟩, ⟨9,48,57⟩, ⟨10,35,45⟩, ⟨12,46,58⟩, ⟨13,42,55⟩, ⟨14,29,43⟩, ⟨15,44,59⟩, ⟨16,34,50⟩, ⟨18,31,49⟩, ⟨19,41,60⟩, ⟨20,33,53⟩, ⟨22,32,54⟩, ⟨23,24,47⟩, ⟨25,27,52⟩, ⟨11,40,51⟩, ⟨17,21,38⟩, ⟨26,30,56⟩],[],[⟨37,39⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify17 : Certificate 0 7 17 0 2 :=
  ⟨plan17, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan18 : MixedPlan :=
  ⟨[⟨8,42,50⟩, ⟨9,40,49⟩, ⟨10,33,43⟩, ⟨11,37,48⟩, ⟨12,44,56⟩, ⟨13,45,58⟩,
      ⟨14,24,38⟩, ⟨15,47,62⟩, ⟨16,25,41⟩, ⟨17,35,52⟩, ⟨18,28,46⟩, ⟨19,36,55⟩,
      ⟨20,39,59⟩, ⟨21,32,53⟩, ⟨22,29,51⟩, ⟨23,31,54⟩, ⟨26,34,60⟩, ⟨27,30,57⟩],[],[⟨61,63⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify18 : Certificate 0 7 18 0 2 :=
  ⟨plan18, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan20 : MixedPlan :=
  ⟨[⟨8,60,68⟩, ⟨9,40,49⟩, ⟨10,59,69⟩, ⟨11,35,46⟩, ⟨12,53,65⟩, ⟨13,42,55⟩,
      ⟨14,36,50⟩, ⟨15,52,67⟩, ⟨16,31,47⟩, ⟨17,34,51⟩, ⟨18,45,63⟩, ⟨19,29,48⟩,
      ⟨20,41,61⟩, ⟨21,43,64⟩, ⟨22,44,66⟩, ⟨23,39,62⟩, ⟨24,32,56⟩, ⟨25,33,58⟩,
      ⟨26,28,54⟩, ⟨27,30,57⟩],[],[⟨37,38⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify20 : Certificate 0 7 20 0 2 :=
  ⟨plan20, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan21 : MixedPlan :=
  ⟨[⟨8,41,49⟩, ⟨9,36,45⟩, ⟨10,38,48⟩, ⟨12,56,68⟩, ⟨13,54,67⟩, ⟨14,52,66⟩, ⟨15,32,47⟩, ⟨16,30,46⟩, ⟨17,55,72⟩, ⟨19,51,70⟩, ⟨20,44,64⟩, ⟨21,29,50⟩, ⟨22,43,65⟩, ⟨23,37,60⟩, ⟨24,39,63⟩, ⟨25,34,59⟩, ⟨26,31,57⟩, ⟨27,35,62⟩, ⟨28,33,61⟩, ⟨18,40,58⟩, ⟨11,42,53⟩],[],[⟨69,71⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify21 : Certificate 0 7 21 0 2 :=
  ⟨plan21, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan22 : MixedPlan :=
  ⟨[⟨8,44,52⟩, ⟨9,38,47⟩, ⟨10,63,73⟩, ⟨11,54,65⟩, ⟨13,57,70⟩, ⟨14,55,69⟩, ⟨15,36,51⟩, ⟨16,32,48⟩, ⟨17,58,75⟩, ⟨19,53,72⟩, ⟨20,30,50⟩, ⟨21,43,64⟩, ⟨22,46,68⟩, ⟨23,33,56⟩, ⟨25,41,66⟩, ⟨26,34,60⟩, ⟨27,35,62⟩, ⟨28,39,67⟩, ⟨29,45,74⟩, ⟨31,40,71⟩, ⟨18,24,42⟩, ⟨12,37,49⟩],[],[⟨59,61⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify22 : Certificate 0 7 22 0 2 :=
  ⟨plan22, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan24 : MixedPlan :=
  ⟨[⟨8,32,40⟩, ⟨9,38,47⟩, ⟨10,44,54⟩, ⟨11,64,75⟩, ⟨12,55,67⟩, ⟨13,66,79⟩,
      ⟨14,59,73⟩, ⟨15,46,61⟩, ⟨16,65,81⟩, ⟨17,63,80⟩, ⟨18,53,71⟩, ⟨19,39,58⟩,
      ⟨20,52,72⟩, ⟨21,36,57⟩, ⟨22,34,56⟩, ⟨23,51,74⟩, ⟨24,45,69⟩, ⟨25,35,60⟩,
      ⟨26,50,76⟩, ⟨27,43,70⟩, ⟨28,49,77⟩, ⟨29,33,62⟩, ⟨30,48,78⟩, ⟨31,37,68⟩],[],[⟨41,42⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify24 : Certificate 0 7 24 0 2 :=
  ⟨plan24, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan25 : MixedPlan :=
  ⟨[⟨8,76,84⟩, ⟨10,72,82⟩, ⟨11,50,61⟩, ⟨12,44,56⟩, ⟨13,42,55⟩, ⟨14,48,62⟩, ⟨15,37,52⟩, ⟨16,59,75⟩, ⟨17,53,70⟩, ⟨18,33,51⟩, ⟨19,58,77⟩, ⟨20,60,80⟩, ⟨21,45,66⟩, ⟨22,46,68⟩, ⟨23,41,64⟩, ⟨24,57,81⟩, ⟨25,54,79⟩, ⟨26,47,73⟩, ⟨27,36,63⟩, ⟨28,43,71⟩, ⟨30,39,69⟩, ⟨32,35,67⟩, ⟨38,40,78⟩, ⟨34,49,83⟩, ⟨9,65,74⟩],[],[⟨29,31⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify25 : Certificate 0 7 25 0 2 :=
  ⟨plan25, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan26 : MixedPlan :=
  ⟨[⟨8,79,87⟩, ⟨9,50,59⟩, ⟨10,71,81⟩, ⟨11,75,86⟩, ⟨12,44,56⟩, ⟨13,36,49⟩,
      ⟨14,62,76⟩, ⟨15,54,69⟩, ⟨16,57,73⟩, ⟨17,67,84⟩, ⟨18,35,53⟩, ⟨19,61,80⟩,
      ⟨20,46,66⟩, ⟨21,47,68⟩, ⟨22,38,60⟩, ⟨23,40,63⟩, ⟨24,58,82⟩, ⟨25,45,70⟩,
      ⟨26,51,77⟩, ⟨27,37,64⟩, ⟨28,55,83⟩, ⟨29,43,72⟩, ⟨30,48,78⟩, ⟨31,34,65⟩,
      ⟨32,42,74⟩, ⟨33,52,85⟩],[],[⟨39,41⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify26 : Certificate 0 7 26 0 2 :=
  ⟨plan26, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan28 : MixedPlan :=
  ⟨[⟨8,37,45⟩, ⟨9,76,85⟩, ⟨10,54,64⟩, ⟨11,79,90⟩, ⟨12,41,53⟩, ⟨13,43,56⟩,
      ⟨14,73,87⟩, ⟨15,55,70⟩, ⟨16,59,75⟩, ⟨17,65,82⟩, ⟨18,39,57⟩, ⟨19,67,86⟩,
      ⟨20,58,78⟩, ⟨21,48,69⟩, ⟨22,49,71⟩, ⟨23,38,61⟩, ⟨24,44,68⟩, ⟨25,66,91⟩,
      ⟨26,62,88⟩, ⟨27,36,63⟩, ⟨28,46,74⟩, ⟨29,60,89⟩, ⟨30,50,80⟩, ⟨31,52,83⟩,
      ⟨32,40,72⟩, ⟨33,51,84⟩, ⟨34,47,81⟩, ⟨35,42,77⟩],[],[⟨92,93⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify28 : Certificate 0 7 28 0 2 :=
  ⟨plan28, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan29 : MixedPlan :=
  ⟨[⟨8,87,95⟩, ⟨9,53,62⟩, ⟨10,84,94⟩, ⟨11,82,93⟩, ⟨12,80,92⟩, ⟨14,50,64⟩, ⟨15,51,66⟩, ⟨16,54,70⟩, ⟨17,68,85⟩, ⟨18,39,57⟩, ⟨19,48,67⟩, ⟨20,71,91⟩, ⟨21,55,76⟩, ⟨22,56,78⟩, ⟨23,37,60⟩, ⟨24,72,96⟩, ⟨25,61,86⟩, ⟨26,43,69⟩, ⟨28,46,74⟩, ⟨29,59,88⟩, ⟨30,47,77⟩, ⟨31,58,89⟩, ⟨32,41,73⟩, ⟨33,42,75⟩, ⟨34,49,83⟩, ⟨35,44,79⟩, ⟨36,45,81⟩, ⟨13,27,40⟩, ⟨38,52,90⟩],[],[⟨63,65⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify29 : Certificate 0 7 29 0 2 :=
  ⟨plan29, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan30 : MixedPlan :=
  ⟨[⟨8,53,61⟩, ⟨9,89,98⟩, ⟨10,87,97⟩, ⟨11,85,96⟩, ⟨12,83,95⟩, ⟨13,81,94⟩,
      ⟨14,79,93⟩, ⟨15,52,67⟩, ⟨16,74,90⟩, ⟨17,71,88⟩, ⟨18,46,64⟩, ⟨19,44,63⟩,
      ⟨20,49,69⟩, ⟨21,55,76⟩, ⟨22,38,60⟩, ⟨23,42,65⟩, ⟨24,54,78⟩, ⟨25,48,73⟩,
      ⟨26,51,77⟩, ⟨27,43,70⟩, ⟨28,40,68⟩, ⟨29,62,91⟩, ⟨30,56,86⟩, ⟨31,41,72⟩,
      ⟨32,50,82⟩, ⟨33,66,99⟩, ⟨34,58,92⟩, ⟨35,45,80⟩, ⟨36,39,75⟩, ⟨37,47,84⟩],[],[⟨57,59⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify30 : Certificate 0 7 30 0 2 :=
  ⟨plan30, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan32 : MixedPlan :=
  ⟨[⟨8,41,49⟩, ⟨9,87,96⟩, ⟨10,47,57⟩, ⟨11,88,99⟩, ⟨12,67,79⟩, ⟨13,90,103⟩,
      ⟨14,40,54⟩, ⟨15,89,104⟩, ⟨16,62,78⟩, ⟨17,46,63⟩, ⟨18,83,101⟩, ⟨19,66,85⟩,
      ⟨20,75,95⟩, ⟨21,56,77⟩, ⟨22,51,73⟩, ⟨23,42,65⟩, ⟨24,81,105⟩, ⟨25,45,70⟩,
      ⟨26,74,100⟩, ⟨27,64,91⟩, ⟨28,44,72⟩, ⟨29,53,82⟩, ⟨30,50,80⟩, ⟨31,71,102⟩,
      ⟨32,61,93⟩, ⟨33,43,76⟩, ⟨34,52,86⟩, ⟨35,59,94⟩, ⟨36,48,84⟩, ⟨37,55,92⟩,
      ⟨38,60,98⟩, ⟨39,58,97⟩],[],[⟨68,69⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify32 : Certificate 0 7 32 0 2 :=
  ⟨plan32, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan33 : MixedPlan :=
  ⟨[⟨8,59,67⟩, ⟨9,55,64⟩, ⟨10,43,53⟩, ⟨11,94,105⟩, ⟨12,92,104⟩, ⟨13,90,103⟩,
      ⟨14,88,102⟩, ⟨15,86,101⟩, ⟨16,61,77⟩, ⟨17,51,68⟩, ⟨18,82,100⟩, ⟨19,50,69⟩,
      ⟨20,58,78⟩, ⟨21,66,87⟩, ⟨22,41,63⟩, ⟨23,73,96⟩, ⟨24,65,89⟩, ⟨25,49,74⟩,
      ⟨26,44,70⟩, ⟨27,54,81⟩, ⟨28,80,108⟩, ⟨29,42,71⟩, ⟨30,46,76⟩, ⟨31,48,79⟩,
      ⟨32,75,107⟩, ⟨33,52,85⟩, ⟨34,72,106⟩, ⟨35,56,91⟩, ⟨36,47,83⟩, ⟨37,62,99⟩,
      ⟨38,60,98⟩, ⟨39,45,84⟩, ⟨40,57,97⟩],[],[⟨93,95⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify33 : Certificate 0 7 33 0 2 :=
  ⟨plan33, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan34 : MixedPlan :=
  ⟨[⟨8,101,109⟩, ⟨9,99,108⟩, ⟨10,61,71⟩, ⟨11,57,68⟩, ⟨12,95,107⟩, ⟨13,93,106⟩,
      ⟨14,91,105⟩, ⟨15,89,104⟩, ⟨16,58,74⟩, ⟨17,66,83⟩, ⟨18,55,73⟩, ⟨19,50,69⟩,
      ⟨20,90,110⟩, ⟨21,56,77⟩, ⟨22,53,75⟩, ⟨23,88,111⟩, ⟨24,46,70⟩, ⟨25,72,97⟩,
      ⟨26,60,86⟩, ⟨27,76,103⟩, ⟨28,52,80⟩, ⟨29,65,94⟩, ⟨30,62,92⟩, ⟨31,67,98⟩,
      ⟨32,64,96⟩, ⟨33,54,87⟩, ⟨34,44,78⟩, ⟨35,47,82⟩, ⟨36,48,84⟩, ⟨37,42,79⟩,
      ⟨38,43,81⟩, ⟨39,63,102⟩, ⟨40,45,85⟩, ⟨41,59,100⟩],[],[⟨49,51⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify34 : Certificate 0 7 34 0 2 :=
  ⟨plan34, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan36 : MixedPlan :=
  ⟨[⟨8,66,74⟩, ⟨9,56,65⟩, ⟨10,73,83⟩, ⟨11,105,116⟩, ⟨12,51,63⟩, ⟨13,49,62⟩,
      ⟨14,97,111⟩, ⟨15,95,110⟩, ⟨16,92,108⟩, ⟨17,96,113⟩, ⟨18,91,109⟩, ⟨19,60,79⟩,
      ⟨20,94,114⟩, ⟨21,85,106⟩, ⟨22,55,77⟩, ⟨23,44,67⟩, ⟨24,54,78⟩, ⟨25,57,82⟩,
      ⟨26,50,76⟩, ⟨27,45,72⟩, ⟨28,59,87⟩, ⟨29,61,90⟩, ⟨30,69,99⟩, ⟨31,81,112⟩,
      ⟨32,68,100⟩, ⟨33,71,104⟩, ⟨34,64,98⟩, ⟨35,80,115⟩, ⟨36,53,89⟩, ⟨37,70,107⟩,
      ⟨38,46,84⟩, ⟨39,47,86⟩, ⟨40,48,88⟩, ⟨41,52,93⟩, ⟨42,75,117⟩, ⟨43,58,101⟩],[],[⟨102,103⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify36 : Certificate 0 7 36 0 2 :=
  ⟨plan36, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan37 : MixedPlan :=
  ⟨[⟨8,96,104⟩, ⟨9,101,110⟩, ⟨10,52,62⟩, ⟨12,86,98⟩, ⟨14,92,106⟩, ⟨16,95,111⟩, ⟨17,100,117⟩, ⟨18,89,107⟩, ⟨19,64,83⟩, ⟨20,47,67⟩, ⟨21,91,112⟩, ⟨22,63,85⟩, ⟨23,58,81⟩, ⟨24,84,108⟩, ⟨25,55,80⟩, ⟨26,93,119⟩, ⟨27,51,78⟩, ⟨28,45,73⟩, ⟨29,70,99⟩, ⟨30,60,90⟩, ⟨31,46,77⟩, ⟨32,65,97⟩, ⟨33,49,82⟩, ⟨34,53,87⟩, ⟨35,59,94⟩, ⟨36,69,105⟩, ⟨37,66,103⟩, ⟨38,50,88⟩, ⟨39,79,118⟩, ⟨40,75,115⟩, ⟨41,68,109⟩, ⟨42,74,116⟩, ⟨43,71,114⟩, ⟨44,76,120⟩, ⟨48,54,102⟩, ⟨11,61,72⟩, ⟨56,57,113⟩],[],[⟨13,15⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify37 : Certificate 0 7 37 0 2 :=
  ⟨plan37, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan38 : MixedPlan :=
  ⟨[⟨8,57,65⟩, ⟨9,96,105⟩, ⟨10,50,60⟩, ⟨11,103,114⟩, ⟨12,110,122⟩, ⟨13,79,92⟩,
      ⟨14,48,62⟩, ⟨15,108,123⟩, ⟨16,88,104⟩, ⟨17,54,71⟩, ⟨18,64,82⟩, ⟨19,101,120⟩,
      ⟨20,80,100⟩, ⟨21,52,73⟩, ⟨22,94,116⟩, ⟨23,89,112⟩, ⟨24,67,91⟩, ⟨25,68,93⟩,
      ⟨26,58,84⟩, ⟨27,51,78⟩, ⟨28,85,113⟩, ⟨29,61,90⟩, ⟨30,56,86⟩, ⟨31,75,106⟩,
      ⟨32,77,109⟩, ⟨33,66,99⟩, ⟨34,87,121⟩, ⟨35,46,81⟩, ⟨36,83,119⟩, ⟨37,70,107⟩,
      ⟨38,59,97⟩, ⟨39,63,102⟩, ⟨40,55,95⟩, ⟨41,76,117⟩, ⟨42,69,111⟩, ⟨43,72,115⟩,
      ⟨44,74,118⟩, ⟨45,53,98⟩],[],[⟨47,49⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify38 : Certificate 0 7 38 0 2 :=
  ⟨plan38, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan40 : MixedPlan :=
  ⟨[⟨8,121,129⟩, ⟨9,76,85⟩, ⟨10,64,74⟩, ⟨11,115,126⟩, ⟨12,72,84⟩, ⟨13,111,124⟩,
      ⟨14,109,123⟩, ⟨15,113,128⟩, ⟨16,104,120⟩, ⟨17,63,80⟩, ⟨18,98,116⟩, ⟨19,95,114⟩,
      ⟨20,62,82⟩, ⟨21,73,94⟩, ⟨22,100,122⟩, ⟨23,70,93⟩, ⟨24,54,78⟩, ⟨25,50,75⟩,
      ⟨26,51,77⟩, ⟨27,91,118⟩, ⟨28,79,107⟩, ⟨29,59,88⟩, ⟨30,67,97⟩, ⟨31,56,87⟩,
      ⟨32,57,89⟩, ⟨33,92,125⟩, ⟨34,83,117⟩, ⟨35,55,90⟩, ⟨36,65,101⟩, ⟨37,68,105⟩,
      ⟨38,81,119⟩, ⟨39,71,110⟩, ⟨40,66,106⟩, ⟨41,86,127⟩, ⟨42,60,102⟩, ⟨43,69,112⟩,
      ⟨44,52,96⟩, ⟨45,58,103⟩, ⟨46,53,99⟩, ⟨47,61,108⟩],[],[⟨48,49⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify40 : Certificate 0 7 40 0 2 :=
  ⟨plan40, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan41 : MixedPlan :=
  ⟨[⟨9,122,131⟩, ⟨10,110,120⟩, ⟨11,74,85⟩, ⟨13,73,86⟩, ⟨14,57,71⟩, ⟨15,63,78⟩, ⟨16,107,123⟩, ⟨17,64,81⟩, ⟨18,72,90⟩, ⟨19,98,117⟩, ⟨20,105,125⟩, ⟨21,109,130⟩, ⟨22,96,118⟩, ⟨23,56,79⟩, ⟨24,60,84⟩, ⟨25,58,83⟩, ⟨26,50,76⟩, ⟨27,67,94⟩, ⟨28,93,121⟩, ⟨29,97,126⟩, ⟨30,99,129⟩, ⟨31,51,82⟩, ⟨32,87,119⟩, ⟨33,95,128⟩, ⟨34,66,100⟩, ⟨35,80,115⟩, ⟨36,70,106⟩, ⟨37,54,91⟩, ⟨38,89,127⟩, ⟨39,49,88⟩, ⟨40,52,92⟩, ⟨41,75,116⟩, ⟨42,61,103⟩, ⟨43,68,111⟩, ⟨44,69,113⟩, ⟨46,62,108⟩, ⟨48,53,101⟩, ⟨12,102,114⟩, ⟨55,77,132⟩, ⟨8,104,112⟩, ⟨59,65,124⟩],[],[⟨45,47⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify41 : Certificate 0 7 41 0 2 :=
  ⟨plan41, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan42 : MixedPlan :=
  ⟨[⟨8,68,76⟩, ⟨9,125,134⟩, ⟨10,108,118⟩, ⟨11,71,82⟩, ⟨12,52,64⟩, ⟨13,117,130⟩,
      ⟨14,72,86⟩, ⟨15,113,128⟩, ⟨16,110,126⟩, ⟨17,107,124⟩, ⟨18,104,122⟩, ⟨19,66,85⟩,
      ⟨20,89,109⟩, ⟨21,112,133⟩, ⟨22,92,114⟩, ⟨23,57,80⟩, ⟨24,60,84⟩, ⟨25,63,88⟩,
      ⟨26,67,93⟩, ⟨27,94,121⟩, ⟨28,78,106⟩, ⟨29,61,90⟩, ⟨30,69,99⟩, ⟨31,50,81⟩,
      ⟨32,51,83⟩, ⟨33,62,95⟩, ⟨34,98,132⟩, ⟨35,100,135⟩, ⟨36,55,91⟩, ⟨37,79,116⟩,
      ⟨38,73,111⟩, ⟨39,58,97⟩, ⟨40,65,105⟩, ⟨41,74,115⟩, ⟨42,59,101⟩, ⟨43,53,96⟩,
      ⟨44,87,131⟩, ⟨45,75,120⟩, ⟨46,77,123⟩, ⟨47,56,103⟩, ⟨48,54,102⟩, ⟨49,70,119⟩],[],[⟨127,129⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify42 : Certificate 0 7 42 0 2 :=
  ⟨plan42, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan44 : MixedPlan :=
  ⟨[⟨8,74,82⟩, ⟨9,58,67⟩, ⟨10,71,81⟩, ⟨11,59,70⟩, ⟨12,118,130⟩, ⟨13,120,133⟩,
      ⟨14,117,131⟩, ⟨15,64,79⟩, ⟨16,53,69⟩, ⟨17,55,72⟩, ⟨18,104,122⟩, ⟨19,76,95⟩,
      ⟨20,66,86⟩, ⟨21,54,75⟩, ⟨22,106,128⟩, ⟨23,93,116⟩, ⟨24,113,137⟩, ⟨25,114,139⟩,
      ⟨26,101,127⟩, ⟨27,62,89⟩, ⟨28,107,135⟩, ⟨29,112,141⟩, ⟨30,91,121⟩, ⟨31,105,136⟩,
      ⟨32,92,124⟩, ⟨33,63,96⟩, ⟨34,60,94⟩, ⟨35,90,125⟩, ⟨36,83,119⟩, ⟨37,73,110⟩,
      ⟨38,77,115⟩, ⟨39,84,123⟩, ⟨40,57,97⟩, ⟨41,99,140⟩, ⟨42,56,98⟩, ⟨43,68,111⟩,
      ⟨44,65,109⟩, ⟨45,87,132⟩, ⟨46,80,126⟩, ⟨47,61,108⟩, ⟨48,52,100⟩, ⟨49,85,134⟩,
      ⟨50,88,138⟩, ⟨51,78,129⟩],[],[⟨102,103⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify44 : Certificate 0 7 44 0 2 :=
  ⟨plan44, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan45 : MixedPlan :=
  ⟨[⟨8,129,137⟩, ⟨9,127,136⟩, ⟨10,131,141⟩, ⟨11,128,139⟩, ⟨12,58,70⟩, ⟨13,111,124⟩, ⟨14,96,110⟩, ⟨15,62,77⟩, ⟨16,117,133⟩, ⟨17,98,115⟩, ⟨18,85,103⟩, ⟨19,64,83⟩, ⟨20,72,92⟩, ⟨21,57,78⟩, ⟨22,65,87⟩, ⟨23,56,79⟩, ⟨25,81,106⟩, ⟨26,71,97⟩, ⟨27,53,80⟩, ⟨28,88,116⟩, ⟨29,109,138⟩, ⟨30,91,121⟩, ⟨31,68,99⟩, ⟨32,82,114⟩, ⟨33,107,140⟩, ⟨34,61,95⟩, ⟨35,100,135⟩, ⟨36,86,122⟩, ⟨37,89,126⟩, ⟨38,104,142⟩, ⟨39,54,93⟩, ⟨40,90,130⟩, ⟨41,102,143⟩, ⟨42,63,105⟩, ⟨43,69,112⟩, ⟨44,76,120⟩, ⟨45,73,118⟩, ⟨46,55,101⟩, ⟨47,66,113⟩, ⟨49,59,108⟩, ⟨50,94,144⟩, ⟨52,67,119⟩, ⟨48,84,132⟩, ⟨24,51,75⟩, ⟨60,74,134⟩],[],[⟨123,125⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify45 : Certificate 0 7 45 0 2 :=
  ⟨plan45, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan46 : MixedPlan :=
  ⟨[⟨8,115,123⟩, ⟨9,68,77⟩, ⟨10,135,145⟩, ⟨11,72,83⟩, ⟨12,57,69⟩, ⟨13,108,121⟩,
      ⟨14,61,75⟩, ⟨15,125,140⟩, ⟨16,122,138⟩, ⟨17,119,136⟩, ⟨18,67,85⟩, ⟨19,113,132⟩,
      ⟨20,64,84⟩, ⟨21,107,128⟩, ⟨22,74,96⟩, ⟨23,101,124⟩, ⟨24,55,79⟩, ⟨25,93,118⟩,
      ⟨26,66,92⟩, ⟨27,116,143⟩, ⟨28,98,126⟩, ⟨29,70,99⟩, ⟨30,82,112⟩, ⟨31,60,91⟩,
      ⟨32,54,86⟩, ⟨33,114,147⟩, ⟨34,97,131⟩, ⟨35,106,141⟩, ⟨36,110,146⟩, ⟨37,100,137⟩,
      ⟨38,95,133⟩, ⟨39,78,117⟩, ⟨40,65,105⟩, ⟨41,62,103⟩, ⟨42,87,129⟩, ⟨43,59,102⟩,
      ⟨44,76,120⟩, ⟨45,89,134⟩, ⟨46,63,109⟩, ⟨47,80,127⟩, ⟨48,56,104⟩, ⟨49,81,130⟩,
      ⟨50,94,144⟩, ⟨51,88,139⟩, ⟨52,90,142⟩, ⟨53,58,111⟩],[],[⟨71,73⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify46 : Certificate 0 7 46 0 2 :=
  ⟨plan46, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan48 : MixedPlan :=
  ⟨[⟨8,64,72⟩, ⟨9,114,123⟩, ⟨10,140,150⟩, ⟨11,128,139⟩, ⟨12,135,147⟩, ⟨13,77,90⟩,
      ⟨14,73,87⟩, ⟨15,133,148⟩, ⟨16,59,75⟩, ⟨17,125,142⟩, ⟨18,62,80⟩, ⟨19,119,138⟩,
      ⟨20,98,118⟩, ⟨21,78,99⟩, ⟨22,110,132⟩, ⟨23,63,86⟩, ⟨24,57,81⟩, ⟨25,66,91⟩,
      ⟨26,104,130⟩, ⟨27,102,129⟩, ⟨28,65,93⟩, ⟨29,112,141⟩, ⟨30,92,122⟩, ⟨31,76,107⟩,
      ⟨32,89,121⟩, ⟨33,101,134⟩, ⟨34,61,95⟩, ⟨35,74,109⟩, ⟨36,113,149⟩, ⟨37,100,137⟩,
      ⟨38,58,96⟩, ⟨39,106,145⟩, ⟨40,84,124⟩, ⟨41,105,146⟩, ⟨42,69,111⟩, ⟨43,60,103⟩,
      ⟨44,71,115⟩, ⟨45,82,127⟩, ⟨46,70,116⟩, ⟨47,79,126⟩, ⟨48,83,131⟩, ⟨49,68,117⟩,
      ⟨50,94,144⟩, ⟨51,85,136⟩, ⟨52,56,108⟩, ⟨53,67,120⟩, ⟨54,97,151⟩, ⟨55,88,143⟩],[],[⟨152,153⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify48 : Certificate 0 7 48 0 2 :=
  ⟨plan48, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan49 : MixedPlan :=
  ⟨[⟨8,148,156⟩, ⟨9,59,68⟩, ⟨10,134,144⟩, ⟨11,62,73⟩, ⟨12,60,72⟩, ⟨13,127,140⟩, ⟨14,94,108⟩, ⟨15,77,92⟩, ⟨16,67,83⟩, ⟨17,132,149⟩, ⟨18,61,79⟩, ⟨19,114,133⟩, ⟨20,125,145⟩, ⟨21,110,131⟩, ⟨22,66,88⟩, ⟨23,75,98⟩, ⟨24,112,136⟩, ⟨25,130,155⟩, ⟨26,63,89⟩, ⟨27,93,120⟩, ⟨28,122,150⟩, ⟨30,96,126⟩, ⟨31,64,95⟩, ⟨33,70,103⟩, ⟨34,57,91⟩, ⟨35,76,111⟩, ⟨36,87,123⟩, ⟨37,117,154⟩, ⟨38,104,142⟩, ⟨39,100,139⟩, ⟨40,69,109⟩, ⟨41,65,106⟩, ⟨42,99,141⟩, ⟨43,78,121⟩, ⟨44,80,124⟩, ⟨45,101,146⟩, ⟨46,82,128⟩, ⟨47,105,152⟩, ⟨48,71,119⟩, ⟨49,58,107⟩, ⟨50,85,135⟩, ⟨51,102,153⟩, ⟨52,86,138⟩, ⟨53,90,143⟩, ⟨54,97,151⟩, ⟨55,74,129⟩, ⟨56,81,137⟩, ⟨29,118,147⟩, ⟨32,84,116⟩],[],[⟨113,115⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify49 : Certificate 0 7 49 0 2 :=
  ⟨plan49, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan50 : MixedPlan :=
  ⟨[⟨8,60,68⟩, ⟨9,70,79⟩, ⟨10,108,118⟩, ⟨11,137,148⟩, ⟨12,64,76⟩, ⟨13,59,72⟩,
      ⟨14,93,107⟩, ⟨15,84,99⟩, ⟨16,78,94⟩, ⟨17,75,92⟩, ⟨18,67,85⟩, ⟨19,86,105⟩,
      ⟨20,122,142⟩, ⟨21,61,82⟩, ⟨22,116,138⟩, ⟨23,113,136⟩, ⟨24,111,135⟩, ⟨25,65,90⟩,
      ⟨26,128,154⟩, ⟨27,131,158⟩, ⟨28,81,109⟩, ⟨29,126,155⟩, ⟨30,66,96⟩, ⟨31,115,146⟩,
      ⟨32,124,156⟩, ⟨33,58,91⟩, ⟨34,125,159⟩, ⟨35,104,139⟩, ⟨36,114,150⟩, ⟨37,103,140⟩,
      ⟨38,95,133⟩, ⟨39,71,110⟩, ⟨40,112,152⟩, ⟨41,89,130⟩, ⟨42,87,129⟩, ⟨43,102,145⟩,
      ⟨44,97,141⟩, ⟨45,98,143⟩, ⟨46,77,123⟩, ⟨47,100,147⟩, ⟨48,73,121⟩, ⟨49,83,132⟩,
      ⟨50,69,119⟩, ⟨51,106,157⟩, ⟨52,101,153⟩, ⟨53,74,127⟩, ⟨54,80,134⟩, ⟨55,62,117⟩,
      ⟨56,88,144⟩, ⟨57,63,120⟩],[],[⟨149,151⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify50 : Certificate 0 7 50 0 2 :=
  ⟨plan50, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan52 : MixedPlan :=
  ⟨[⟨8,80,88⟩, ⟨9,94,103⟩, ⟨10,151,161⟩, ⟨11,97,108⟩, ⟨12,72,84⟩, ⟨13,147,160⟩,
      ⟨14,145,159⟩, ⟨15,143,158⟩, ⟨16,140,156⟩, ⟨17,137,154⟩, ⟨18,134,152⟩, ⟨19,131,150⟩,
      ⟨20,128,148⟩, ⟨21,125,146⟩, ⟨22,122,144⟩, ⟨23,119,142⟩, ⟨24,117,141⟩, ⟨25,61,86⟩,
      ⟨26,69,95⟩, ⟨27,74,101⟩, ⟨28,87,115⟩, ⟨29,75,104⟩, ⟨30,77,107⟩, ⟨31,118,149⟩,
      ⟨32,130,162⟩, ⟨33,93,126⟩, ⟨34,64,98⟩, ⟨35,70,105⟩, ⟨36,60,96⟩, ⟨37,92,129⟩,
      ⟨38,127,165⟩, ⟨39,63,102⟩, ⟨40,66,106⟩, ⟨41,112,153⟩, ⟨42,78,120⟩, ⟨43,73,116⟩,
      ⟨44,67,111⟩, ⟨45,76,121⟩, ⟨46,89,135⟩, ⟨47,62,109⟩, ⟨48,85,133⟩, ⟨49,65,114⟩,
      ⟨50,113,163⟩, ⟨51,81,132⟩, ⟨52,71,123⟩, ⟨53,83,136⟩, ⟨54,110,164⟩, ⟨55,100,155⟩,
      ⟨56,68,124⟩, ⟨57,82,139⟩, ⟨58,99,157⟩, ⟨59,79,138⟩],[],[⟨90,91⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify52 : Certificate 0 7 52 0 2 :=
  ⟨plan52, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan53 : MixedPlan :=
  ⟨[⟨8,64,72⟩, ⟨9,133,142⟩, ⟨10,150,160⟩, ⟨11,66,77⟩, ⟨12,69,81⟩, ⟨13,87,100⟩,
      ⟨14,149,163⟩, ⟨15,84,99⟩, ⟨16,130,146⟩, ⟨17,138,155⟩, ⟨18,134,152⟩, ⟨19,132,151⟩,
      ⟨20,82,102⟩, ⟨21,71,92⟩, ⟨22,131,153⟩, ⟨23,62,85⟩, ⟨24,80,104⟩, ⟨25,86,111⟩,
      ⟨26,89,115⟩, ⟨27,61,88⟩, ⟨28,68,96⟩, ⟨29,119,148⟩, ⟨30,110,140⟩, ⟨31,136,167⟩,
      ⟨32,63,95⟩, ⟨33,114,147⟩, ⟨34,122,156⟩, ⟨35,91,126⟩, ⟨36,103,139⟩, ⟨37,107,144⟩,
      ⟨38,90,128⟩, ⟨39,118,157⟩, ⟨40,105,145⟩, ⟨41,83,124⟩, ⟨42,93,135⟩, ⟨43,78,121⟩,
      ⟨44,76,120⟩, ⟨45,98,143⟩, ⟨46,116,162⟩, ⟨47,94,141⟩, ⟨48,75,123⟩, ⟨49,117,166⟩,
      ⟨50,108,158⟩, ⟨51,74,125⟩, ⟨52,113,165⟩, ⟨53,106,159⟩, ⟨54,73,127⟩, ⟨55,109,164⟩,
      ⟨56,112,168⟩, ⟨57,97,154⟩, ⟨58,79,137⟩, ⟨59,70,129⟩, ⟨60,101,161⟩],[],[⟨65,67⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify53 : Certificate 0 7 53 0 2 :=
  ⟨plan53, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan54 : MixedPlan :=
  ⟨[⟨8,73,81⟩, ⟨9,156,165⟩, ⟨10,154,164⟩, ⟨11,66,77⟩, ⟨12,106,118⟩, ⟨13,140,153⟩, ⟨14,68,82⟩, ⟨15,135,150⟩, ⟨16,130,146⟩, ⟨17,104,121⟩, ⟨18,141,159⟩, ⟨19,72,91⟩, ⟨20,151,171⟩, ⟨21,64,85⟩, ⟨22,125,147⟩, ⟨23,71,94⟩, ⟨24,120,144⟩, ⟨25,75,100⟩, ⟨26,70,96⟩, ⟨27,111,138⟩, ⟨28,74,102⟩, ⟨29,110,139⟩, ⟨30,67,97⟩, ⟨31,124,155⟩, ⟨32,126,158⟩, ⟨33,116,149⟩, ⟨34,78,112⟩, ⟨35,127,162⟩, ⟨36,83,119⟩, ⟨37,62,99⟩, ⟨38,105,143⟩, ⟨39,69,108⟩, ⟨40,89,129⟩, ⟨41,87,128⟩, ⟨42,80,122⟩, ⟨43,90,133⟩, ⟨44,101,145⟩, ⟨45,86,131⟩, ⟨46,123,169⟩, ⟨47,95,142⟩, ⟨48,88,136⟩, ⟨50,84,134⟩, ⟨51,109,160⟩, ⟨52,115,167⟩, ⟨53,79,132⟩, ⟨55,93,148⟩, ⟨56,107,163⟩, ⟨57,113,170⟩, ⟨58,103,161⟩, ⟨59,98,157⟩, ⟨60,92,152⟩, ⟨61,76,137⟩, ⟨49,117,166⟩, ⟨54,114,168⟩],[],[⟨63,65⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify54 : Certificate 0 7 54 0 2 :=
  ⟨plan54, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan56 : MixedPlan :=
  ⟨[⟨8,78,86⟩, ⟨9,167,176⟩, ⟨10,80,90⟩, ⟨11,92,103⟩, ⟨12,81,93⟩, ⟨13,82,95⟩,
      ⟨14,129,143⟩, ⟨15,157,172⟩, ⟨16,152,168⟩, ⟨17,149,166⟩, ⟨18,146,164⟩, ⟨19,83,102⟩,
      ⟨20,140,160⟩, ⟨21,150,171⟩, ⟨22,155,177⟩, ⟨23,139,162⟩, ⟨24,67,91⟩, ⟨25,64,89⟩,
      ⟨26,84,110⟩, ⟨27,132,159⟩, ⟨28,119,147⟩, ⟨29,87,116⟩, ⟨30,105,135⟩, ⟨31,106,137⟩,
      ⟨32,99,131⟩, ⟨33,142,175⟩, ⟨34,96,130⟩, ⟨35,126,161⟩, ⟨36,73,109⟩, ⟨37,75,112⟩,
      ⟨38,98,136⟩, ⟨39,76,115⟩, ⟨40,101,141⟩, ⟨41,97,138⟩, ⟨42,111,153⟩, ⟨43,113,156⟩,
      ⟨44,114,158⟩, ⟨45,79,124⟩, ⟨46,117,163⟩, ⟨47,104,151⟩, ⟨48,122,170⟩, ⟨49,71,120⟩,
      ⟨50,94,144⟩, ⟨51,70,121⟩, ⟨52,66,118⟩, ⟨53,72,125⟩, ⟨54,100,154⟩, ⟨55,68,123⟩,
      ⟨56,77,133⟩, ⟨57,88,145⟩, ⟨58,107,165⟩, ⟨59,69,128⟩, ⟨60,74,134⟩, ⟨61,108,169⟩,
      ⟨62,65,127⟩, ⟨63,85,148⟩],[],[⟨173,174⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify56 : Certificate 0 7 56 0 2 :=
  ⟨plan56, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan57 : MixedPlan :=
  ⟨[⟨8,129,137⟩, ⟨9,155,164⟩, ⟨10,168,178⟩, ⟨11,93,104⟩, ⟨12,70,82⟩, ⟨13,162,175⟩,
      ⟨14,160,174⟩, ⟨15,158,173⟩, ⟨16,115,131⟩, ⟨17,74,91⟩, ⟨18,112,130⟩, ⟨19,135,154⟩,
      ⟨20,106,126⟩, ⟨21,159,180⟩, ⟨22,141,163⟩, ⟨23,147,170⟩, ⟨24,68,92⟩, ⟨25,142,167⟩,
      ⟨26,139,165⟩, ⟨27,83,110⟩, ⟨28,144,172⟩, ⟨29,76,105⟩, ⟨30,72,102⟩, ⟨31,78,109⟩,
      ⟨32,114,146⟩, ⟨33,124,157⟩, ⟨34,79,113⟩, ⟨35,66,101⟩, ⟨36,80,116⟩, ⟨37,85,122⟩,
      ⟨38,95,133⟩, ⟨39,88,127⟩, ⟨40,71,111⟩, ⟨41,67,108⟩, ⟨42,96,138⟩, ⟨43,128,171⟩,
      ⟨44,107,151⟩, ⟨45,121,166⟩, ⟨46,99,145⟩, ⟨47,103,150⟩, ⟨48,84,132⟩, ⟨49,69,118⟩,
      ⟨50,90,140⟩, ⟨51,125,176⟩, ⟨52,117,169⟩, ⟨53,81,134⟩, ⟨54,98,152⟩, ⟨55,94,149⟩,
      ⟨56,87,143⟩, ⟨57,120,177⟩, ⟨58,65,123⟩, ⟨59,97,156⟩, ⟨60,119,179⟩, ⟨61,100,161⟩,
      ⟨62,86,148⟩, ⟨63,73,136⟩, ⟨64,89,153⟩],[],[⟨75,77⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify57 : Certificate 0 7 57 0 2 :=
  ⟨plan57, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan58 : MixedPlan :=
  ⟨[⟨8,175,183⟩, ⟨9,170,179⟩, ⟨10,168,178⟩, ⟨11,147,158⟩, ⟨12,169,181⟩, ⟨13,161,174⟩,
      ⟨14,109,123⟩, ⟨15,110,125⟩, ⟨16,72,88⟩, ⟨17,155,172⟩, ⟨18,153,171⟩, ⟨19,96,115⟩,
      ⟨20,70,90⟩, ⟨21,143,164⟩, ⟨22,140,162⟩, ⟨23,137,160⟩, ⟨24,97,121⟩, ⟨25,132,157⟩,
      ⟨26,130,156⟩, ⟨27,66,93⟩, ⟨28,73,101⟩, ⟨29,71,100⟩, ⟨30,75,105⟩, ⟨31,142,173⟩,
      ⟨32,74,106⟩, ⟨33,118,151⟩, ⟨34,86,120⟩, ⟨35,68,103⟩, ⟨36,76,112⟩, ⟨37,117,154⟩,
      ⟨38,84,122⟩, ⟨39,87,126⟩, ⟨40,108,148⟩, ⟨41,124,165⟩, ⟨42,69,111⟩, ⟨43,116,159⟩,
      ⟨44,94,138⟩, ⟨45,104,149⟩, ⟨46,95,141⟩, ⟨47,98,145⟩, ⟨48,80,128⟩, ⟨49,133,182⟩,
      ⟨50,127,177⟩, ⟨51,99,150⟩, ⟨52,77,129⟩, ⟨53,113,166⟩, ⟨54,81,135⟩, ⟨55,79,134⟩,
      ⟨56,107,163⟩, ⟨57,82,139⟩, ⟨58,78,136⟩, ⟨59,85,144⟩, ⟨60,92,152⟩, ⟨61,119,180⟩,
      ⟨62,114,176⟩, ⟨63,83,146⟩, ⟨64,67,131⟩, ⟨65,102,167⟩],[],[⟨89,91⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify58 : Certificate 0 7 58 0 2 :=
  ⟨plan58, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan60 : MixedPlan :=
  ⟨[⟨8,178,186⟩, ⟨9,179,188⟩, ⟨10,166,176⟩, ⟨11,72,83⟩, ⟨12,173,185⟩, ⟨13,71,84⟩,
      ⟨14,175,189⟩, ⟨15,73,88⟩, ⟨16,171,187⟩, ⟨17,167,184⟩, ⟨18,81,99⟩, ⟨19,158,177⟩,
      ⟨20,82,102⟩, ⟨21,77,98⟩, ⟨22,133,155⟩, ⟨23,113,136⟩, ⟨24,132,156⟩, ⟨25,139,164⟩,
      ⟨26,143,169⟩, ⟨27,154,181⟩, ⟨28,78,106⟩, ⟨29,89,118⟩, ⟨30,86,116⟩, ⟨31,100,131⟩,
      ⟨32,96,128⟩, ⟨33,112,145⟩, ⟨34,149,183⟩, ⟨35,111,146⟩, ⟨36,138,174⟩, ⟨37,135,172⟩,
      ⟨38,114,152⟩, ⟨39,90,129⟩, ⟨40,80,120⟩, ⟨41,109,150⟩, ⟨42,92,134⟩, ⟨43,105,148⟩,
      ⟨44,75,119⟩, ⟨45,117,162⟩, ⟨46,107,153⟩, ⟨47,95,142⟩, ⟨48,76,124⟩, ⟨49,110,159⟩,
      ⟨50,87,137⟩, ⟨51,70,121⟩, ⟨52,108,160⟩, ⟨53,127,180⟩, ⟨54,93,147⟩, ⟨55,115,170⟩,
      ⟨56,85,141⟩, ⟨57,125,182⟩, ⟨58,68,126⟩, ⟨59,104,163⟩, ⟨60,91,151⟩, ⟨61,69,130⟩,
      ⟨62,103,165⟩, ⟨63,94,157⟩, ⟨64,97,161⟩, ⟨65,79,144⟩, ⟨66,74,140⟩, ⟨67,101,168⟩],[],[⟨122,123⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify60 : Certificate 0 7 60 0 2 :=
  ⟨plan60, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan61 : MixedPlan :=
  ⟨[⟨8,152,160⟩, ⟨9,172,181⟩, ⟨10,141,151⟩, ⟨11,74,85⟩, ⟨12,179,191⟩, ⟨13,170,183⟩,
      ⟨14,174,188⟩, ⟨15,165,180⟩, ⟨16,99,115⟩, ⟨17,87,104⟩, ⟨18,98,116⟩, ⟨19,91,110⟩,
      ⟨20,81,101⟩, ⟨21,161,182⟩, ⟨22,164,186⟩, ⟨23,90,113⟩, ⟨24,94,118⟩, ⟨25,123,148⟩,
      ⟨26,82,108⟩, ⟨27,105,132⟩, ⟨28,93,121⟩, ⟨29,139,168⟩, ⟨30,146,176⟩, ⟨31,88,119⟩,
      ⟨32,70,102⟩, ⟨33,156,189⟩, ⟨34,72,106⟩, ⟨35,124,159⟩, ⟨36,89,125⟩, ⟨37,75,112⟩,
      ⟨38,133,171⟩, ⟨39,97,136⟩, ⟨40,138,178⟩, ⟨41,117,158⟩, ⟨42,111,153⟩, ⟨43,71,114⟩,
      ⟨44,140,184⟩, ⟨45,142,187⟩, ⟨46,131,177⟩, ⟨47,145,192⟩, ⟨48,127,175⟩, ⟨49,79,128⟩,
      ⟨50,107,157⟩, ⟨51,122,173⟩, ⟨52,103,155⟩, ⟨53,73,126⟩, ⟨54,76,130⟩, ⟨55,92,147⟩,
      ⟨56,78,134⟩, ⟨57,109,166⟩, ⟨58,77,135⟩, ⟨59,95,154⟩, ⟨60,83,143⟩, ⟨61,129,190⟩,
      ⟨62,100,162⟩, ⟨63,86,149⟩, ⟨64,80,144⟩, ⟨65,120,185⟩, ⟨66,84,150⟩, ⟨67,96,163⟩,
      ⟨68,69,137⟩],[],[⟨167,169⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify61 : Certificate 0 7 61 0 2 :=
  ⟨plan61, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan62 : MixedPlan :=
  ⟨[⟨8,167,175⟩, ⟨9,185,194⟩, ⟨10,172,182⟩, ⟨11,166,177⟩, ⟨12,102,114⟩, ⟨13,165,178⟩,
      ⟨14,176,190⟩, ⟨15,109,124⟩, ⟨16,92,108⟩, ⟨17,111,128⟩, ⟨18,85,103⟩, ⟨19,161,180⟩,
      ⟨20,163,183⟩, ⟨21,168,189⟩, ⟨22,100,122⟩, ⟨23,148,171⟩, ⟨24,149,173⟩, ⟨25,144,169⟩,
      ⟨26,93,119⟩, ⟨27,83,110⟩, ⟨28,98,126⟩, ⟨29,76,105⟩, ⟨30,162,192⟩, ⟨31,155,186⟩,
      ⟨32,72,104⟩, ⟨33,112,145⟩, ⟨34,81,115⟩, ⟨35,95,130⟩, ⟨36,117,153⟩, ⟨37,106,143⟩,
      ⟨38,78,116⟩, ⟨39,152,191⟩, ⟨40,101,141⟩, ⟨41,146,187⟩, ⟨42,132,174⟩, ⟨43,99,142⟩,
      ⟨44,74,118⟩, ⟨45,94,139⟩, ⟨46,77,123⟩, ⟨47,90,137⟩, ⟨48,136,184⟩, ⟨49,80,129⟩,
      ⟨50,120,170⟩, ⟨51,113,164⟩, ⟨52,79,131⟩, ⟨53,107,160⟩, ⟨54,125,179⟩, ⟨55,133,188⟩,
      ⟨56,84,140⟩, ⟨57,70,127⟩, ⟨58,135,193⟩, ⟨59,97,156⟩, ⟨60,121,181⟩, ⟨61,134,195⟩,
      ⟨62,88,150⟩, ⟨63,96,159⟩, ⟨64,87,151⟩, ⟨65,82,147⟩, ⟨66,91,157⟩, ⟨67,71,138⟩,
      ⟨68,86,154⟩, ⟨69,89,158⟩],[],[⟨73,75⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify62 : Certificate 0 7 62 0 2 :=
  ⟨plan62, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan64 : MixedPlan :=
  ⟨[⟨8,109,117⟩, ⟨9,165,174⟩, ⟨10,86,96⟩, ⟨11,82,93⟩, ⟨12,79,91⟩, ⟨13,172,185⟩,
      ⟨14,84,98⟩, ⟨15,162,177⟩, ⟨16,159,175⟩, ⟨17,156,173⟩, ⟨18,77,95⟩, ⟨19,75,94⟩,
      ⟨20,158,178⟩, ⟨21,80,101⟩, ⟨22,85,107⟩, ⟨23,140,163⟩, ⟨24,87,111⟩, ⟨25,161,186⟩,
      ⟨26,92,118⟩, ⟨27,73,100⟩, ⟨28,78,106⟩, ⟨29,137,166⟩, ⟨30,149,179⟩, ⟨31,81,112⟩,
      ⟨32,83,115⟩, ⟨33,90,123⟩, ⟨34,136,170⟩, ⟨35,141,176⟩, ⟨36,72,108⟩, ⟨37,150,187⟩,
      ⟨38,110,148⟩, ⟨39,142,181⟩, ⟨40,114,154⟩, ⟨41,119,160⟩, ⟨42,104,146⟩, ⟨43,157,200⟩,
      ⟨44,124,168⟩, ⟨45,151,196⟩, ⟨46,74,120⟩, ⟨47,152,199⟩, ⟨48,116,164⟩, ⟨49,145,194⟩,
      ⟨50,105,155⟩, ⟨51,88,139⟩, ⟨52,132,184⟩, ⟨53,138,191⟩, ⟨54,89,143⟩, ⟨55,133,188⟩,
      ⟨56,97,153⟩, ⟨57,144,201⟩, ⟨58,122,180⟩, ⟨59,130,189⟩, ⟨60,135,195⟩, ⟨61,129,190⟩,
      ⟨62,121,183⟩, ⟨63,134,197⟩, ⟨64,128,192⟩, ⟨65,102,167⟩, ⟨66,127,193⟩, ⟨67,131,198⟩,
      ⟨68,103,171⟩, ⟨69,113,182⟩, ⟨70,99,169⟩, ⟨71,76,147⟩],[],[⟨125,126⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify64 : Certificate 0 7 64 0 2 :=
  ⟨plan64, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan65 : MixedPlan :=
  ⟨[⟨8,92,100⟩, ⟨9,171,180⟩, ⟨10,130,140⟩, ⟨11,173,184⟩, ⟨12,76,88⟩, ⟨13,85,98⟩,
      ⟨14,95,109⟩, ⟨15,134,149⟩, ⟨16,170,186⟩, ⟨17,185,202⟩, ⟨18,179,197⟩, ⟨19,158,177⟩,
      ⟨20,99,119⟩, ⟨21,169,190⟩, ⟨22,83,105⟩, ⟨23,108,131⟩, ⟨24,87,111⟩, ⟨25,174,199⟩,
      ⟨26,78,104⟩, ⟨27,154,181⟩, ⟨28,82,110⟩, ⟨29,165,194⟩, ⟨30,84,114⟩, ⟨31,136,167⟩,
      ⟨32,91,123⟩, ⟨33,139,172⟩, ⟨34,79,113⟩, ⟨35,133,168⟩, ⟨36,96,132⟩, ⟨37,159,196⟩,
      ⟨38,97,135⟩, ⟨39,89,128⟩, ⟨40,164,204⟩, ⟨41,152,193⟩, ⟨42,121,163⟩, ⟨43,81,124⟩,
      ⟨44,101,145⟩, ⟨45,147,192⟩, ⟨46,120,166⟩, ⟨47,115,162⟩, ⟨48,112,160⟩, ⟨49,107,156⟩,
      ⟨50,103,153⟩, ⟨51,127,178⟩, ⟨52,146,198⟩, ⟨53,102,155⟩, ⟨54,141,195⟩, ⟨55,148,203⟩,
      ⟨56,94,150⟩, ⟨57,118,175⟩, ⟨58,80,138⟩, ⟨59,142,201⟩, ⟨60,122,182⟩, ⟨61,126,187⟩,
      ⟨62,129,191⟩, ⟨63,137,200⟩, ⟨64,125,189⟩, ⟨65,86,151⟩, ⟨66,117,183⟩, ⟨67,90,157⟩,
      ⟨68,93,161⟩, ⟨69,74,143⟩, ⟨70,106,176⟩, ⟨71,73,144⟩, ⟨72,116,188⟩],[],[⟨75,77⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify65 : Certificate 0 7 65 0 2 :=
  ⟨plan65, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan66 : MixedPlan :=
  ⟨[⟨8,78,86⟩, ⟨9,85,94⟩, ⟨10,194,204⟩, ⟨11,188,199⟩, ⟨12,89,101⟩, ⟨13,182,195⟩,
      ⟨14,83,97⟩, ⟨15,90,105⟩, ⟨16,144,160⟩, ⟨17,139,156⟩, ⟨18,141,159⟩, ⟨19,147,166⟩,
      ⟨20,177,197⟩, ⟨21,98,119⟩, ⟨22,185,207⟩, ⟨23,175,198⟩, ⟨24,93,117⟩, ⟨25,99,124⟩,
      ⟨26,179,205⟩, ⟨27,165,192⟩, ⟨28,123,151⟩, ⟨29,106,135⟩, ⟨30,153,183⟩, ⟨31,172,203⟩,
      ⟨32,164,196⟩, ⟨33,74,107⟩, ⟨34,108,142⟩, ⟨35,87,122⟩, ⟨36,91,127⟩, ⟨37,163,200⟩,
      ⟨38,96,134⟩, ⟨39,154,193⟩, ⟨40,150,190⟩, ⟨41,120,161⟩, ⟨42,88,130⟩, ⟨43,148,191⟩,
      ⟨44,114,158⟩, ⟨45,80,125⟩, ⟨46,75,121⟩, ⟨47,131,178⟩, ⟨48,128,176⟩, ⟨49,157,206⟩,
      ⟨50,136,186⟩, ⟨51,116,167⟩, ⟨52,129,181⟩, ⟨53,118,171⟩, ⟨54,84,138⟩, ⟨55,132,187⟩,
      ⟨56,112,168⟩, ⟨57,92,149⟩, ⟨58,82,140⟩, ⟨59,143,202⟩, ⟨60,95,155⟩, ⟨61,76,137⟩,
      ⟨62,100,162⟩, ⟨63,126,189⟩, ⟨64,109,173⟩, ⟨65,104,169⟩, ⟨66,79,145⟩, ⟨67,103,170⟩,
      ⟨68,133,201⟩, ⟨69,77,146⟩, ⟨70,110,180⟩, ⟨71,81,152⟩, ⟨72,102,174⟩, ⟨73,111,184⟩],[],[⟨113,115⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify66 : Certificate 0 7 66 0 2 :=
  ⟨plan66, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan68 : MixedPlan :=
  ⟨[⟨8,112,120⟩, ⟨9,170,179⟩, ⟨10,78,88⟩, ⟨11,198,209⟩, ⟨12,83,95⟩, ⟨13,177,190⟩,
      ⟨14,96,110⟩, ⟨15,192,207⟩, ⟨16,106,122⟩, ⟨17,108,125⟩, ⟨18,182,200⟩, ⟨19,115,134⟩,
      ⟨20,184,204⟩, ⟨21,92,113⟩, ⟨22,117,139⟩, ⟨23,176,199⟩, ⟨24,165,189⟩, ⟨25,80,105⟩,
      ⟨26,148,174⟩, ⟨27,159,186⟩, ⟨28,103,131⟩, ⟨29,85,114⟩, ⟨30,150,180⟩, ⟨31,90,121⟩,
      ⟨32,155,187⟩, ⟨33,111,144⟩, ⟨34,163,197⟩, ⟨35,107,142⟩, ⟨36,172,208⟩, ⟨37,100,137⟩,
      ⟨38,98,136⟩, ⟨39,102,141⟩, ⟨40,162,202⟩, ⟨41,169,210⟩, ⟨42,143,185⟩, ⟨43,84,127⟩,
      ⟨44,152,196⟩, ⟨45,160,205⟩, ⟨46,82,128⟩, ⟨47,147,194⟩, ⟨48,76,124⟩, ⟨49,132,181⟩,
      ⟨50,161,211⟩, ⟨51,87,138⟩, ⟨52,123,175⟩, ⟨53,104,157⟩, ⟨54,149,203⟩, ⟨55,118,173⟩,
      ⟨56,135,191⟩, ⟨57,109,166⟩, ⟨58,130,188⟩, ⟨59,119,178⟩, ⟨60,86,146⟩, ⟨61,93,154⟩,
      ⟨62,133,195⟩, ⟨63,101,164⟩, ⟨64,129,193⟩, ⟨65,91,156⟩, ⟨66,140,206⟩, ⟨67,116,183⟩,
      ⟨68,77,145⟩, ⟨69,89,158⟩, ⟨70,81,151⟩, ⟨71,97,168⟩, ⟨72,99,171⟩, ⟨73,94,167⟩,
      ⟨74,79,153⟩, ⟨75,126,201⟩],[],[⟨212,213⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify68 : Certificate 0 7 68 0 2 :=
  ⟨plan68, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan69 : MixedPlan :=
  ⟨[⟨8,177,185⟩, ⟨9,96,105⟩, ⟨10,168,178⟩, ⟨11,170,181⟩, ⟨12,114,126⟩, ⟨13,128,141⟩, ⟨14,106,120⟩, ⟨15,183,198⟩, ⟨16,102,118⟩, ⟨18,186,204⟩, ⟨20,93,113⟩, ⟨21,188,209⟩, ⟨22,112,134⟩, ⟨23,184,207⟩, ⟨24,191,215⟩, ⟨25,189,214⟩, ⟨26,137,163⟩, ⟨27,179,206⟩, ⟨28,130,158⟩, ⟨29,187,216⟩, ⟨30,173,203⟩, ⟨31,91,122⟩, ⟨32,180,212⟩, ⟨33,78,111⟩, ⟨34,104,138⟩, ⟨35,88,123⟩, ⟨36,89,125⟩, ⟨37,94,131⟩, ⟨38,86,124⟩, ⟨39,97,136⟩, ⟨40,99,139⟩, ⟨41,92,133⟩, ⟨42,153,195⟩, ⟨43,103,146⟩, ⟨44,155,199⟩, ⟨45,160,205⟩, ⟨46,148,194⟩, ⟨47,143,190⟩, ⟨48,145,193⟩, ⟨49,159,208⟩, ⟨50,151,201⟩, ⟨51,116,167⟩, ⟨52,150,202⟩, ⟨53,79,132⟩, ⟨54,142,196⟩, ⟨55,117,172⟩, ⟨56,109,165⟩, ⟨57,119,176⟩, ⟨58,108,166⟩, ⟨59,115,174⟩, ⟨60,87,147⟩, ⟨61,121,182⟩, ⟨62,107,169⟩, ⟨63,101,164⟩, ⟨64,149,213⟩, ⟨65,135,200⟩, ⟨66,95,161⟩, ⟨67,77,144⟩, ⟨68,129,197⟩, ⟨69,85,154⟩, ⟨70,140,210⟩, ⟨71,81,152⟩, ⟨72,90,162⟩, ⟨73,98,171⟩, ⟨74,83,157⟩, ⟨75,100,175⟩, ⟨76,80,156⟩, ⟨82,110,192⟩, ⟨84,127,211⟩],[],[⟨17,19⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify69 : Certificate 0 7 69 0 2 :=
  ⟨plan69, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan70 : MixedPlan :=
  ⟨[⟨8,205,213⟩, ⟨9,80,89⟩, ⟨11,110,121⟩, ⟨12,122,134⟩, ⟨13,81,94⟩, ⟨14,116,130⟩, ⟨15,84,99⟩, ⟨16,203,219⟩, ⟨17,199,216⟩, ⟨18,188,206⟩, ⟨20,152,172⟩, ⟨21,82,103⟩, ⟨22,176,198⟩, ⟨24,171,195⟩, ⟨25,90,115⟩, ⟨26,166,192⟩, ⟨27,191,218⟩, ⟨28,112,140⟩, ⟨29,127,156⟩, ⟨30,93,123⟩, ⟨31,78,109⟩, ⟨32,107,139⟩, ⟨33,104,137⟩, ⟨34,146,180⟩, ⟨35,179,214⟩, ⟨36,141,177⟩, ⟨37,138,175⟩, ⟨38,136,174⟩, ⟨39,169,208⟩, ⟨40,114,154⟩, ⟨41,120,161⟩, ⟨42,168,210⟩, ⟨43,92,135⟩, ⟨44,88,132⟩, ⟨45,149,194⟩, ⟨46,105,151⟩, ⟨47,142,189⟩, ⟨48,163,211⟩, ⟨49,153,202⟩, ⟨50,95,145⟩, ⟨51,131,182⟩, ⟨52,98,150⟩, ⟨53,147,200⟩, ⟨54,113,167⟩, ⟨55,118,173⟩, ⟨56,101,157⟩, ⟨57,155,212⟩, ⟨59,119,178⟩, ⟨60,125,185⟩, ⟨61,97,158⟩, ⟨62,128,190⟩, ⟨63,102,165⟩, ⟨64,133,197⟩, ⟨65,144,209⟩, ⟨66,117,183⟩, ⟨67,126,193⟩, ⟨68,96,164⟩, ⟨69,79,148⟩, ⟨70,100,170⟩, ⟨71,91,162⟩, ⟨73,108,181⟩, ⟨74,86,160⟩, ⟨75,129,204⟩, ⟨76,111,187⟩, ⟨77,124,201⟩, ⟨23,184,207⟩, ⟨19,87,106⟩, ⟨10,186,196⟩, ⟨58,159,217⟩, ⟨72,143,215⟩],[],[⟨83,85⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify70 : Certificate 0 7 70 0 2 :=
  ⟨plan70, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem big (t : ℕ) (lo : 2*7-4<t) (range : t≤70) (bound : bounded 7 t) : Certificate 0 7 t 0 2 := by
  have cases : t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=32 ∨ t=33 ∨ t=34 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=40 ∨ t=41 ∨ t=42 ∨ t=44 ∨ t=45 ∨ t=46 ∨ t=48 ∨ t=49 ∨ t=50 ∨ t=52 ∨ t=53 ∨ t=54 ∨ t=56 ∨ t=57 ∨ t=58 ∨ t=60 ∨ t=61 ∨ t=62 ∨ t=64 ∨ t=65 ∨ t=66 ∨ t=68 ∨ t=69 ∨ t=70 := by
    simp only [bounded,seed] at bound
    split_ifs at bound <;> omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certify11
  · exact certify12
  · exact certify13
  · exact certify14
  · exact certify15
  · exact certify16
  · exact certify17
  · exact certify18
  · exact certify20
  · exact certify21
  · exact certify22
  · exact certify24
  · exact certify25
  · exact certify26
  · exact certify28
  · exact certify29
  · exact certify30
  · exact certify32
  · exact certify33
  · exact certify34
  · exact certify36
  · exact certify37
  · exact certify38
  · exact certify40
  · exact certify41
  · exact certify42
  · exact certify44
  · exact certify45
  · exact certify46
  · exact certify48
  · exact certify49
  · exact certify50
  · exact certify52
  · exact certify53
  · exact certify54
  · exact certify56
  · exact certify57
  · exact certify58
  · exact certify60
  · exact certify61
  · exact certify62
  · exact certify64
  · exact certify65
  · exact certify66
  · exact certify68
  · exact certify69
  · exact certify70

end TwoHams.EvenMixed.Width7
end

/- EvenMixedLarge -/
section
namespace TwoHams.EvenMixed

theorem large_certificate {w t : ℕ} (lo : 4 ≤ w) (hi : w ≤ 7) (finite : ∀ s, 2*w-4<s → (s=t ∨ s≤2*w) → bounded w s → Certificate 0 w s 0 2) (large : 2*w-4<t) :
    Certificate 0 w t 0 2 := by
  by_cases b : bounded w t
  · exact finite t large (.inl rfl) b
  let s := seed w t
  have room : s ≤ t ∧ 2*(w+3*s+3)-1 ≤ t-s := by unfold bounded at b; dsimp [s]; omega
  have p : Certificate 0 w s 0 2 := by
    by_cases z : s=0
    · have ne : w≠6 := by
        rintro rfl
        dsimp [s,seed] at z
        split_ifs at z; omega
      rw [z]
      interval_cases w
      · exact ⟨⟨[],[],[⟨5,6⟩]⟩,MixedPlan.valid_of_check (by decide),by decide⟩
      · exact ⟨⟨[],[],[⟨5,7⟩]⟩,MixedPlan.valid_of_check (by decide),by decide⟩
      · contradiction
      · exact ⟨⟨[],[],[⟨8,9⟩]⟩,MixedPlan.valid_of_check (by decide),by decide⟩
    · have low : 2*w-4<s := by dsimp [s,seed] at z ⊢; split_ifs at z ⊢ <;> omega
      have cap : s ≤ 2*w := by dsimp [s,seed]; split_ifs <;> omega
      apply finite s low (.inr cap)
      unfold bounded; omega
  have cong : (t-s)%4=(2*(w+3*s+3)-1)%4 := by
    dsimp [s,seed] at room ⊢
    split_ifs at room ⊢ <;> omega
  obtain ⟨P,ok,good⟩ := p
  have all := with_block ok good (odd_langford_triangles (by omega) room.2 cong)
  simpa only [Nat.add_sub_of_le room.1] using all

end TwoHams.EvenMixed
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2]
  intro n ev hn inst w t q h eq region hh total exc hard
  subst w
  apply EvenMixed.Certificate.complete ev hn (Or.inl rfl) _ (Nat.zero_le _) hh total (by omega)
  apply EvenMixed.large_certificate (by decide) (by decide) _ (by omega)
  intro s hs reach bd
  exact EvenMixed.Width7.big s hs (by rcases reach with rfl | cap <;> omega) bd
