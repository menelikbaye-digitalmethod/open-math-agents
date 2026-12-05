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


private def plan72 : MixedPlan :=
  ⟨[⟨8,148,156⟩, ⟨9,89,98⟩, ⟨10,207,217⟩, ⟨11,202,213⟩, ⟨12,112,124⟩, ⟨13,113,126⟩,
      ⟨14,83,97⟩, ⟨15,80,95⟩, ⟨16,209,225⟩, ⟨17,94,111⟩, ⟨18,81,99⟩, ⟨19,84,103⟩,
      ⟨20,198,218⟩, ⟨21,195,216⟩, ⟨22,100,122⟩, ⟨23,86,109⟩, ⟨24,157,181⟩, ⟨25,174,199⟩,
      ⟨26,129,155⟩, ⟨27,178,205⟩, ⟨28,141,169⟩, ⟨29,116,145⟩, ⟨30,105,135⟩, ⟨31,159,190⟩,
      ⟨32,106,138⟩, ⟨33,154,187⟩, ⟨34,152,186⟩, ⟨35,162,197⟩, ⟨36,149,185⟩, ⟨37,164,201⟩,
      ⟨38,182,220⟩, ⟨39,104,143⟩, ⟨40,118,158⟩, ⟨41,110,151⟩, ⟨42,180,222⟩, ⟨43,171,214⟩,
      ⟨44,87,131⟩, ⟨45,165,210⟩, ⟨46,82,128⟩, ⟨47,161,208⟩, ⟨48,163,211⟩, ⟨49,85,134⟩,
      ⟨50,173,223⟩, ⟨51,117,168⟩, ⟨52,127,179⟩, ⟨53,147,200⟩, ⟨54,88,142⟩, ⟨55,133,188⟩,
      ⟨56,90,146⟩, ⟨57,119,176⟩, ⟨58,136,194⟩, ⟨59,132,191⟩, ⟨60,123,183⟩, ⟨61,160,221⟩,
      ⟨62,153,215⟩, ⟨63,114,177⟩, ⟨64,125,189⟩, ⟨65,139,204⟩, ⟨66,101,167⟩, ⟨67,108,175⟩,
      ⟨68,102,170⟩, ⟨69,137,206⟩, ⟨70,96,166⟩, ⟨71,121,192⟩, ⟨72,140,212⟩, ⟨73,130,203⟩,
      ⟨74,150,224⟩, ⟨75,144,219⟩, ⟨76,120,196⟩, ⟨77,107,184⟩, ⟨78,115,193⟩, ⟨79,93,172⟩],[],[⟨91,92⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify72 : Certificate 0 7 72 0 2 :=
  ⟨plan72, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan73 : MixedPlan :=
  ⟨[⟨8,194,202⟩, ⟨9,117,126⟩, ⟨10,157,167⟩, ⟨11,95,106⟩, ⟨12,82,94⟩, ⟨13,131,144⟩, ⟨14,122,136⟩, ⟨15,208,223⟩, ⟨17,197,214⟩, ⟨18,207,225⟩, ⟨19,111,130⟩, ⟨20,191,211⟩, ⟨21,188,209⟩, ⟨22,102,124⟩, ⟨23,118,141⟩, ⟨24,114,138⟩, ⟨25,171,196⟩, ⟨26,175,201⟩, ⟨27,172,199⟩, ⟨28,170,198⟩, ⟨29,193,222⟩, ⟨30,89,119⟩, ⟨31,85,116⟩, ⟨32,160,192⟩, ⟨33,183,216⟩, ⟨34,108,142⟩, ⟨35,186,221⟩, ⟨36,177,213⟩, ⟨37,121,158⟩, ⟨38,90,128⟩, ⟨40,109,149⟩, ⟨41,107,148⟩, ⟨42,87,129⟩, ⟨43,185,228⟩, ⟨44,182,226⟩, ⟨45,92,137⟩, ⟨46,99,145⟩, ⟨47,112,159⟩, ⟨48,179,227⟩, ⟨49,155,204⟩, ⟨50,84,134⟩, ⟨51,113,164⟩, ⟨52,104,156⟩, ⟨53,97,150⟩, ⟨54,146,200⟩, ⟨55,169,224⟩, ⟨56,91,147⟩, ⟨57,133,190⟩, ⟨58,115,173⟩, ⟨59,161,220⟩, ⟨60,103,163⟩, ⟨61,123,184⟩, ⟨62,127,189⟩, ⟨63,132,195⟩, ⟨64,151,215⟩, ⟨65,88,153⟩, ⟨66,152,218⟩, ⟨67,98,165⟩, ⟨68,86,154⟩, ⟨69,143,212⟩, ⟨70,140,210⟩, ⟨71,135,206⟩, ⟨72,96,168⟩, ⟨73,93,166⟩, ⟨74,100,174⟩, ⟨75,101,176⟩, ⟨76,105,181⟩, ⟨77,110,187⟩, ⟨78,139,217⟩, ⟨80,125,205⟩, ⟨16,162,178⟩, ⟨39,180,219⟩, ⟨83,120,203⟩],[],[⟨79,81⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify73 : Certificate 0 7 73 0 2 :=
  ⟨plan73, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan74 : MixedPlan :=
  ⟨[⟨8,91,99⟩, ⟨9,115,124⟩, ⟨10,213,223⟩, ⟨11,114,125⟩, ⟨12,135,147⟩, ⟨13,217,230⟩,
      ⟨14,212,226⟩, ⟨15,92,107⟩, ⟨16,211,227⟩, ⟨17,203,220⟩, ⟨18,187,205⟩, ⟨19,136,155⟩,
      ⟨20,202,222⟩, ⟨21,148,169⟩, ⟨22,194,216⟩, ⟨23,196,219⟩, ⟨24,207,231⟩, ⟨25,204,229⟩,
      ⟨26,188,214⟩, ⟨27,174,201⟩, ⟨28,143,171⟩, ⟨29,103,132⟩, ⟨30,168,198⟩, ⟨31,197,228⟩,
      ⟨32,85,117⟩, ⟨33,160,193⟩, ⟨34,156,190⟩, ⟨35,173,208⟩, ⟨36,116,152⟩, ⟨37,144,181⟩,
      ⟨38,111,149⟩, ⟨39,95,134⟩, ⟨40,113,153⟩, ⟨41,150,191⟩, ⟨42,179,221⟩, ⟨43,163,206⟩,
      ⟨44,84,128⟩, ⟨45,122,167⟩, ⟨46,83,129⟩, ⟨47,178,225⟩, ⟨48,82,130⟩, ⟨49,88,137⟩,
      ⟨50,165,215⟩, ⟨51,90,141⟩, ⟨52,87,139⟩, ⟨53,146,199⟩, ⟨54,118,172⟩, ⟨55,104,159⟩,
      ⟨56,106,162⟩, ⟨57,120,177⟩, ⟨58,93,151⟩, ⟨59,127,186⟩, ⟨60,94,154⟩, ⟨61,131,192⟩,
      ⟨62,133,195⟩, ⟨63,126,189⟩, ⟨64,102,166⟩, ⟨65,96,161⟩, ⟨66,98,164⟩, ⟨67,142,209⟩,
      ⟨68,89,157⟩, ⟨69,101,170⟩, ⟨70,140,210⟩, ⟨71,112,183⟩, ⟨72,86,158⟩, ⟨73,109,182⟩,
      ⟨74,110,184⟩, ⟨75,105,180⟩, ⟨76,100,176⟩, ⟨77,108,185⟩, ⟨78,97,175⟩, ⟨79,145,224⟩,
      ⟨80,138,218⟩, ⟨81,119,200⟩],[],[⟨121,123⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify74 : Certificate 0 7 74 0 2 :=
  ⟨plan74, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan76 : MixedPlan :=
  ⟨[⟨8,101,109⟩, ⟨9,146,155⟩, ⟨10,225,235⟩, ⟨11,200,211⟩, ⟨12,140,152⟩, ⟨13,91,104⟩,
      ⟨14,217,231⟩, ⟨15,105,120⟩, ⟨16,212,228⟩, ⟨17,110,127⟩, ⟨18,94,112⟩, ⟨19,203,222⟩,
      ⟨20,123,143⟩, ⟨21,103,124⟩, ⟨22,194,216⟩, ⟨23,191,214⟩, ⟨24,196,220⟩, ⟨25,198,223⟩,
      ⟨26,184,210⟩, ⟨27,188,215⟩, ⟨28,179,207⟩, ⟨29,172,201⟩, ⟨30,174,204⟩, ⟨31,134,165⟩,
      ⟨32,89,121⟩, ⟨33,180,213⟩, ⟨34,148,182⟩, ⟨35,192,227⟩, ⟨36,159,195⟩, ⟨37,95,132⟩,
      ⟨38,93,131⟩, ⟨39,193,232⟩, ⟨40,86,126⟩, ⟨41,189,230⟩, ⟨42,108,150⟩, ⟨43,119,162⟩,
      ⟨44,107,151⟩, ⟨45,85,130⟩, ⟨46,178,224⟩, ⟨47,113,160⟩, ⟨48,99,147⟩, ⟨49,141,190⟩,
      ⟨50,176,226⟩, ⟨51,157,208⟩, ⟨52,135,187⟩, ⟨53,114,167⟩, ⟨54,90,144⟩, ⟨55,142,197⟩,
      ⟨56,115,171⟩, ⟨57,129,186⟩, ⟨58,98,156⟩, ⟨59,175,234⟩, ⟨60,145,205⟩, ⟨61,92,153⟩,
      ⟨62,87,149⟩, ⟨63,122,185⟩, ⟨64,106,170⟩, ⟨65,96,161⟩, ⟨66,102,168⟩, ⟨67,116,183⟩,
      ⟨68,169,237⟩, ⟨69,133,202⟩, ⟨70,111,181⟩, ⟨71,158,229⟩, ⟨72,164,236⟩, ⟨73,136,209⟩,
      ⟨74,125,199⟩, ⟨75,88,163⟩, ⟨76,97,173⟩, ⟨77,100,177⟩, ⟨78,128,206⟩, ⟨79,154,233⟩,
      ⟨80,139,219⟩, ⟨81,137,218⟩, ⟨82,84,166⟩, ⟨83,138,221⟩],[],[⟨117,118⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify76 : Certificate 0 7 76 0 2 :=
  ⟨plan76, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan77 : MixedPlan :=
  ⟨[⟨9,179,188⟩, ⟨10,218,228⟩, ⟨11,216,227⟩, ⟨12,122,134⟩, ⟨13,90,103⟩, ⟨14,220,234⟩, ⟨15,211,226⟩, ⟨16,116,132⟩, ⟨17,221,238⟩, ⟨18,87,105⟩, ⟨19,119,138⟩, ⟨20,205,225⟩, ⟨21,208,229⟩, ⟨22,106,128⟩, ⟨23,201,224⟩, ⟨24,109,133⟩, ⟨25,189,214⟩, ⟨26,187,213⟩, ⟨27,114,141⟩, ⟨28,118,146⟩, ⟨29,113,142⟩, ⟨30,177,207⟩, ⟨31,161,192⟩, ⟨32,204,236⟩, ⟨33,112,145⟩, ⟨34,185,219⟩, ⟨35,164,199⟩, ⟨36,100,136⟩, ⟨37,186,223⟩, ⟨38,101,139⟩, ⟨39,123,162⟩, ⟨40,86,126⟩, ⟨41,127,168⟩, ⟨42,193,235⟩, ⟨43,196,239⟩, ⟨44,140,184⟩, ⟨45,150,195⟩, ⟨46,137,183⟩, ⟨47,120,167⟩, ⟨48,152,200⟩, ⟨49,191,240⟩, ⟨50,148,198⟩, ⟨51,181,232⟩, ⟨52,95,147⟩, ⟨53,98,151⟩, ⟨54,102,156⟩, ⟨55,94,149⟩, ⟨56,88,144⟩, ⟨57,160,217⟩, ⟨58,157,215⟩, ⟨59,121,180⟩, ⟨60,143,203⟩, ⟨61,110,171⟩, ⟨62,111,173⟩, ⟨63,159,222⟩, ⟨64,89,153⟩, ⟨65,129,194⟩, ⟨66,124,190⟩, ⟨67,163,230⟩, ⟨68,108,176⟩, ⟨69,96,165⟩, ⟨70,104,174⟩, ⟨71,107,178⟩, ⟨73,97,170⟩, ⟨74,135,209⟩, ⟨75,131,206⟩, ⟨76,93,169⟩, ⟨77,154,231⟩, ⟨78,155,233⟩, ⟨79,158,237⟩, ⟨80,92,172⟩, ⟨81,85,166⟩, ⟨83,99,182⟩, ⟨84,91,175⟩, ⟨8,202,210⟩, ⟨72,125,197⟩, ⟨82,130,212⟩],[],[⟨115,117⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify77 : Certificate 0 7 77 0 2 :=
  ⟨plan77, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan78 : MixedPlan :=
  ⟨[⟨8,194,202⟩, ⟨9,233,242⟩, ⟨10,231,241⟩, ⟨11,88,99⟩, ⟨12,129,141⟩, ⟨13,225,238⟩,
      ⟨14,114,128⟩, ⟨15,221,236⟩, ⟨16,145,161⟩, ⟨17,215,232⟩, ⟨18,212,230⟩, ⟨19,209,228⟩,
      ⟨20,206,226⟩, ⟨21,203,224⟩, ⟨22,86,108⟩, ⟨23,107,130⟩, ⟨24,93,117⟩, ⟨25,192,217⟩,
      ⟨26,190,216⟩, ⟨27,155,182⟩, ⟨28,106,134⟩, ⟨29,103,132⟩, ⟨30,124,154⟩, ⟨31,204,235⟩,
      ⟨32,173,205⟩, ⟨33,187,220⟩, ⟨34,152,186⟩, ⟨35,112,147⟩, ⟨36,89,125⟩, ⟨37,163,200⟩,
      ⟨38,136,174⟩, ⟨39,140,179⟩, ⟨40,91,131⟩, ⟨41,97,138⟩, ⟨42,95,137⟩, ⟨43,92,135⟩,
      ⟨44,195,239⟩, ⟨45,94,139⟩, ⟨46,183,229⟩, ⟨47,164,211⟩, ⟨48,127,175⟩, ⟨49,148,197⟩,
      ⟨50,143,193⟩, ⟨51,162,213⟩, ⟨52,120,172⟩, ⟨53,146,199⟩, ⟨54,102,156⟩, ⟨55,168,223⟩,
      ⟨56,110,166⟩, ⟨57,144,201⟩, ⟨58,118,176⟩, ⟨59,122,181⟩, ⟨60,167,227⟩, ⟨61,90,151⟩,
      ⟨62,157,219⟩, ⟨63,121,184⟩, ⟨64,150,214⟩, ⟨65,153,218⟩, ⟨66,105,171⟩, ⟨67,170,237⟩,
      ⟨68,142,210⟩, ⟨69,165,234⟩, ⟨70,126,196⟩, ⟨71,98,169⟩, ⟨72,87,159⟩, ⟨73,149,222⟩,
      ⟨74,133,207⟩, ⟨75,116,191⟩, ⟨76,101,177⟩, ⟨77,111,188⟩, ⟨78,100,178⟩, ⟨79,119,198⟩,
      ⟨80,109,189⟩, ⟨81,104,185⟩, ⟨82,158,240⟩, ⟨83,160,243⟩, ⟨84,96,180⟩, ⟨85,123,208⟩],[],[⟨113,115⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify78 : Certificate 0 7 78 0 2 :=
  ⟨plan78, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan80 : MixedPlan :=
  ⟨[⟨8,206,214⟩, ⟨9,198,207⟩, ⟨10,174,184⟩, ⟨11,209,220⟩, ⟨12,224,236⟩, ⟨13,218,231⟩,
      ⟨14,229,243⟩, ⟨15,172,187⟩, ⟨16,232,248⟩, ⟨17,152,169⟩, ⟨18,132,150⟩, ⟨19,128,147⟩,
      ⟨20,225,245⟩, ⟨21,127,148⟩, ⟨22,104,126⟩, ⟨23,178,201⟩, ⟨24,96,120⟩, ⟨25,213,238⟩,
      ⟨26,105,131⟩, ⟨27,94,121⟩, ⟨28,109,137⟩, ⟨29,89,118⟩, ⟨30,113,143⟩, ⟨31,88,119⟩,
      ⟨32,103,135⟩, ⟨33,91,124⟩, ⟨34,129,163⟩, ⟨35,212,247⟩, ⟨36,210,246⟩, ⟨37,122,159⟩,
      ⟨38,101,139⟩, ⟨39,177,216⟩, ⟨40,145,185⟩, ⟨41,208,249⟩, ⟨42,202,244⟩, ⟨43,110,153⟩,
      ⟨44,92,136⟩, ⟨45,155,200⟩, ⟨46,196,242⟩, ⟨47,111,158⟩, ⟨48,191,239⟩, ⟨49,144,193⟩,
      ⟨50,99,149⟩, ⟨51,183,234⟩, ⟨52,151,203⟩, ⟨53,107,160⟩, ⟨54,181,235⟩, ⟨55,168,223⟩,
      ⟨56,115,171⟩, ⟨57,173,230⟩, ⟨58,179,237⟩, ⟨59,95,154⟩, ⟨60,162,222⟩, ⟨61,165,226⟩,
      ⟨62,102,164⟩, ⟨63,125,188⟩, ⟨64,93,157⟩, ⟨65,134,199⟩, ⟨66,175,241⟩, ⟨67,100,167⟩,
      ⟨68,114,182⟩, ⟨69,146,215⟩, ⟨70,170,240⟩, ⟨71,156,227⟩, ⟨72,161,233⟩, ⟨73,138,211⟩,
      ⟨74,130,204⟩, ⟨75,117,192⟩, ⟨76,90,166⟩, ⟨77,142,219⟩, ⟨78,98,176⟩, ⟨79,116,195⟩,
      ⟨80,106,186⟩, ⟨81,140,221⟩, ⟨82,123,205⟩, ⟨83,97,180⟩, ⟨84,133,217⟩, ⟨85,112,197⟩,
      ⟨86,108,194⟩, ⟨87,141,228⟩],[],[⟨189,190⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify80 : Certificate 0 7 80 0 2 :=
  ⟨plan80, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan81 : MixedPlan :=
  ⟨[⟨8,114,122⟩, ⟨9,241,250⟩, ⟨10,118,128⟩, ⟨11,105,116⟩, ⟨12,103,115⟩, ⟨13,180,193⟩, ⟨14,202,216⟩, ⟨15,181,196⟩, ⟨16,215,231⟩, ⟨17,235,252⟩, ⟨18,106,124⟩, ⟨20,97,117⟩, ⟨21,222,243⟩, ⟨22,195,217⟩, ⟨23,104,127⟩, ⟨24,220,244⟩, ⟨25,112,137⟩, ⟨26,173,199⟩, ⟨27,93,120⟩, ⟨28,197,225⟩, ⟨29,92,121⟩, ⟨31,190,221⟩, ⟨32,94,126⟩, ⟨33,171,204⟩, ⟨34,98,132⟩, ⟨35,90,125⟩, ⟨36,200,236⟩, ⟨37,101,138⟩, ⟨38,113,151⟩, ⟨39,102,141⟩, ⟨40,206,246⟩, ⟨41,134,175⟩, ⟨42,136,178⟩, ⟨43,100,143⟩, ⟨44,182,226⟩, ⟨45,95,140⟩, ⟨46,142,188⟩, ⟨47,139,186⟩, ⟨48,203,251⟩, ⟨49,135,184⟩, ⟨50,177,227⟩, ⟨51,183,234⟩, ⟨52,156,208⟩, ⟨53,108,161⟩, ⟨54,133,187⟩, ⟨55,174,229⟩, ⟨56,99,155⟩, ⟨57,144,201⟩, ⟨58,89,147⟩, ⟨59,110,169⟩, ⟨60,185,245⟩, ⟨61,157,218⟩, ⟨62,150,212⟩, ⟨63,91,154⟩, ⟨64,159,223⟩, ⟨65,149,214⟩, ⟨66,176,242⟩, ⟨67,96,163⟩, ⟨68,164,232⟩, ⟨69,129,198⟩, ⟨70,167,237⟩, ⟨71,148,219⟩, ⟨72,158,230⟩, ⟨73,165,238⟩, ⟨74,166,240⟩, ⟨75,153,228⟩, ⟨76,172,248⟩, ⟨77,170,247⟩, ⟨78,146,224⟩, ⟨79,131,210⟩, ⟨80,111,191⟩, ⟨81,168,249⟩, ⟨82,107,189⟩, ⟨83,130,213⟩, ⟨84,123,207⟩, ⟨85,109,194⟩, ⟨86,119,205⟩, ⟨87,152,239⟩, ⟨88,145,233⟩, ⟨19,160,179⟩, ⟨30,162,192⟩],[],[⟨209,211⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify81 : Certificate 0 7 81 0 2 :=
  ⟨plan81, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan82 : MixedPlan :=
  ⟨[⟨8,122,130⟩, ⟨9,241,250⟩, ⟨10,228,238⟩, ⟨11,121,132⟩, ⟨12,123,135⟩, ⟨13,234,247⟩, ⟨14,237,251⟩, ⟨16,230,246⟩, ⟨18,221,239⟩, ⟨19,127,146⟩, ⟨20,206,226⟩, ⟨21,224,245⟩, ⟨22,201,223⟩, ⟨23,111,134⟩, ⟨24,195,219⟩, ⟨25,204,229⟩, ⟨26,126,152⟩, ⟨27,225,252⟩, ⟨28,133,161⟩, ⟨29,145,174⟩, ⟨30,164,194⟩, ⟨31,218,249⟩, ⟨33,124,157⟩, ⟨34,128,162⟩, ⟨35,120,155⟩, ⟨36,177,213⟩, ⟨37,198,235⟩, ⟨38,98,136⟩, ⟨39,214,253⟩, ⟨40,91,131⟩, ⟨41,207,248⟩, ⟨42,160,202⟩, ⟨43,141,184⟩, ⟨44,171,215⟩, ⟨45,102,147⟩, ⟨46,150,196⟩, ⟨47,170,217⟩, ⟨48,106,154⟩, ⟨49,142,191⟩, ⟨50,158,208⟩, ⟨51,159,210⟩, ⟨52,188,240⟩, ⟨53,100,153⟩, ⟨54,109,163⟩, ⟨55,138,193⟩, ⟨56,95,151⟩, ⟨57,108,165⟩, ⟨58,110,168⟩, ⟨59,90,149⟩, ⟨60,96,156⟩, ⟨61,125,186⟩, ⟨62,116,178⟩, ⟨63,140,203⟩, ⟨64,103,167⟩, ⟨65,115,180⟩, ⟨66,189,255⟩, ⟨67,187,254⟩, ⟨68,117,185⟩, ⟨69,107,176⟩, ⟨70,173,243⟩, ⟨71,104,175⟩, ⟨72,139,211⟩, ⟨73,93,166⟩, ⟨74,105,179⟩, ⟨75,97,172⟩, ⟨76,144,220⟩, ⟨77,92,169⟩, ⟨78,112,190⟩, ⟨79,113,192⟩, ⟨80,129,209⟩, ⟨81,101,182⟩, ⟨82,118,200⟩, ⟨83,114,197⟩, ⟨84,99,183⟩, ⟨85,137,222⟩, ⟨86,119,205⟩, ⟨87,94,181⟩, ⟨88,148,236⟩, ⟨89,143,232⟩, ⟨15,227,242⟩, ⟨32,212,244⟩, ⟨17,199,216⟩],[],[⟨231,233⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify82 : Certificate 0 7 82 0 2 :=
  ⟨plan82, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan84 : MixedPlan :=
  ⟨[⟨8,230,238⟩, ⟨9,161,170⟩, ⟨10,239,249⟩, ⟨11,123,134⟩, ⟨12,245,257⟩, ⟨13,109,122⟩,
      ⟨14,241,255⟩, ⟨15,120,135⟩, ⟨16,141,157⟩, ⟨17,233,250⟩, ⟨18,94,112⟩, ⟨19,227,246⟩,
      ⟨20,163,183⟩, ⟨21,146,167⟩, ⟨22,220,242⟩, ⟨23,125,148⟩, ⟨24,213,237⟩, ⟨25,210,235⟩,
      ⟨26,226,252⟩, ⟨27,116,143⟩, ⟨28,203,231⟩, ⟨29,108,137⟩, ⟨30,150,180⟩, ⟨31,166,197⟩,
      ⟨32,224,256⟩, ⟨33,106,139⟩, ⟨34,188,222⟩, ⟨35,193,228⟩, ⟨36,223,259⟩, ⟨37,95,132⟩,
      ⟨38,117,155⟩, ⟨39,195,234⟩, ⟨40,104,144⟩, ⟨41,118,159⟩, ⟨42,100,142⟩, ⟨43,168,211⟩,
      ⟨44,200,244⟩, ⟨45,208,253⟩, ⟨46,171,217⟩, ⟨47,178,225⟩, ⟨48,154,202⟩, ⟨49,96,145⟩,
      ⟨50,110,160⟩, ⟨51,196,247⟩, ⟨52,113,165⟩, ⟨53,179,232⟩, ⟨54,186,240⟩, ⟨55,199,254⟩,
      ⟨56,97,153⟩, ⟨57,201,258⟩, ⟨58,93,151⟩, ⟨59,105,164⟩, ⟨60,102,162⟩, ⟨61,111,172⟩,
      ⟨62,130,192⟩, ⟨63,124,187⟩, ⟨64,121,185⟩, ⟨65,129,194⟩, ⟨66,115,181⟩, ⟨67,149,216⟩,
      ⟨68,107,175⟩, ⟨69,152,221⟩, ⟨70,128,198⟩, ⟨71,147,218⟩, ⟨72,189,261⟩, ⟨73,101,174⟩,
      ⟨74,103,177⟩, ⟨75,173,248⟩, ⟨76,133,209⟩, ⟨77,114,191⟩, ⟨78,158,236⟩, ⟨79,136,215⟩,
      ⟨80,126,206⟩, ⟨81,138,219⟩, ⟨82,169,251⟩, ⟨83,131,214⟩, ⟨84,176,260⟩, ⟨85,127,212⟩,
      ⟨86,98,184⟩, ⟨87,156,243⟩, ⟨88,119,207⟩, ⟨89,140,229⟩, ⟨90,92,182⟩, ⟨91,99,190⟩],[],[⟨204,205⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify84 : Certificate 0 7 84 0 2 :=
  ⟨plan84, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan85 : MixedPlan :=
  ⟨[⟨8,141,149⟩, ⟨9,138,147⟩, ⟨10,183,193⟩, ⟨11,250,261⟩, ⟨12,110,122⟩, ⟨13,143,156⟩, ⟨14,230,244⟩, ⟨15,196,211⟩, ⟨16,126,142⟩, ⟨17,103,120⟩, ⟨18,229,247⟩, ⟨19,224,243⟩, ⟨20,225,245⟩, ⟨21,220,241⟩, ⟨22,237,259⟩, ⟨23,228,251⟩, ⟨24,105,129⟩, ⟨25,235,260⟩, ⟨26,182,208⟩, ⟨27,219,246⟩, ⟨28,234,262⟩, ⟨29,125,154⟩, ⟨30,222,252⟩, ⟨31,209,240⟩, ⟨32,206,238⟩, ⟨33,194,227⟩, ⟨34,223,257⟩, ⟨35,117,152⟩, ⟨36,97,133⟩, ⟨37,195,232⟩, ⟨38,98,136⟩, ⟨39,145,184⟩, ⟨40,131,171⟩, ⟨41,151,192⟩, ⟨42,132,174⟩, ⟨43,107,150⟩, ⟨44,95,139⟩, ⟨45,186,231⟩, ⟨46,119,165⟩, ⟨47,108,155⟩, ⟨48,159,207⟩, ⟨49,104,153⟩, ⟨50,160,210⟩, ⟨51,213,264⟩, ⟨52,111,163⟩, ⟨53,109,162⟩, ⟨54,164,218⟩, ⟨55,144,199⟩, ⟨56,124,180⟩, ⟨57,198,255⟩, ⟨59,113,172⟩, ⟨60,157,217⟩, ⟨61,115,176⟩, ⟨62,201,263⟩, ⟨63,170,233⟩, ⟨64,94,158⟩, ⟨65,96,161⟩, ⟨66,173,239⟩, ⟨67,175,242⟩, ⟨68,168,236⟩, ⟨69,128,197⟩, ⟨70,188,258⟩, ⟨71,185,256⟩, ⟨72,106,178⟩, ⟨73,93,166⟩, ⟨74,140,214⟩, ⟨75,112,187⟩, ⟨76,177,253⟩, ⟨77,102,179⟩, ⟨78,137,215⟩, ⟨79,169,248⟩, ⟨80,123,203⟩, ⟨81,135,216⟩, ⟨82,99,181⟩, ⟨83,121,204⟩, ⟨84,118,202⟩, ⟨85,127,212⟩, ⟨86,114,200⟩, ⟨87,167,254⟩, ⟨89,116,205⟩, ⟨90,100,190⟩, ⟨91,130,221⟩, ⟨92,134,226⟩, ⟨58,88,146⟩, ⟨101,148,249⟩],[],[⟨189,191⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify85 : Certificate 0 7 85 0 2 :=
  ⟨plan85, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan86 : MixedPlan :=
  ⟨[⟨8,108,116⟩, ⟨9,258,267⟩, ⟨10,120,130⟩, ⟨11,159,170⟩, ⟨12,124,136⟩, ⟨13,132,145⟩, ⟨14,211,225⟩, ⟨15,241,256⟩, ⟨17,220,237⟩, ⟨18,103,121⟩, ⟨19,233,252⟩, ⟨20,230,250⟩, ⟨21,227,248⟩, ⟨22,224,246⟩, ⟨23,94,117⟩, ⟨24,219,243⟩, ⟨25,112,137⟩, ⟨26,105,131⟩, ⟨27,236,263⟩, ⟨28,125,153⟩, ⟨29,232,261⟩, ⟨30,141,171⟩, ⟨31,190,221⟩, ⟨32,199,231⟩, ⟨33,196,229⟩, ⟨34,194,228⟩, ⟨35,104,139⟩, ⟨36,204,240⟩, ⟨37,186,223⟩, ⟨38,147,185⟩, ⟨39,208,247⟩, ⟨40,111,151⟩, ⟨41,113,154⟩, ⟨42,119,161⟩, ⟨43,134,177⟩, ⟨44,209,253⟩, ⟨45,97,142⟩, ⟨46,188,234⟩, ⟨47,133,180⟩, ⟨48,127,175⟩, ⟨49,138,187⟩, ⟨50,155,205⟩, ⟨51,115,166⟩, ⟨52,148,200⟩, ⟨53,114,167⟩, ⟨54,128,182⟩, ⟨55,126,181⟩, ⟨56,183,239⟩, ⟨57,178,235⟩, ⟨58,158,216⟩, ⟨59,201,260⟩, ⟨60,143,203⟩, ⟨61,184,245⟩, ⟨62,95,157⟩, ⟨63,99,162⟩, ⟨64,96,160⟩, ⟨65,152,217⟩, ⟨66,156,222⟩, ⟨67,146,213⟩, ⟨68,150,218⟩, ⟨69,197,266⟩, ⟨70,144,214⟩, ⟨71,135,206⟩, ⟨72,140,212⟩, ⟨73,189,262⟩, ⟨74,164,238⟩, ⟨75,169,244⟩, ⟨76,179,255⟩, ⟨78,98,176⟩, ⟨80,118,198⟩, ⟨81,129,210⟩, ⟨82,109,191⟩, ⟨83,168,251⟩, ⟨84,123,207⟩, ⟨85,172,257⟩, ⟨86,173,259⟩, ⟨87,106,193⟩, ⟨88,107,195⟩, ⟨89,165,254⟩, ⟨90,174,264⟩, ⟨91,101,192⟩, ⟨92,110,202⟩, ⟨93,122,215⟩, ⟨100,149,249⟩, ⟨16,226,242⟩, ⟨102,163,265⟩],[],[⟨77,79⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify86 : Certificate 0 7 86 0 2 :=
  ⟨plan86, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan88 : MixedPlan :=
  ⟨[⟨8,104,112⟩, ⟨9,99,108⟩, ⟨10,111,121⟩, ⟨11,103,114⟩, ⟨12,190,202⟩, ⟨13,255,268⟩,
      ⟨14,195,209⟩, ⟨15,110,125⟩, ⟨16,253,269⟩, ⟨17,245,262⟩, ⟨18,242,260⟩, ⟨19,239,258⟩,
      ⟨20,236,256⟩, ⟨21,251,272⟩, ⟨22,230,252⟩, ⟨23,227,250⟩, ⟨24,122,146⟩, ⟨25,222,247⟩,
      ⟨26,220,246⟩, ⟨27,217,244⟩, ⟨28,151,179⟩, ⟨29,119,148⟩, ⟨30,210,240⟩, ⟨31,130,161⟩,
      ⟨32,211,243⟩, ⟨33,107,140⟩, ⟨34,200,234⟩, ⟨35,197,232⟩, ⟨36,218,254⟩, ⟨37,192,229⟩,
      ⟨38,233,271⟩, ⟨39,187,226⟩, ⟨40,156,196⟩, ⟨41,96,137⟩, ⟨42,135,177⟩, ⟨43,117,160⟩,
      ⟨44,113,157⟩, ⟨45,120,165⟩, ⟨46,118,164⟩, ⟨47,168,215⟩, ⟨48,102,150⟩, ⟨49,132,181⟩,
      ⟨50,126,176⟩, ⟨51,101,152⟩, ⟨52,141,193⟩, ⟨53,155,208⟩, ⟨54,149,203⟩, ⟨55,182,237⟩,
      ⟨56,214,270⟩, ⟨57,147,204⟩, ⟨58,183,241⟩, ⟨59,139,198⟩, ⟨60,128,188⟩, ⟨61,167,228⟩,
      ⟨62,123,185⟩, ⟨63,100,163⟩, ⟨64,159,223⟩, ⟨65,97,162⟩, ⟨66,158,224⟩, ⟨67,124,191⟩,
      ⟨68,145,213⟩, ⟨69,138,207⟩, ⟨70,131,201⟩, ⟨71,178,249⟩, ⟨72,127,199⟩, ⟨73,143,216⟩,
      ⟨74,98,172⟩, ⟨75,173,248⟩, ⟨76,136,212⟩, ⟨77,129,206⟩, ⟨78,153,231⟩, ⟨79,115,194⟩,
      ⟨80,109,189⟩, ⟨81,154,235⟩, ⟨82,184,266⟩, ⟨83,142,225⟩, ⟨84,180,264⟩, ⟨85,134,219⟩,
      ⟨86,171,257⟩, ⟨87,186,273⟩, ⟨88,133,221⟩, ⟨89,116,205⟩, ⟨90,169,259⟩, ⟨91,174,265⟩,
      ⟨92,175,267⟩, ⟨93,170,263⟩, ⟨94,144,238⟩, ⟨95,166,261⟩],[],[⟨105,106⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify88 : Certificate 0 7 88 0 2 :=
  ⟨plan88, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan89 : MixedPlan :=
  ⟨[⟨8,253,261⟩, ⟨9,217,226⟩, ⟨10,214,224⟩, ⟨11,265,276⟩, ⟨12,256,268⟩, ⟨13,238,251⟩,
      ⟨14,110,124⟩, ⟨15,186,201⟩, ⟨16,102,118⟩, ⟨17,97,114⟩, ⟨18,239,257⟩, ⟨19,132,151⟩,
      ⟨20,240,260⟩, ⟨21,237,258⟩, ⟨22,135,157⟩, ⟨23,119,142⟩, ⟨24,101,125⟩, ⟨25,242,267⟩,
      ⟨26,221,247⟩, ⟨27,139,166⟩, ⟨28,127,155⟩, ⟨29,105,134⟩, ⟨30,213,243⟩, ⟨31,241,272⟩,
      ⟨32,203,235⟩, ⟨33,98,131⟩, ⟨34,215,249⟩, ⟨35,141,176⟩, ⟨36,210,246⟩, ⟨37,108,145⟩,
      ⟨38,225,263⟩, ⟨39,120,159⟩, ⟨40,140,180⟩, ⟨41,230,271⟩, ⟨42,122,164⟩, ⟨43,126,169⟩,
      ⟨44,152,196⟩, ⟨45,99,144⟩, ⟨46,153,199⟩, ⟨47,212,259⟩, ⟨48,174,222⟩, ⟨49,113,162⟩,
      ⟨50,220,270⟩, ⟨51,137,188⟩, ⟨52,130,182⟩, ⟨53,149,202⟩, ⟨54,133,187⟩, ⟨55,178,233⟩,
      ⟨56,192,248⟩, ⟨57,147,204⟩, ⟨58,171,229⟩, ⟨59,193,252⟩, ⟨60,172,232⟩, ⟨61,205,266⟩,
      ⟨62,156,218⟩, ⟨63,100,163⟩, ⟨64,170,234⟩, ⟨65,190,255⟩, ⟨66,107,173⟩, ⟨67,197,264⟩,
      ⟨68,206,274⟩, ⟨69,129,198⟩, ⟨70,158,228⟩, ⟨71,106,177⟩, ⟨72,136,208⟩, ⟨73,138,211⟩,
      ⟨74,111,185⟩, ⟨75,109,184⟩, ⟨76,160,236⟩, ⟨77,104,181⟩, ⟨78,117,195⟩, ⟨79,128,207⟩,
      ⟨80,143,223⟩, ⟨81,146,227⟩, ⟨82,112,194⟩, ⟨83,148,231⟩, ⟨84,189,273⟩, ⟨85,115,200⟩,
      ⟨86,168,254⟩, ⟨87,175,262⟩, ⟨88,103,191⟩, ⟨89,161,250⟩, ⟨90,179,269⟩, ⟨91,154,245⟩,
      ⟨92,183,275⟩, ⟨93,116,209⟩, ⟨94,150,244⟩, ⟨95,121,216⟩, ⟨96,123,219⟩],[],[⟨165,167⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify89 : Certificate 0 7 89 0 2 :=
  ⟨plan89, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan90 : MixedPlan :=
  ⟨[⟨8,251,259⟩, ⟨9,234,243⟩, ⟨10,256,266⟩, ⟨11,262,273⟩, ⟨12,107,119⟩, ⟨13,134,147⟩, ⟨14,254,268⟩, ⟨15,141,156⟩, ⟨16,143,159⟩, ⟨17,258,275⟩, ⟨18,228,246⟩, ⟨19,136,155⟩, ⟨20,158,178⟩, ⟨21,123,144⟩, ⟨22,250,272⟩, ⟨23,253,276⟩, ⟨24,106,130⟩, ⟨25,227,252⟩, ⟨26,241,267⟩, ⟨27,142,169⟩, ⟨28,161,189⟩, ⟨29,157,186⟩, ⟨30,207,237⟩, ⟨31,102,133⟩, ⟨32,233,265⟩, ⟨33,99,132⟩, ⟨34,103,137⟩, ⟨35,100,135⟩, ⟨36,138,174⟩, ⟨37,111,148⟩, ⟨38,139,177⟩, ⟨39,160,199⟩, ⟨40,230,270⟩, ⟨41,149,190⟩, ⟨42,194,236⟩, ⟨43,108,151⟩, ⟨44,182,226⟩, ⟨46,218,264⟩, ⟨47,184,231⟩, ⟨48,176,224⟩, ⟨49,162,211⟩, ⟨50,205,255⟩, ⟨51,206,257⟩, ⟨52,222,274⟩, ⟨53,101,154⟩, ⟨54,225,279⟩, ⟨55,185,240⟩, ⟨56,164,220⟩, ⟨57,212,269⟩, ⟨58,140,198⟩, ⟨59,180,239⟩, ⟨60,131,191⟩, ⟨61,183,244⟩, ⟨62,167,229⟩, ⟨63,110,173⟩, ⟨64,124,188⟩, ⟨65,170,235⟩, ⟨66,153,219⟩, ⟨67,165,232⟩, ⟨68,203,271⟩, ⟨69,145,214⟩, ⟨70,105,175⟩, ⟨72,115,187⟩, ⟨73,120,193⟩, ⟨74,171,245⟩, ⟨75,122,197⟩, ⟨76,166,242⟩, ⟨77,125,202⟩, ⟨78,200,278⟩, ⟨79,168,247⟩, ⟨80,181,261⟩, ⟨81,98,179⟩, ⟨82,195,277⟩, ⟨83,109,192⟩, ⟨84,126,210⟩, ⟨85,163,248⟩, ⟨86,127,213⟩, ⟨87,117,204⟩, ⟨88,150,238⟩, ⟨89,112,201⟩, ⟨90,118,208⟩, ⟨91,172,263⟩, ⟨92,104,196⟩, ⟨93,128,221⟩, ⟨94,129,223⟩, ⟨95,121,216⟩, ⟨96,113,209⟩, ⟨97,152,249⟩, ⟨114,146,260⟩, ⟨45,71,116⟩],[],[⟨215,217⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify90 : Certificate 0 7 90 0 2 :=
  ⟨plan90, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan92 : MixedPlan :=
  ⟨[⟨8,265,273⟩, ⟨9,177,186⟩, ⟨10,103,113⟩, ⟨11,149,160⟩, ⟨12,173,185⟩, ⟨13,248,261⟩,
      ⟨14,237,251⟩, ⟨15,244,259⟩, ⟨16,250,266⟩, ⟨17,222,239⟩, ⟨18,238,256⟩, ⟨19,106,125⟩,
      ⟨20,226,246⟩, ⟨21,214,235⟩, ⟨22,252,274⟩, ⟨23,127,150⟩, ⟨24,225,249⟩, ⟨25,110,135⟩,
      ⟨26,116,142⟩, ⟨27,121,148⟩, ⟨28,255,283⟩, ⟨29,234,263⟩, ⟨30,193,223⟩, ⟨31,247,278⟩,
      ⟨32,192,224⟩, ⟨33,132,165⟩, ⟨34,104,138⟩, ⟨35,112,147⟩, ⟨36,107,143⟩, ⟨37,174,211⟩,
      ⟨38,145,183⟩, ⟨39,229,268⟩, ⟨40,119,159⟩, ⟨41,154,195⟩, ⟨42,243,285⟩, ⟨43,188,231⟩,
      ⟨44,198,242⟩, ⟨45,111,156⟩, ⟨46,233,279⟩, ⟨47,114,161⟩, ⟨48,182,230⟩, ⟨49,115,164⟩,
      ⟨50,120,170⟩, ⟨51,101,152⟩, ⟨52,139,191⟩, ⟨53,200,253⟩, ⟨54,155,209⟩, ⟨55,126,181⟩,
      ⟨56,146,202⟩, ⟨57,122,179⟩, ⟨58,118,176⟩, ⟨59,109,168⟩, ⟨60,204,264⟩, ⟨61,201,262⟩,
      ⟨62,215,277⟩, ⟨63,157,220⟩, ⟨64,108,172⟩, ⟨65,102,167⟩, ⟨66,216,282⟩, ⟨67,178,245⟩,
      ⟨68,212,280⟩, ⟨69,206,275⟩, ⟨70,140,210⟩, ⟨71,137,208⟩, ⟨72,169,241⟩, ⟨73,197,270⟩,
      ⟨74,166,240⟩, ⟨75,144,219⟩, ⟨76,151,227⟩, ⟨77,199,276⟩, ⟨78,189,267⟩, ⟨79,153,232⟩,
      ⟨80,133,213⟩, ⟨81,124,205⟩, ⟨82,136,218⟩, ⟨83,134,217⟩, ⟨84,123,207⟩, ⟨85,184,269⟩,
      ⟨86,117,203⟩, ⟨87,171,258⟩, ⟨88,196,284⟩, ⟨89,105,194⟩, ⟨90,100,190⟩, ⟨91,163,254⟩,
      ⟨92,180,272⟩, ⟨93,128,221⟩, ⟨94,187,281⟩, ⟨95,141,236⟩, ⟨96,175,271⟩, ⟨97,131,228⟩,
      ⟨98,162,260⟩, ⟨99,158,257⟩],[],[⟨129,130⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify92 : Certificate 0 7 92 0 2 :=
  ⟨plan92, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan93 : MixedPlan :=
  ⟨[⟨8,229,237⟩, ⟨9,115,124⟩, ⟨10,147,157⟩, ⟨11,234,245⟩, ⟨12,111,123⟩, ⟨13,131,144⟩,
      ⟨14,241,255⟩, ⟨15,272,287⟩, ⟨16,129,145⟩, ⟨17,240,257⟩, ⟨18,128,146⟩, ⟨19,198,217⟩,
      ⟨20,130,150⟩, ⟨21,263,284⟩, ⟨22,264,286⟩, ⟨23,113,136⟩, ⟨24,223,247⟩, ⟨25,236,261⟩,
      ⟨26,250,276⟩, ⟨27,256,283⟩, ⟨28,114,142⟩, ⟨29,210,239⟩, ⟨30,249,279⟩, ⟨31,222,253⟩,
      ⟨32,132,164⟩, ⟨33,105,138⟩, ⟨34,118,152⟩, ⟨35,242,277⟩, ⟨36,103,139⟩, ⟨37,158,195⟩,
      ⟨38,141,179⟩, ⟨39,143,182⟩, ⟨40,185,225⟩, ⟨41,134,175⟩, ⟨42,107,149⟩, ⟨43,126,169⟩,
      ⟨44,140,184⟩, ⟨45,110,155⟩, ⟨46,135,181⟩, ⟨47,119,166⟩, ⟨48,214,262⟩, ⟨49,197,246⟩,
      ⟨50,171,221⟩, ⟨51,227,278⟩, ⟨52,121,173⟩, ⟨53,167,220⟩, ⟨54,148,202⟩, ⟨55,108,163⟩,
      ⟨56,174,230⟩, ⟨57,104,161⟩, ⟨58,180,238⟩, ⟨59,216,275⟩, ⟨60,211,271⟩, ⟨61,183,244⟩,
      ⟨62,206,268⟩, ⟨63,102,165⟩, ⟨64,194,258⟩, ⟨65,153,218⟩, ⟨66,208,274⟩, ⟨67,159,226⟩,
      ⟨68,199,267⟩, ⟨69,219,288⟩, ⟨70,215,285⟩, ⟨71,172,243⟩, ⟨72,176,248⟩, ⟨73,162,235⟩,
      ⟨74,177,251⟩, ⟨75,117,192⟩, ⟨76,156,232⟩, ⟨77,151,228⟩, ⟨78,125,203⟩, ⟨79,186,265⟩,
      ⟨80,189,269⟩, ⟨81,201,282⟩, ⟨82,178,260⟩, ⟨83,187,270⟩, ⟨84,196,280⟩, ⟨85,188,273⟩,
      ⟨86,168,254⟩, ⟨87,106,193⟩, ⟨88,112,200⟩, ⟨89,101,190⟩, ⟨90,191,281⟩, ⟨91,122,213⟩,
      ⟨92,120,212⟩, ⟨93,116,209⟩, ⟨94,137,231⟩, ⟨95,109,204⟩, ⟨96,170,266⟩, ⟨97,127,224⟩,
      ⟨98,154,252⟩, ⟨99,160,259⟩, ⟨100,133,233⟩],[],[⟨205,207⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify93 : Certificate 0 7 93 0 2 :=
  ⟨plan93, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan94 : MixedPlan :=
  ⟨[⟨8,118,126⟩, ⟨9,264,273⟩, ⟨10,103,113⟩, ⟨11,111,122⟩, ⟨12,271,283⟩, ⟨14,249,263⟩, ⟨16,272,288⟩, ⟨17,211,228⟩, ⟨18,266,284⟩, ⟨19,104,123⟩, ⟨20,232,252⟩, ⟨21,169,190⟩, ⟨22,102,124⟩, ⟨23,116,139⟩, ⟨24,107,131⟩, ⟨25,137,162⟩, ⟨26,117,143⟩, ⟨27,178,205⟩, ⟨28,105,133⟩, ⟨29,164,193⟩, ⟨30,135,165⟩, ⟨31,256,287⟩, ⟨32,233,265⟩, ⟨33,108,141⟩, ⟨34,208,242⟩, ⟨35,210,245⟩, ⟨36,168,204⟩, ⟨37,220,257⟩, ⟨38,202,240⟩, ⟨39,250,289⟩, ⟨40,120,160⟩, ⟨41,148,189⟩, ⟨42,185,227⟩, ⟨43,215,258⟩, ⟨44,115,159⟩, ⟨45,151,196⟩, ⟨46,229,275⟩, ⟨47,130,177⟩, ⟨48,127,175⟩, ⟨49,125,174⟩, ⟨50,166,216⟩, ⟨51,226,277⟩, ⟨52,128,180⟩, ⟨53,114,167⟩, ⟨54,197,251⟩, ⟨55,236,291⟩, ⟨56,182,238⟩, ⟨57,191,248⟩, ⟨58,154,212⟩, ⟨59,188,247⟩, ⟨60,199,259⟩, ⟨61,183,244⟩, ⟨62,161,223⟩, ⟨63,218,281⟩, ⟨64,170,234⟩, ⟨65,217,282⟩, ⟨66,158,224⟩, ⟨67,109,176⟩, ⟨68,145,213⟩, ⟨69,110,179⟩, ⟨70,206,276⟩, ⟨71,150,221⟩, ⟨72,142,214⟩, ⟨73,194,267⟩, ⟨74,156,230⟩, ⟨75,203,278⟩, ⟨76,192,268⟩, ⟨77,132,209⟩, ⟨78,153,231⟩, ⟨79,181,260⟩, ⟨80,200,280⟩, ⟨81,106,187⟩, ⟨82,173,255⟩, ⟨83,186,269⟩, ⟨84,195,279⟩, ⟨85,201,286⟩, ⟨86,149,235⟩, ⟨87,152,239⟩, ⟨88,134,222⟩, ⟨89,157,246⟩, ⟨90,163,253⟩, ⟨91,171,262⟩, ⟨92,198,290⟩, ⟨93,144,237⟩, ⟨94,147,241⟩, ⟨95,112,207⟩, ⟨96,129,225⟩, ⟨97,146,243⟩, ⟨98,172,270⟩, ⟨99,155,254⟩, ⟨100,119,219⟩, ⟨101,184,285⟩, ⟨136,138,274⟩, ⟨121,140,261⟩],[],[⟨13,15⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify94 : Certificate 0 7 94 0 2 :=
  ⟨plan94, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan97 : MixedPlan :=
  ⟨[⟨8,152,160⟩, ⟨9,258,267⟩, ⟨10,145,155⟩, ⟨11,289,300⟩, ⟨12,261,273⟩, ⟨13,165,178⟩, ⟨14,269,283⟩, ⟨16,271,287⟩, ⟨18,141,159⟩, ⟨20,127,147⟩, ⟨21,118,139⟩, ⟨22,246,268⟩, ⟨23,222,245⟩, ⟨24,111,135⟩, ⟨25,143,168⟩, ⟨26,270,296⟩, ⟨27,207,234⟩, ⟨28,109,137⟩, ⟨29,133,162⟩, ⟨30,227,257⟩, ⟨31,140,171⟩, ⟨32,110,142⟩, ⟨33,146,179⟩, ⟨34,230,264⟩, ⟨35,149,184⟩, ⟨36,120,156⟩, ⟨37,214,251⟩, ⟨38,202,240⟩, ⟨39,144,183⟩, ⟨40,130,170⟩, ⟨41,150,191⟩, ⟨42,173,215⟩, ⟨43,181,224⟩, ⟨44,241,285⟩, ⟨45,232,277⟩, ⟨46,112,158⟩, ⟨47,209,256⟩, ⟨48,238,286⟩, ⟨49,186,235⟩, ⟨50,243,293⟩, ⟨51,223,274⟩, ⟨52,151,203⟩, ⟨53,239,292⟩, ⟨54,212,266⟩, ⟨55,244,299⟩, ⟨56,129,185⟩, ⟨57,219,276⟩, ⟨58,163,221⟩, ⟨59,236,295⟩, ⟨60,189,249⟩, ⟨61,229,290⟩, ⟨62,105,167⟩, ⟨63,216,279⟩, ⟨64,195,259⟩, ⟨65,182,247⟩, ⟨66,138,204⟩, ⟨67,123,190⟩, ⟨68,174,242⟩, ⟨69,225,294⟩, ⟨70,122,192⟩, ⟨71,217,288⟩, ⟨72,108,180⟩, ⟨73,187,260⟩, ⟨74,208,282⟩, ⟨75,113,188⟩, ⟨76,124,200⟩, ⟨77,154,231⟩, ⟨78,177,255⟩, ⟨79,193,272⟩, ⟨80,218,298⟩, ⟨81,169,250⟩, ⟨82,119,201⟩, ⟨83,198,281⟩, ⟨84,115,199⟩, ⟨85,121,206⟩, ⟨86,125,211⟩, ⟨87,175,262⟩, ⟨88,132,220⟩, ⟨89,107,196⟩, ⟨90,194,284⟩, ⟨91,114,205⟩, ⟨92,161,253⟩, ⟨93,172,265⟩, ⟨94,197,291⟩, ⟨95,157,252⟩, ⟨96,117,213⟩, ⟨97,136,233⟩, ⟨98,128,226⟩, ⟨99,176,275⟩, ⟨100,148,248⟩, ⟨101,153,254⟩, ⟨102,126,228⟩, ⟨103,134,237⟩, ⟨104,106,210⟩, ⟨116,164,280⟩, ⟨131,166,297⟩, ⟨15,263,278⟩],[],[⟨17,19⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify97 : Certificate 0 7 97 0 2 :=
  ⟨plan97, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan98 : MixedPlan :=
  ⟨[⟨8,272,280⟩, ⟨9,175,184⟩, ⟨10,188,198⟩, ⟨11,289,300⟩, ⟨12,287,299⟩, ⟨13,174,187⟩,
      ⟨14,262,276⟩, ⟨15,118,133⟩, ⟨16,250,266⟩, ⟨17,275,292⟩, ⟨18,277,295⟩, ⟨19,269,288⟩,
      ⟨20,248,268⟩, ⟨21,263,284⟩, ⟨22,129,151⟩, ⟨23,186,209⟩, ⟨24,132,156⟩, ⟨25,130,155⟩,
      ⟨26,134,160⟩, ⟨27,247,274⟩, ⟨28,110,138⟩, ⟨29,147,176⟩, ⟨30,182,212⟩, ⟨31,123,154⟩,
      ⟨32,235,267⟩, ⟨33,191,224⟩, ⟨34,259,293⟩, ⟨35,106,141⟩, ⟨36,225,261⟩, ⟨37,121,158⟩,
      ⟨38,240,278⟩, ⟨39,193,232⟩, ⟨40,145,185⟩, ⟨41,181,222⟩, ⟨42,229,271⟩, ⟨43,124,167⟩,
      ⟨44,109,153⟩, ⟨45,245,290⟩, ⟨46,125,171⟩, ⟨47,251,298⟩, ⟨48,246,294⟩, ⟨49,116,165⟩,
      ⟨50,149,199⟩, ⟨51,204,255⟩, ⟨52,159,211⟩, ⟨53,233,286⟩, ⟨54,219,273⟩, ⟨55,115,170⟩,
      ⟨56,172,228⟩, ⟨57,169,226⟩, ⟨58,195,253⟩, ⟨59,107,166⟩, ⟨60,192,252⟩, ⟨61,117,178⟩,
      ⟨62,128,190⟩, ⟨63,114,177⟩, ⟨64,119,183⟩, ⟨65,237,302⟩, ⟨66,194,260⟩, ⟨67,143,210⟩,
      ⟨68,197,265⟩, ⟨69,120,189⟩, ⟨70,173,243⟩, ⟨71,230,301⟩, ⟨72,135,207⟩, ⟨73,218,291⟩,
      ⟨74,196,270⟩, ⟨75,161,236⟩, ⟨76,206,282⟩, ⟨77,136,213⟩, ⟨78,179,257⟩, ⟨79,144,223⟩,
      ⟨80,137,217⟩, ⟨81,146,227⟩, ⟨82,221,303⟩, ⟨83,131,214⟩, ⟨84,201,285⟩, ⟨85,164,249⟩,
      ⟨86,148,234⟩, ⟨87,113,200⟩, ⟨88,127,215⟩, ⟨89,150,239⟩, ⟨90,152,242⟩, ⟨91,111,202⟩,
      ⟨92,205,297⟩, ⟨93,203,296⟩, ⟨94,162,256⟩, ⟨95,163,258⟩, ⟨96,168,264⟩, ⟨97,157,254⟩,
      ⟨98,122,220⟩, ⟨99,139,238⟩, ⟨100,108,208⟩, ⟨101,140,241⟩, ⟨102,142,244⟩, ⟨103,180,283⟩,
      ⟨104,112,216⟩, ⟨105,126,231⟩],[],[⟨279,281⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify98 : Certificate 0 7 98 0 2 :=
  ⟨plan98, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan101 : MixedPlan :=
  ⟨[⟨8,110,118⟩, ⟨10,298,308⟩, ⟨11,140,151⟩, ⟨12,277,289⟩, ⟨13,253,266⟩, ⟨14,280,294⟩, ⟨15,175,190⟩, ⟨16,234,250⟩, ⟨17,113,130⟩, ⟨18,274,292⟩, ⟨19,123,142⟩, ⟨20,270,290⟩, ⟨21,150,171⟩, ⟨22,145,167⟩, ⟨23,281,304⟩, ⟨24,134,158⟩, ⟨25,144,169⟩, ⟨26,121,147⟩, ⟨27,126,153⟩, ⟨28,219,247⟩, ⟨29,282,311⟩, ⟨30,116,146⟩, ⟨31,212,243⟩, ⟨32,252,284⟩, ⟨33,122,155⟩, ⟨34,165,199⟩, ⟨35,156,191⟩, ⟨36,125,161⟩, ⟨37,246,283⟩, ⟨38,224,262⟩, ⟨39,254,293⟩, ⟨40,259,299⟩, ⟨41,127,168⟩, ⟨42,255,297⟩, ⟨43,114,157⟩, ⟨44,256,300⟩, ⟨45,137,182⟩, ⟨46,223,269⟩, ⟨47,162,209⟩, ⟨48,227,275⟩, ⟨49,216,265⟩, ⟨50,179,229⟩, ⟨51,160,211⟩, ⟨52,249,301⟩, ⟨53,177,230⟩, ⟨54,237,291⟩, ⟨55,193,248⟩, ⟨56,215,271⟩, ⟨57,231,288⟩, ⟨58,203,261⟩, ⟨59,174,233⟩, ⟨60,112,172⟩, ⟨61,225,286⟩, ⟨62,166,228⟩, ⟨63,129,192⟩, ⟨64,109,173⟩, ⟨65,244,309⟩, ⟨66,239,305⟩, ⟨67,120,187⟩, ⟨68,133,201⟩, ⟨69,141,210⟩, ⟨70,240,310⟩, ⟨71,143,214⟩, ⟨72,213,285⟩, ⟨74,189,263⟩, ⟨75,232,307⟩, ⟨76,200,276⟩, ⟨77,128,205⟩, ⟨78,218,296⟩, ⟨79,117,196⟩, ⟨81,186,267⟩, ⟨82,154,236⟩, ⟨83,119,202⟩, ⟨84,136,220⟩, ⟨85,194,279⟩, ⟨86,217,303⟩, ⟨87,181,268⟩, ⟨88,138,226⟩, ⟨89,132,221⟩, ⟨90,148,238⟩, ⟨91,204,295⟩, ⟨92,149,241⟩, ⟨93,180,273⟩, ⟨94,163,257⟩, ⟨95,183,278⟩, ⟨96,206,302⟩, ⟨97,111,208⟩, ⟨98,124,222⟩, ⟨99,152,251⟩, ⟨100,164,264⟩, ⟨101,159,260⟩, ⟨102,170,272⟩, ⟨103,184,287⟩, ⟨104,131,235⟩, ⟨105,207,312⟩, ⟨106,139,245⟩, ⟨107,135,242⟩, ⟨108,198,306⟩, ⟨9,176,185⟩, ⟨73,115,188⟩, ⟨80,178,258⟩],[],[⟨195,197⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify101 : Certificate 0 7 101 0 2 :=
  ⟨plan101, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan102 : MixedPlan :=
  ⟨[⟨8,191,199⟩, ⟨9,284,293⟩, ⟨10,272,282⟩, ⟨11,267,278⟩, ⟨12,196,208⟩, ⟨13,166,179⟩,
      ⟨14,245,259⟩, ⟨15,243,258⟩, ⟨16,157,173⟩, ⟨17,287,304⟩, ⟨18,193,211⟩, ⟨19,135,154⟩,
      ⟨20,271,291⟩, ⟨21,280,301⟩, ⟨22,123,145⟩, ⟨23,121,144⟩, ⟨24,189,213⟩, ⟨25,277,302⟩,
      ⟨26,142,168⟩, ⟨27,131,158⟩, ⟨28,134,162⟩, ⟨29,122,151⟩, ⟨30,152,182⟩, ⟨31,265,296⟩,
      ⟨32,263,295⟩, ⟨33,128,161⟩, ⟨34,260,294⟩, ⟨35,216,251⟩, ⟨36,147,183⟩, ⟨37,192,229⟩,
      ⟨38,125,163⟩, ⟨39,261,300⟩, ⟨40,209,249⟩, ⟨41,133,174⟩, ⟨42,113,155⟩, ⟨43,240,283⟩,
      ⟨44,126,170⟩, ⟨45,140,185⟩, ⟨46,114,160⟩, ⟨47,139,186⟩, ⟨48,214,262⟩, ⟨49,256,305⟩,
      ⟨50,219,269⟩, ⟨51,222,273⟩, ⟨52,218,270⟩, ⟨53,239,292⟩, ⟨54,110,164⟩, ⟨55,255,310⟩,
      ⟨56,119,175⟩, ⟨57,112,169⟩, ⟨58,221,279⟩, ⟨59,244,303⟩, ⟨60,111,171⟩, ⟨61,250,311⟩,
      ⟨62,252,314⟩, ⟨63,203,266⟩, ⟨64,184,248⟩, ⟨65,132,197⟩, ⟨66,180,246⟩, ⟨67,207,274⟩,
      ⟨68,217,285⟩, ⟨69,237,306⟩, ⟨70,120,190⟩, ⟨71,167,238⟩, ⟨72,226,298⟩, ⟨73,235,308⟩,
      ⟨74,225,299⟩, ⟨75,201,276⟩, ⟨76,165,241⟩, ⟨77,159,236⟩, ⟨78,124,202⟩, ⟨79,228,307⟩,
      ⟨80,150,230⟩, ⟨81,153,234⟩, ⟨82,227,309⟩, ⟨83,137,220⟩, ⟨84,116,200⟩, ⟨85,172,257⟩,
      ⟨86,178,264⟩, ⟨87,146,233⟩, ⟨88,127,215⟩, ⟨89,115,204⟩, ⟨90,198,288⟩, ⟨91,177,268⟩,
      ⟨92,118,210⟩, ⟨93,188,281⟩, ⟨94,129,223⟩, ⟨95,194,289⟩, ⟨96,136,232⟩, ⟨97,156,253⟩,
      ⟨98,149,247⟩, ⟨99,176,275⟩, ⟨100,212,312⟩, ⟨101,130,231⟩, ⟨102,195,297⟩, ⟨103,187,290⟩,
      ⟨104,138,242⟩, ⟨105,181,286⟩, ⟨106,148,254⟩, ⟨107,117,224⟩, ⟨108,205,313⟩, ⟨109,206,315⟩],[],[⟨141,143⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify102 : Certificate 0 7 102 0 2 :=
  ⟨plan102, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan105 : MixedPlan :=
  ⟨[⟨8,149,157⟩, ⟨9,246,255⟩, ⟨10,308,318⟩, ⟨11,274,285⟩, ⟨12,124,136⟩, ⟨13,304,317⟩,
      ⟨14,306,320⟩, ⟨15,148,163⟩, ⟨16,138,154⟩, ⟨17,134,151⟩, ⟨18,156,174⟩, ⟨19,290,309⟩,
      ⟨20,199,219⟩, ⟨21,284,305⟩, ⟨22,158,180⟩, ⟨23,278,301⟩, ⟨24,276,300⟩, ⟨25,298,323⟩,
      ⟨26,120,146⟩, ⟨27,268,295⟩, ⟨28,213,241⟩, ⟨29,263,292⟩, ⟨30,261,291⟩, ⟨31,258,289⟩,
      ⟨32,143,175⟩, ⟨33,253,286⟩, ⟨34,121,155⟩, ⟨35,129,164⟩, ⟨36,140,176⟩, ⟨37,159,196⟩,
      ⟨38,139,177⟩, ⟨39,238,277⟩, ⟨40,235,275⟩, ⟨41,273,314⟩, ⟨42,230,272⟩, ⟨43,227,270⟩,
      ⟨44,162,206⟩, ⟨45,150,195⟩, ⟨46,122,168⟩, ⟨47,217,264⟩, ⟨48,245,293⟩, ⟨49,211,260⟩,
      ⟨50,165,215⟩, ⟨51,152,203⟩, ⟨52,267,319⟩, ⟨53,116,169⟩, ⟨54,249,303⟩, ⟨55,181,236⟩,
      ⟨56,209,265⟩, ⟨57,187,244⟩, ⟨58,225,283⟩, ⟨59,200,259⟩, ⟨60,250,310⟩, ⟨61,128,189⟩,
      ⟨62,171,233⟩, ⟨63,131,194⟩, ⟨64,183,247⟩, ⟨65,114,179⟩, ⟨66,186,252⟩, ⟨67,221,288⟩,
      ⟨68,142,210⟩, ⟨69,123,192⟩, ⟨70,135,205⟩, ⟨71,185,256⟩, ⟨72,125,197⟩, ⟨73,242,315⟩,
      ⟨74,237,311⟩, ⟨75,126,201⟩, ⟨76,115,191⟩, ⟨77,137,214⟩, ⟨78,144,222⟩, ⟨79,119,198⟩,
      ⟨80,232,312⟩, ⟨81,188,269⟩, ⟨82,220,302⟩, ⟨83,204,287⟩, ⟨84,240,324⟩, ⟨85,231,316⟩,
      ⟨86,208,294⟩, ⟨87,212,299⟩, ⟨88,160,248⟩, ⟨89,127,216⟩, ⟨90,161,251⟩, ⟨91,166,257⟩,
      ⟨92,170,262⟩, ⟨93,141,234⟩, ⟨94,172,266⟩, ⟨95,226,321⟩, ⟨96,132,228⟩, ⟨97,182,279⟩,
      ⟨98,184,282⟩, ⟨99,223,322⟩, ⟨100,118,218⟩, ⟨101,153,254⟩, ⟨102,178,280⟩, ⟨103,193,296⟩,
      ⟨104,167,271⟩, ⟨105,202,307⟩, ⟨106,207,313⟩, ⟨107,190,297⟩, ⟨108,173,281⟩, ⟨109,130,239⟩,
      ⟨110,133,243⟩, ⟨111,113,224⟩, ⟨112,117,229⟩],[],[⟨145,147⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify105 : Certificate 0 7 105 0 2 :=
  ⟨plan105, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan106 : MixedPlan :=
  ⟨[⟨8,257,265⟩, ⟨9,144,153⟩, ⟨10,172,182⟩, ⟨11,302,313⟩, ⟨12,303,315⟩, ⟨13,299,312⟩,
      ⟨14,238,252⟩, ⟨15,217,232⟩, ⟨16,282,298⟩, ⟨17,278,295⟩, ⟨18,195,213⟩, ⟨19,286,305⟩,
      ⟨20,260,280⟩, ⟨21,186,207⟩, ⟨22,247,269⟩, ⟨23,151,174⟩, ⟨24,292,316⟩, ⟨25,294,319⟩,
      ⟨26,149,175⟩, ⟨27,283,310⟩, ⟨28,276,304⟩, ⟨29,296,325⟩, ⟨30,148,178⟩, ⟨31,171,202⟩,
      ⟨32,249,281⟩, ⟨33,244,277⟩, ⟨34,134,168⟩, ⟨35,157,192⟩, ⟨36,164,200⟩, ⟨37,272,309⟩,
      ⟨38,285,323⟩, ⟨39,169,208⟩, ⟨40,251,291⟩, ⟨41,279,320⟩, ⟨42,266,308⟩, ⟨43,116,159⟩,
      ⟨44,274,318⟩, ⟨45,161,206⟩, ⟨46,268,314⟩, ⟨47,250,297⟩, ⟨48,263,311⟩, ⟨49,235,284⟩,
      ⟨50,127,177⟩, ⟨51,271,322⟩, ⟨52,131,183⟩, ⟨53,120,173⟩, ⟨54,194,248⟩, ⟨55,121,176⟩,
      ⟨56,114,170⟩, ⟨57,243,300⟩, ⟨58,145,203⟩, ⟨59,160,219⟩, ⟨60,246,306⟩, ⟨61,123,184⟩,
      ⟨62,135,197⟩, ⟨63,138,201⟩, ⟨64,126,190⟩, ⟨65,147,212⟩, ⟨66,241,307⟩, ⟨67,158,225⟩,
      ⟨68,119,187⟩, ⟨69,167,236⟩, ⟨70,140,210⟩, ⟨71,222,293⟩, ⟨72,218,290⟩, ⟨73,180,253⟩,
      ⟨74,142,216⟩, ⟨75,214,289⟩, ⟨76,245,321⟩, ⟨77,128,205⟩, ⟨78,152,230⟩, ⟨79,141,220⟩,
      ⟨80,129,209⟩, ⟨81,117,198⟩, ⟨82,188,270⟩, ⟨83,156,239⟩, ⟨84,189,273⟩, ⟨85,136,221⟩,
      ⟨86,240,326⟩, ⟨87,139,226⟩, ⟨88,179,267⟩, ⟨89,122,211⟩, ⟨90,185,275⟩, ⟨91,196,287⟩,
      ⟨92,162,254⟩, ⟨93,163,256⟩, ⟨94,143,237⟩, ⟨95,132,227⟩, ⟨96,231,327⟩, ⟨97,165,262⟩,
      ⟨98,166,264⟩, ⟨99,130,229⟩, ⟨100,133,233⟩, ⟨101,154,255⟩, ⟨102,199,301⟩, ⟨103,125,228⟩,
      ⟨104,155,259⟩, ⟨105,137,242⟩, ⟨106,118,224⟩, ⟨107,181,288⟩, ⟨108,115,223⟩, ⟨109,215,324⟩,
      ⟨110,124,234⟩, ⟨111,150,261⟩, ⟨112,146,258⟩, ⟨113,204,317⟩],[],[⟨191,193⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify106 : Certificate 0 7 106 0 2 :=
  ⟨plan106, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan109 : MixedPlan :=
  ⟨[⟨8,326,334⟩, ⟨9,213,222⟩, ⟨10,300,310⟩, ⟨11,259,270⟩, ⟨12,317,329⟩, ⟨13,260,273⟩,
      ⟨14,304,318⟩, ⟨15,290,305⟩, ⟨16,319,335⟩, ⟨17,296,313⟩, ⟨18,293,311⟩, ⟨19,283,302⟩,
      ⟨20,288,308⟩, ⟨21,315,336⟩, ⟨22,292,314⟩, ⟨23,133,156⟩, ⟨24,188,212⟩, ⟨25,193,218⟩,
      ⟨26,132,158⟩, ⟨27,123,150⟩, ⟨28,149,177⟩, ⟨29,203,232⟩, ⟨30,198,228⟩, ⟨31,138,169⟩,
      ⟨32,275,307⟩, ⟨33,202,235⟩, ⟨34,192,226⟩, ⟨35,295,330⟩, ⟨36,276,312⟩, ⟨37,215,252⟩,
      ⟨38,294,332⟩, ⟨39,238,277⟩, ⟨40,291,331⟩, ⟨41,153,194⟩, ⟨42,207,249⟩, ⟨43,278,321⟩,
      ⟨44,257,301⟩, ⟨45,151,196⟩, ⟨46,145,191⟩, ⟨47,143,190⟩, ⟨48,206,254⟩, ⟨49,146,195⟩,
      ⟨50,256,306⟩, ⟨51,120,171⟩, ⟨52,264,316⟩, ⟨53,122,175⟩, ⟨54,269,323⟩, ⟨55,125,180⟩,
      ⟨56,127,183⟩, ⟨57,267,324⟩, ⟨58,251,309⟩, ⟨59,230,289⟩, ⟨60,262,322⟩, ⟨61,121,182⟩,
      ⟨62,266,328⟩, ⟨63,208,271⟩, ⟨64,179,243⟩, ⟨65,181,246⟩, ⟨66,163,229⟩, ⟨67,119,186⟩,
      ⟨68,173,241⟩, ⟨69,142,211⟩, ⟨70,144,214⟩, ⟨71,139,210⟩, ⟨72,168,240⟩, ⟨73,136,209⟩,
      ⟨74,174,248⟩, ⟨75,130,205⟩, ⟨76,124,200⟩, ⟨77,154,231⟩, ⟨78,126,204⟩, ⟨79,219,298⟩,
      ⟨80,199,279⟩, ⟨81,216,297⟩, ⟨82,152,234⟩, ⟨83,201,284⟩, ⟨84,197,281⟩, ⟨85,140,225⟩,
      ⟨86,131,217⟩, ⟨87,233,320⟩, ⟨88,165,253⟩, ⟨89,148,237⟩, ⟨90,155,245⟩, ⟨91,159,250⟩,
      ⟨92,147,239⟩, ⟨93,162,255⟩, ⟨94,129,223⟩, ⟨95,166,261⟩, ⟨96,184,280⟩, ⟨97,236,333⟩,
      ⟨98,160,258⟩, ⟨99,164,263⟩, ⟨100,185,285⟩, ⟨101,167,268⟩, ⟨102,172,274⟩, ⟨103,141,244⟩,
      ⟨104,161,265⟩, ⟨105,220,325⟩, ⟨106,221,327⟩, ⟨107,117,224⟩, ⟨108,178,286⟩, ⟨109,118,227⟩,
      ⟨110,189,299⟩, ⟨111,176,287⟩, ⟨112,170,282⟩, ⟨113,134,247⟩, ⟨114,128,242⟩, ⟨115,157,272⟩,
      ⟨116,187,303⟩],[],[⟨135,137⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify109 : Certificate 0 7 109 0 2 :=
  ⟨plan109, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩


private def plan113 : MixedPlan :=
  ⟨[⟨8,183,191⟩, ⟨9,152,161⟩, ⟨10,334,344⟩, ⟨11,325,336⟩, ⟨12,136,148⟩, ⟨13,292,305⟩,
      ⟨14,321,335⟩, ⟨15,300,315⟩, ⟨16,291,307⟩, ⟨17,314,331⟩, ⟨18,320,338⟩, ⟨19,328,347⟩,
      ⟨20,160,180⟩, ⟨21,319,340⟩, ⟨22,175,197⟩, ⟨23,293,316⟩, ⟨24,273,297⟩, ⟨25,299,324⟩,
      ⟨26,270,296⟩, ⟨27,162,189⟩, ⟨28,276,304⟩, ⟨29,147,176⟩, ⟨30,164,194⟩, ⟨31,165,196⟩,
      ⟨32,254,286⟩, ⟨33,154,187⟩, ⟨34,167,201⟩, ⟨35,155,190⟩, ⟨36,146,182⟩, ⟨37,252,289⟩,
      ⟨38,131,169⟩, ⟨39,272,311⟩, ⟨40,168,208⟩, ⟨41,130,171⟩, ⟨42,259,301⟩, ⟨43,245,288⟩,
      ⟨44,122,166⟩, ⟨45,235,280⟩, ⟨46,139,185⟩, ⟨47,127,174⟩, ⟨48,278,326⟩, ⟨49,121,170⟩,
      ⟨50,263,313⟩, ⟨51,156,207⟩, ⟨52,232,284⟩, ⟨53,124,177⟩, ⟨54,229,283⟩, ⟨55,240,295⟩,
      ⟨56,267,323⟩, ⟨57,157,214⟩, ⟨58,236,294⟩, ⟨59,231,290⟩, ⟨60,128,188⟩, ⟨61,226,287⟩,
      ⟨62,163,225⟩, ⟨63,181,244⟩, ⟨64,282,346⟩, ⟨65,220,285⟩, ⟨66,215,281⟩, ⟨67,179,246⟩,
      ⟨68,132,200⟩, ⟨69,195,264⟩, ⟨70,248,318⟩, ⟨71,277,348⟩, ⟨72,126,198⟩, ⟨73,202,275⟩,
      ⟨74,265,339⟩, ⟨75,193,268⟩, ⟨76,203,279⟩, ⟨77,172,249⟩, ⟨78,224,302⟩, ⟨79,266,345⟩,
      ⟨80,153,233⟩, ⟨81,227,308⟩, ⟨82,192,274⟩, ⟨83,186,269⟩, ⟨84,178,262⟩, ⟨85,173,258⟩,
      ⟨86,151,237⟩, ⟨87,184,271⟩, ⟨88,129,217⟩, ⟨89,209,298⟩, ⟨90,140,230⟩, ⟨91,143,234⟩,
      ⟨92,158,250⟩, ⟨93,210,303⟩, ⟨94,239,333⟩, ⟨95,133,228⟩, ⟨96,221,317⟩, ⟨97,159,256⟩,
      ⟨98,125,223⟩, ⟨99,123,222⟩, ⟨100,141,241⟩, ⟨101,211,312⟩, ⟨102,145,247⟩, ⟨103,206,309⟩,
      ⟨104,238,342⟩, ⟨105,137,242⟩, ⟨106,204,310⟩, ⟨107,199,306⟩, ⟨108,219,327⟩, ⟨109,134,243⟩,
      ⟨110,150,260⟩, ⟨111,144,255⟩, ⟨112,149,261⟩, ⟨113,138,251⟩, ⟨114,216,330⟩, ⟨115,142,257⟩,
      ⟨116,213,329⟩, ⟨117,205,322⟩, ⟨118,135,253⟩, ⟨119,218,337⟩, ⟨120,212,332⟩],[],[⟨341,343⟩]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem certify113 : Certificate 0 7 113 0 2 :=
  ⟨plan113, MixedPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem big (t : ℕ) (lo : 2*7-4<t) (range : (70<t ∨ t≤14)) (bound : bounded 7 t) : Certificate 0 7 t 0 2 := by
  have cases : t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=72 ∨ t=73 ∨ t=74 ∨ t=76 ∨ t=77 ∨ t=78 ∨ t=80 ∨ t=81 ∨ t=82 ∨ t=84 ∨ t=85 ∨ t=86 ∨ t=88 ∨ t=89 ∨ t=90 ∨ t=92 ∨ t=93 ∨ t=94 ∨ t=97 ∨ t=98 ∨ t=101 ∨ t=102 ∨ t=105 ∨ t=106 ∨ t=109 ∨ t=113 := by
    simp only [bounded,seed] at bound
    split_ifs at bound <;> omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certify11
  · exact certify12
  · exact certify13
  · exact certify14
  · exact certify72
  · exact certify73
  · exact certify74
  · exact certify76
  · exact certify77
  · exact certify78
  · exact certify80
  · exact certify81
  · exact certify82
  · exact certify84
  · exact certify85
  · exact certify86
  · exact certify88
  · exact certify89
  · exact certify90
  · exact certify92
  · exact certify93
  · exact certify94
  · exact certify97
  · exact certify98
  · exact certify101
  · exact certify102
  · exact certify105
  · exact certify106
  · exact certify109
  · exact certify113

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

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H3]
  intro n ev hn inst w t q h eq region hh total exc hard
  subst w
  apply EvenMixed.Certificate.complete ev hn (Or.inl rfl) _ (Nat.zero_le _) hh total (by omega)
  apply EvenMixed.large_certificate (by decide) (by decide) _ (by omega)
  intro s hs reach bd
  exact EvenMixed.Width7.big s hs (by rcases reach with rfl | cap <;> omega) bd
