import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

-- Adapted from the merged proof of AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1.H1 (PR #110835 by @aliuyar1234): same argument with the constants changed (width 6, new certificate tables).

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

/- MixedPrefix6 -/
section
namespace TwoHams.MixedTable

private def prefix6 : ℕ → MixedPlan
  | 9 => ⟨[⟨6,23,29⟩, ⟨8,24,32⟩, ⟨9,19,28⟩, ⟨10,21,31⟩, ⟨11,22,33⟩, ⟨12,14,26⟩,
      ⟨13,17,30⟩, ⟨15,20,35⟩, ⟨16,18,34⟩],[],[⟨25,27⟩]⟩
  | 10 => ⟨[⟨6,30,36⟩, ⟨8,20,28⟩, ⟨9,25,34⟩, ⟨10,21,31⟩, ⟨11,22,33⟩, ⟨12,17,29⟩,
      ⟨13,24,37⟩, ⟨14,18,32⟩, ⟨15,23,38⟩, ⟨16,19,35⟩],[],[⟨26,27⟩]⟩
  | 11 => ⟨[⟨6,29,35⟩, ⟨8,26,34⟩, ⟨9,30,39⟩, ⟨10,21,31⟩, ⟨11,22,33⟩, ⟨12,28,40⟩,
      ⟨13,25,38⟩, ⟨14,27,41⟩, ⟨15,17,32⟩, ⟨16,20,36⟩, ⟨18,19,37⟩],[],[⟨23,24⟩]⟩
  | 12 => ⟨[⟨6,32,38⟩, ⟨8,26,34⟩, ⟨9,24,33⟩, ⟨10,20,30⟩, ⟨11,31,42⟩, ⟨12,16,28⟩,
      ⟨13,27,40⟩, ⟨14,29,43⟩, ⟨15,21,36⟩, ⟨17,22,39⟩, ⟨18,23,41⟩, ⟨19,25,44⟩],[],[⟨35,37⟩]⟩
  | 13 => ⟨[⟨6,35,41⟩, ⟨8,28,36⟩, ⟨9,30,39⟩, ⟨10,37,47⟩, ⟨11,21,32⟩, ⟨12,33,45⟩,
      ⟨13,31,44⟩, ⟨14,24,38⟩, ⟨15,19,34⟩, ⟨16,26,42⟩, ⟨17,29,46⟩, ⟨18,22,40⟩,
      ⟨20,23,43⟩],[],[⟨25,27⟩]⟩
  | 14 => ⟨[⟨6,31,37⟩, ⟨8,25,33⟩, ⟨9,23,32⟩, ⟨10,38,48⟩, ⟨11,36,47⟩, ⟨12,28,40⟩,
      ⟨13,22,35⟩, ⟨14,27,41⟩, ⟨15,34,49⟩, ⟨16,30,46⟩, ⟨17,26,43⟩, ⟨18,24,42⟩,
      ⟨19,20,39⟩, ⟨21,29,50⟩],[],[⟨44,45⟩]⟩
  | 15 => ⟨[⟨6,43,49⟩, ⟨8,30,38⟩, ⟨9,31,40⟩, ⟨10,27,37⟩, ⟨11,36,47⟩, ⟨12,39,51⟩,
      ⟨13,35,48⟩, ⟨14,32,46⟩, ⟨15,26,41⟩, ⟨16,28,44⟩, ⟨17,33,50⟩, ⟨18,24,42⟩,
      ⟨19,34,53⟩, ⟨20,25,45⟩, ⟨23,29,52⟩],[],[⟨21,22⟩]⟩
  | 16 => ⟨[⟨6,45,51⟩, ⟨8,48,56⟩, ⟨9,30,39⟩, ⟨10,26,36⟩, ⟨11,27,38⟩, ⟨12,40,52⟩,
      ⟨13,34,47⟩, ⟨14,41,55⟩, ⟨15,29,44⟩, ⟨16,37,53⟩, ⟨17,32,49⟩, ⟨18,24,42⟩,
      ⟨19,35,54⟩, ⟨20,23,43⟩, ⟨21,25,46⟩, ⟨22,28,50⟩],[],[⟨31,33⟩]⟩
  | 17 => ⟨[⟨6,45,51⟩, ⟨8,47,55⟩, ⟨9,33,42⟩, ⟨10,28,38⟩, ⟨11,46,57⟩, ⟨12,22,34⟩,
      ⟨13,39,52⟩, ⟨14,30,44⟩, ⟨15,17,32⟩, ⟨16,37,53⟩, ⟨18,40,58⟩, ⟨19,31,50⟩,
      ⟨20,36,56⟩, ⟨21,27,48⟩, ⟨23,26,49⟩, ⟨24,35,59⟩, ⟨25,29,54⟩],[],[⟨41,43⟩]⟩
  | 18 => ⟨[⟨6,54,60⟩, ⟨8,38,46⟩, ⟨9,36,45⟩, ⟨10,40,50⟩, ⟨11,44,55⟩, ⟨12,35,47⟩,
      ⟨13,48,61⟩, ⟨14,39,53⟩, ⟨15,27,42⟩, ⟨16,41,57⟩, ⟨17,32,49⟩, ⟨18,25,43⟩,
      ⟨21,31,52⟩, ⟨22,37,59⟩, ⟨23,28,51⟩, ⟨24,34,58⟩, ⟨26,30,56⟩, ⟨29,33,62⟩],[],[⟨19,20⟩]⟩
  | 19 => ⟨[⟨6,36,42⟩, ⟨8,57,65⟩, ⟨9,39,48⟩, ⟨10,46,56⟩, ⟨11,23,34⟩, ⟨12,38,50⟩,
      ⟨13,40,53⟩, ⟨14,16,30⟩, ⟨15,43,58⟩, ⟨17,37,54⟩, ⟨18,44,62⟩, ⟨19,45,64⟩,
      ⟨20,35,55⟩, ⟨21,26,47⟩, ⟨22,41,63⟩, ⟨24,25,49⟩, ⟨27,33,60⟩, ⟨28,31,59⟩,
      ⟨29,32,61⟩],[],[⟨51,52⟩]⟩
  | 20 => ⟨[⟨6,34,40⟩, ⟨8,44,52⟩, ⟨9,59,68⟩, ⟨10,51,61⟩, ⟨11,35,46⟩, ⟨12,43,55⟩,
      ⟨13,49,62⟩, ⟨14,42,56⟩, ⟨15,23,38⟩, ⟨16,47,63⟩, ⟨17,31,48⟩, ⟨18,27,45⟩,
      ⟨19,41,60⟩, ⟨20,33,53⟩, ⟨21,37,58⟩, ⟨22,32,54⟩, ⟨24,26,50⟩, ⟨25,39,64⟩,
      ⟨28,29,57⟩, ⟨30,36,66⟩],[],[⟨65,67⟩]⟩
  | 21 => ⟨[⟨6,42,48⟩, ⟨8,58,66⟩, ⟨9,54,63⟩, ⟨10,52,62⟩, ⟨11,33,44⟩, ⟨12,37,49⟩,
      ⟨13,32,45⟩, ⟨14,56,70⟩, ⟨15,50,65⟩, ⟨16,41,57⟩, ⟨17,38,55⟩, ⟨18,46,64⟩,
      ⟨20,40,60⟩, ⟨22,47,69⟩, ⟨23,28,51⟩, ⟨24,43,67⟩, ⟨25,34,59⟩, ⟨26,27,53⟩,
      ⟨29,39,68⟩, ⟨30,31,61⟩, ⟨35,36,71⟩],[],[⟨19,21⟩]⟩
  | 22 => ⟨[⟨6,38,44⟩, ⟨8,66,74⟩, ⟨9,43,52⟩, ⟨10,58,68⟩, ⟨11,56,67⟩, ⟨12,51,63⟩,
      ⟨13,33,46⟩, ⟨14,40,54⟩, ⟨15,42,57⟩, ⟨16,37,53⟩, ⟨17,45,62⟩, ⟨18,55,73⟩,
      ⟨19,28,47⟩, ⟨20,49,69⟩, ⟨21,50,71⟩, ⟨22,39,61⟩, ⟨23,41,64⟩, ⟨24,48,72⟩,
      ⟨27,32,59⟩, ⟨29,31,60⟩, ⟨30,35,65⟩, ⟨34,36,70⟩],[],[⟨25,26⟩]⟩
  | 23 => ⟨[⟨6,70,76⟩, ⟨8,51,59⟩, ⟨9,68,77⟩, ⟨10,42,52⟩, ⟨11,56,67⟩, ⟨12,23,35⟩,
      ⟨13,41,54⟩, ⟨14,48,62⟩, ⟨15,57,72⟩, ⟨16,49,65⟩, ⟨17,44,61⟩, ⟨18,19,37⟩,
      ⟨20,43,63⟩, ⟨21,50,71⟩, ⟨22,53,75⟩, ⟨24,31,55⟩, ⟨25,39,64⟩, ⟨26,47,73⟩,
      ⟨27,33,60⟩, ⟨28,30,58⟩, ⟨29,40,69⟩, ⟨32,34,66⟩, ⟨36,38,74⟩],[],[⟨45,46⟩]⟩
  | 24 => ⟨[⟨6,67,73⟩, ⟨8,43,51⟩, ⟨9,22,31⟩, ⟨10,36,46⟩, ⟨11,53,64⟩, ⟨12,63,75⟩,
      ⟨13,55,68⟩, ⟨14,60,74⟩, ⟨15,39,54⟩, ⟨16,33,49⟩, ⟨17,52,69⟩, ⟨18,47,65⟩,
      ⟨19,21,40⟩, ⟨20,58,78⟩, ⟨23,56,79⟩, ⟨24,37,61⟩, ⟨25,41,66⟩, ⟨26,44,70⟩,
      ⟨27,50,77⟩, ⟨28,48,76⟩, ⟨29,42,71⟩, ⟨30,32,62⟩, ⟨34,38,72⟩, ⟨35,45,80⟩],[],[⟨57,59⟩]⟩
  | 25 => ⟨[⟨6,41,47⟩, ⟨8,62,70⟩, ⟨9,24,33⟩, ⟨10,55,65⟩, ⟨11,38,49⟩, ⟨12,52,64⟩,
      ⟨13,37,50⟩, ⟨14,69,83⟩, ⟨15,60,75⟩, ⟨16,66,82⟩, ⟨17,22,39⟩, ⟨18,56,74⟩,
      ⟨19,54,73⟩, ⟨20,61,81⟩, ⟨21,42,63⟩, ⟨23,44,67⟩, ⟨25,53,78⟩, ⟨26,51,77⟩,
      ⟨27,31,58⟩, ⟨28,40,68⟩, ⟨29,43,72⟩, ⟨30,46,76⟩, ⟨32,48,80⟩, ⟨34,45,79⟩,
      ⟨35,36,71⟩],[],[⟨57,59⟩]⟩
  | 26 => ⟨[⟨6,43,49⟩, ⟨8,53,61⟩, ⟨9,77,86⟩, ⟨10,58,68⟩, ⟨11,62,73⟩, ⟨12,44,56⟩,
      ⟨13,70,83⟩, ⟨14,60,74⟩, ⟨15,64,79⟩, ⟨16,41,57⟩, ⟨17,23,40⟩, ⟨18,66,84⟩,
      ⟨19,48,67⟩, ⟨20,32,52⟩, ⟨21,55,76⟩, ⟨22,47,69⟩, ⟨24,54,78⟩, ⟨25,38,63⟩,
      ⟨26,59,85⟩, ⟨27,45,72⟩, ⟨28,37,65⟩, ⟨29,46,75⟩, ⟨30,50,80⟩, ⟨31,51,82⟩,
      ⟨35,36,71⟩, ⟨39,42,81⟩],[],[⟨33,34⟩]⟩
  | 27 => ⟨[⟨6,80,86⟩, ⟨8,29,37⟩, ⟨9,56,65⟩, ⟨10,48,58⟩, ⟨11,63,74⟩, ⟨12,71,83⟩,
      ⟨13,38,51⟩, ⟨14,45,59⟩, ⟨15,16,31⟩, ⟨17,49,66⟩, ⟨18,67,85⟩, ⟨19,53,72⟩,
      ⟨20,64,84⟩, ⟨21,60,81⟩, ⟨22,39,61⟩, ⟨23,55,78⟩, ⟨24,52,76⟩, ⟨25,62,87⟩,
      ⟨26,47,73⟩, ⟨27,30,57⟩, ⟨28,40,68⟩, ⟨32,50,82⟩, ⟨33,42,75⟩, ⟨34,54,88⟩,
      ⟨35,44,79⟩, ⟨36,41,77⟩, ⟨43,46,89⟩],[],[⟨69,70⟩]⟩
  | 28 => ⟨[⟨6,64,70⟩, ⟨8,79,87⟩, ⟨9,72,81⟩, ⟨10,78,88⟩, ⟨11,49,60⟩, ⟨12,53,65⟩,
      ⟨13,62,75⟩, ⟨14,44,58⟩, ⟨15,68,83⟩, ⟨16,61,77⟩, ⟨17,57,74⟩, ⟨18,30,48⟩,
      ⟨19,52,71⟩, ⟨20,66,86⟩, ⟨21,33,54⟩, ⟨22,69,91⟩, ⟨24,31,55⟩, ⟨26,59,85⟩,
      ⟨27,46,73⟩, ⟨28,35,63⟩, ⟨29,38,67⟩, ⟨32,50,82⟩, ⟨34,56,90⟩, ⟨36,40,76⟩,
      ⟨37,43,80⟩, ⟨39,45,84⟩, ⟨41,51,92⟩, ⟨42,47,89⟩],[],[⟨23,25⟩]⟩
  | 29 => ⟨[⟨6,61,67⟩, ⟨8,86,94⟩, ⟨9,45,54⟩, ⟨10,58,68⟩, ⟨11,71,82⟩, ⟨12,48,60⟩,
      ⟨13,57,70⟩, ⟨14,52,66⟩, ⟨15,74,89⟩, ⟨16,76,92⟩, ⟨17,18,35⟩, ⟨19,37,56⟩,
      ⟨20,65,85⟩, ⟨21,51,72⟩, ⟨22,73,95⟩, ⟨23,32,55⟩, ⟨24,69,93⟩, ⟨25,63,88⟩,
      ⟨26,49,75⟩, ⟨27,53,80⟩, ⟨28,31,59⟩, ⟨29,62,91⟩, ⟨30,34,64⟩, ⟨33,50,83⟩,
      ⟨36,42,78⟩, ⟨38,39,77⟩, ⟨40,47,87⟩, ⟨41,43,84⟩, ⟨44,46,90⟩],[],[⟨79,81⟩]⟩
  | 30 => ⟨[⟨6,86,92⟩, ⟨8,83,91⟩, ⟨9,20,29⟩, ⟨10,51,61⟩, ⟨11,69,80⟩, ⟨12,64,76⟩,
      ⟨13,85,98⟩, ⟨14,56,70⟩, ⟨15,60,75⟩, ⟨16,63,79⟩, ⟨17,72,89⟩, ⟨18,31,49⟩,
      ⟨19,62,81⟩, ⟨21,46,67⟩, ⟨22,37,59⟩, ⟨23,45,68⟩, ⟨24,71,95⟩, ⟨25,57,82⟩,
      ⟨26,39,65⟩, ⟨27,28,55⟩, ⟨30,66,96⟩, ⟨32,52,84⟩, ⟨33,40,73⟩, ⟨34,54,88⟩,
      ⟨35,58,93⟩, ⟨36,38,74⟩, ⟨41,53,94⟩, ⟨42,48,90⟩, ⟨43,44,87⟩, ⟨47,50,97⟩],[],[⟨77,78⟩]⟩
  | 31 => ⟨[⟨6,77,83⟩, ⟨8,80,88⟩, ⟨11,68,79⟩, ⟨12,40,52⟩, ⟨13,47,60⟩, ⟨14,35,49⟩,
      ⟨15,69,84⟩, ⟨16,65,81⟩, ⟨17,37,54⟩, ⟨18,39,57⟩, ⟨19,53,72⟩, ⟨20,62,82⟩,
      ⟨21,78,99⟩, ⟨22,73,95⟩, ⟨23,74,97⟩, ⟨24,61,85⟩, ⟨25,64,89⟩, ⟨26,44,70⟩,
      ⟨27,63,90⟩, ⟨28,66,94⟩, ⟨29,71,100⟩, ⟨30,56,86⟩, ⟨31,45,76⟩, ⟨32,43,75⟩,
      ⟨33,59,92⟩, ⟨34,67,101⟩, ⟨36,55,91⟩, ⟨38,58,96⟩, ⟨41,46,87⟩, ⟨42,51,93⟩,
      ⟨48,50,98⟩],[],[⟨9,10⟩]⟩
  | 32 => ⟨[⟨6,77,83⟩, ⟨8,94,102⟩, ⟨9,53,62⟩, ⟨10,60,70⟩, ⟨11,88,99⟩, ⟨12,73,85⟩,
      ⟨13,31,44⟩, ⟨14,87,101⟩, ⟨15,57,72⟩, ⟨16,81,97⟩, ⟨18,51,69⟩, ⟨20,56,76⟩,
      ⟨21,58,79⟩, ⟨22,49,71⟩, ⟨23,36,59⟩, ⟨24,68,92⟩, ⟨25,65,90⟩, ⟨26,78,104⟩,
      ⟨27,66,93⟩, ⟨28,47,75⟩, ⟨29,55,84⟩, ⟨30,50,80⟩, ⟨32,64,96⟩, ⟨33,67,100⟩,
      ⟨34,40,74⟩, ⟨35,63,98⟩, ⟨37,52,89⟩, ⟨38,48,86⟩, ⟨39,43,82⟩, ⟨41,54,95⟩,
      ⟨42,61,103⟩, ⟨45,46,91⟩],[],[⟨17,19⟩]⟩
  | 33 => ⟨[⟨6,60,66⟩, ⟨8,92,100⟩, ⟨9,49,58⟩, ⟨10,84,94⟩, ⟨11,80,91⟩, ⟨12,86,98⟩,
      ⟨13,82,95⟩, ⟨14,40,54⟩, ⟨15,78,93⟩, ⟨16,46,62⟩, ⟨17,55,72⟩, ⟨18,87,105⟩,
      ⟨19,77,96⟩, ⟨20,65,85⟩, ⟨21,29,50⟩, ⟨22,68,90⟩, ⟨23,76,99⟩, ⟨24,47,71⟩,
      ⟨25,64,89⟩, ⟨26,44,70⟩, ⟨27,30,57⟩, ⟨28,75,103⟩, ⟨31,43,74⟩, ⟨32,41,73⟩,
      ⟨33,34,67⟩, ⟨35,69,104⟩, ⟨36,52,88⟩, ⟨37,42,79⟩, ⟨38,59,97⟩, ⟨39,63,102⟩,
      ⟨45,61,106⟩, ⟨48,53,101⟩, ⟨51,56,107⟩],[],[⟨81,83⟩]⟩
  | 34 => ⟨[⟨6,104,110⟩, ⟨8,94,102⟩, ⟨9,60,69⟩, ⟨10,78,88⟩, ⟨11,79,90⟩, ⟨12,56,68⟩,
      ⟨13,39,52⟩, ⟨14,71,85⟩, ⟨15,51,66⟩, ⟨16,93,109⟩, ⟨17,84,101⟩, ⟨18,82,100⟩,
      ⟨19,31,50⟩, ⟨20,28,48⟩, ⟨21,77,98⟩, ⟨22,67,89⟩, ⟨23,40,63⟩, ⟨24,46,70⟩,
      ⟨25,74,99⟩, ⟨26,57,83⟩, ⟨27,80,107⟩, ⟨29,43,72⟩, ⟨30,62,92⟩, ⟨32,55,87⟩,
      ⟨33,64,97⟩, ⟨34,47,81⟩, ⟨35,73,108⟩, ⟨36,59,95⟩, ⟨37,49,86⟩, ⟨38,53,91⟩,
      ⟨41,65,106⟩, ⟨42,54,96⟩, ⟨44,61,105⟩, ⟨45,58,103⟩],[],[⟨75,76⟩]⟩
  | 35 => ⟨[⟨6,76,82⟩, ⟨8,43,51⟩, ⟨9,66,75⟩, ⟨10,74,84⟩, ⟨11,97,108⟩, ⟨12,38,50⟩,
      ⟨13,99,112⟩, ⟨14,89,103⟩, ⟨15,86,101⟩, ⟨16,65,81⟩, ⟨17,20,37⟩, ⟨18,73,91⟩,
      ⟨19,87,106⟩, ⟨21,88,109⟩, ⟨22,31,53⟩, ⟨23,67,90⟩, ⟨24,59,83⟩, ⟨25,71,96⟩,
      ⟨26,54,80⟩, ⟨27,41,68⟩, ⟨28,85,113⟩, ⟨29,64,93⟩, ⟨30,40,70⟩, ⟨32,60,92⟩,
      ⟨33,69,102⟩, ⟨34,61,95⟩, ⟨35,42,77⟩, ⟨36,62,98⟩, ⟨39,72,111⟩, ⟨44,63,107⟩,
      ⟨45,55,100⟩, ⟨46,48,94⟩, ⟨47,57,104⟩, ⟨49,56,105⟩, ⟨52,58,110⟩],[],[⟨78,79⟩]⟩
  | 36 => ⟨[⟨6,85,91⟩, ⟨8,103,111⟩, ⟨9,73,82⟩, ⟨10,24,34⟩, ⟨11,45,56⟩, ⟨12,48,60⟩,
      ⟨13,86,99⟩, ⟨14,63,77⟩, ⟨15,17,32⟩, ⟨16,93,109⟩, ⟨18,90,108⟩, ⟨19,69,88⟩,
      ⟨20,59,79⟩, ⟨21,66,87⟩, ⟨22,70,92⟩, ⟨23,57,80⟩, ⟨25,46,71⟩, ⟨26,78,104⟩,
      ⟨27,83,110⟩, ⟨28,84,112⟩, ⟨29,72,101⟩, ⟨30,75,105⟩, ⟨31,67,98⟩, ⟨33,62,95⟩,
      ⟨35,81,116⟩, ⟨36,58,94⟩, ⟨37,76,113⟩, ⟨38,68,106⟩, ⟨39,61,100⟩, ⟨40,49,89⟩,
      ⟨41,74,115⟩, ⟨42,65,107⟩, ⟨43,54,97⟩, ⟨44,52,96⟩, ⟨47,55,102⟩, ⟨50,64,114⟩],[],[⟨51,53⟩]⟩
  | 37 => ⟨[⟨6,99,105⟩, ⟨8,101,109⟩, ⟨9,51,60⟩, ⟨10,59,69⟩, ⟨11,104,115⟩, ⟨12,84,96⟩,
      ⟨13,78,91⟩, ⟨14,56,70⟩, ⟨15,93,108⟩, ⟨16,87,103⟩, ⟨17,73,90⟩, ⟨18,65,83⟩,
      ⟨19,38,57⟩, ⟨20,46,66⟩, ⟨21,86,107⟩, ⟨22,27,49⟩, ⟨23,30,53⟩, ⟨24,89,113⟩,
      ⟨25,55,80⟩, ⟨26,74,100⟩, ⟨28,82,110⟩, ⟨29,77,106⟩, ⟨31,63,94⟩, ⟨32,44,76⟩,
      ⟨33,52,85⟩, ⟨34,58,92⟩, ⟨35,79,114⟩, ⟨36,75,111⟩, ⟨37,61,98⟩, ⟨39,42,81⟩,
      ⟨40,62,102⟩, ⟨41,71,112⟩, ⟨43,45,88⟩, ⟨47,72,119⟩, ⟨48,68,116⟩, ⟨50,67,117⟩,
      ⟨54,64,118⟩],[],[⟨95,97⟩]⟩
  | 38 => ⟨[⟨6,62,68⟩, ⟨8,107,115⟩, ⟨9,72,81⟩, ⟨10,17,27⟩, ⟨11,106,117⟩, ⟨12,38,50⟩,
      ⟨13,18,31⟩, ⟨14,83,97⟩, ⟨15,60,75⟩, ⟨16,76,92⟩, ⟨19,102,121⟩, ⟨20,84,104⟩,
      ⟨21,70,91⟩, ⟨22,96,118⟩, ⟨23,55,78⟩, ⟨24,95,119⟩, ⟨25,80,105⟩, ⟨26,59,85⟩,
      ⟨28,86,114⟩, ⟨29,71,100⟩, ⟨30,57,87⟩, ⟨32,66,98⟩, ⟨33,46,79⟩, ⟨34,82,116⟩,
      ⟨35,77,112⟩, ⟨36,67,103⟩, ⟨37,51,88⟩, ⟨39,74,113⟩, ⟨40,54,94⟩, ⟨41,52,93⟩,
      ⟨42,69,111⟩, ⟨43,56,99⟩, ⟨44,65,109⟩, ⟨45,63,108⟩, ⟨47,73,120⟩, ⟨48,53,101⟩,
      ⟨49,61,110⟩, ⟨58,64,122⟩],[],[⟨89,90⟩]⟩
  | 39 => ⟨[⟨6,97,103⟩, ⟨8,73,81⟩, ⟨9,46,55⟩, ⟨10,91,101⟩, ⟨11,105,116⟩, ⟨12,42,54⟩,
      ⟨13,112,125⟩, ⟨14,78,92⟩, ⟨15,85,100⟩, ⟨16,86,102⟩, ⟨17,31,48⟩, ⟨18,104,122⟩,
      ⟨19,89,108⟩, ⟨20,60,80⟩, ⟨21,88,109⟩, ⟨22,76,98⟩, ⟨23,72,95⟩, ⟨24,96,120⟩,
      ⟨25,45,70⟩, ⟨26,61,87⟩, ⟨27,41,68⟩, ⟨28,56,84⟩, ⟨29,64,93⟩, ⟨30,83,113⟩,
      ⟨32,75,107⟩, ⟨33,57,90⟩, ⟨36,82,118⟩, ⟨37,69,106⟩, ⟨38,77,115⟩, ⟨39,71,110⟩,
      ⟨40,59,99⟩, ⟨43,51,94⟩, ⟨44,79,123⟩, ⟨47,67,114⟩, ⟨49,62,111⟩, ⟨50,74,124⟩,
      ⟨52,65,117⟩, ⟨53,66,119⟩, ⟨58,63,121⟩],[],[⟨34,35⟩]⟩
  | 40 => ⟨[⟨6,96,102⟩, ⟨8,66,74⟩, ⟨9,114,123⟩, ⟨10,76,86⟩, ⟨11,113,124⟩, ⟨12,92,104⟩,
      ⟨13,88,101⟩, ⟨14,56,70⟩, ⟨15,97,112⟩, ⟨16,43,59⟩, ⟨17,98,115⟩, ⟨18,82,100⟩,
      ⟨19,29,48⟩, ⟨20,55,75⟩, ⟨21,25,46⟩, ⟨22,106,128⟩, ⟨23,57,80⟩, ⟨24,93,117⟩,
      ⟨26,53,79⟩, ⟨27,83,110⟩, ⟨28,90,118⟩, ⟨30,65,95⟩, ⟨31,89,120⟩, ⟨32,52,84⟩,
      ⟨33,78,111⟩, ⟨34,73,107⟩, ⟨35,81,116⟩, ⟨36,91,127⟩, ⟨37,62,99⟩, ⟨38,49,87⟩,
      ⟨39,64,103⟩, ⟨40,85,125⟩, ⟨41,68,109⟩, ⟨42,77,119⟩, ⟨44,50,94⟩, ⟨45,63,108⟩,
      ⟨47,58,105⟩, ⟨51,71,122⟩, ⟨54,72,126⟩, ⟨60,61,121⟩],[],[⟨67,69⟩]⟩
  | 41 => ⟨[⟨6,80,86⟩, ⟨8,105,113⟩, ⟨9,116,125⟩, ⟨10,77,87⟩, ⟨11,89,100⟩, ⟨12,78,90⟩,
      ⟨13,108,121⟩, ⟨14,88,102⟩, ⟨15,97,112⟩, ⟨16,50,66⟩, ⟨17,101,118⟩, ⟨18,106,124⟩,
      ⟨19,109,128⟩, ⟨20,49,69⟩, ⟨21,71,92⟩, ⟨22,40,62⟩, ⟨23,56,79⟩, ⟨24,99,123⟩,
      ⟨25,43,68⟩, ⟨26,103,129⟩, ⟨27,54,81⟩, ⟨28,83,111⟩, ⟨29,91,120⟩, ⟨30,55,85⟩,
      ⟨31,41,72⟩, ⟨32,63,95⟩, ⟨33,84,117⟩, ⟨34,96,130⟩, ⟨35,47,82⟩, ⟨36,58,94⟩,
      ⟨37,61,98⟩, ⟨38,93,131⟩, ⟨39,75,114⟩, ⟨42,65,107⟩, ⟨44,60,104⟩, ⟨45,70,115⟩,
      ⟨46,64,110⟩, ⟨48,74,122⟩, ⟨51,76,127⟩, ⟨52,67,119⟩, ⟨53,73,126⟩],[],[⟨57,59⟩]⟩
  | 42 => ⟨[⟨6,67,73⟩, ⟨8,105,113⟩, ⟨9,106,115⟩, ⟨10,114,124⟩, ⟨11,51,62⟩, ⟨12,35,47⟩,
      ⟨13,80,93⟩, ⟨14,86,100⟩, ⟨15,103,118⟩, ⟨16,61,77⟩, ⟨17,66,83⟩, ⟨18,36,54⟩,
      ⟨19,41,60⟩, ⟨20,43,63⟩, ⟨21,70,91⟩, ⟨22,88,110⟩, ⟨23,102,125⟩, ⟨24,99,123⟩,
      ⟨25,87,112⟩, ⟨26,82,108⟩, ⟨27,104,131⟩, ⟨28,53,81⟩, ⟨29,92,121⟩, ⟨30,97,127⟩,
      ⟨31,76,107⟩, ⟨32,101,133⟩, ⟨33,96,129⟩, ⟨34,64,98⟩, ⟨37,79,116⟩, ⟨38,94,132⟩,
      ⟨39,46,85⟩, ⟨40,69,109⟩, ⟨42,78,120⟩, ⟨44,84,128⟩, ⟨45,50,95⟩, ⟨48,71,119⟩,
      ⟨49,68,117⟩, ⟨52,74,126⟩, ⟨55,56,111⟩, ⟨57,65,122⟩, ⟨58,72,130⟩, ⟨59,75,134⟩],[],[⟨89,90⟩]⟩
  | 43 => ⟨[⟨6,101,107⟩, ⟨8,121,129⟩, ⟨9,116,125⟩, ⟨10,73,83⟩, ⟨11,104,115⟩, ⟨12,32,44⟩,
      ⟨13,51,64⟩, ⟨14,122,136⟩, ⟨15,54,69⟩, ⟨16,74,90⟩, ⟨19,79,98⟩, ⟨20,91,111⟩,
      ⟨21,85,106⟩, ⟨22,70,92⟩, ⟨23,95,118⟩, ⟨24,78,102⟩, ⟨25,110,135⟩, ⟨26,62,88⟩,
      ⟨27,45,72⟩, ⟨28,75,103⟩, ⟨29,76,105⟩, ⟨30,97,127⟩, ⟨31,100,131⟩, ⟨33,81,114⟩,
      ⟨34,94,128⟩, ⟨35,58,93⟩, ⟨36,84,120⟩, ⟨37,43,80⟩, ⟨38,99,137⟩, ⟨39,87,126⟩,
      ⟨40,56,96⟩, ⟨41,89,130⟩, ⟨42,82,124⟩, ⟨46,77,123⟩, ⟨47,65,112⟩, ⟨48,86,134⟩,
      ⟨49,68,117⟩, ⟨50,63,113⟩, ⟨52,57,109⟩, ⟨53,55,108⟩, ⟨59,60,119⟩, ⟨61,71,132⟩,
      ⟨66,67,133⟩],[],[⟨17,18⟩]⟩
  | 44 => ⟨[⟨6,134,140⟩, ⟨8,128,136⟩, ⟨9,123,132⟩, ⟨10,88,98⟩, ⟨11,96,107⟩, ⟨12,87,99⟩,
      ⟨13,51,64⟩, ⟨14,100,114⟩, ⟨15,27,42⟩, ⟨16,119,135⟩, ⟨17,46,63⟩, ⟨18,103,121⟩,
      ⟨19,76,95⟩, ⟨20,82,102⟩, ⟨21,97,118⟩, ⟨22,117,139⟩, ⟨23,83,106⟩, ⟨24,101,125⟩,
      ⟨25,35,60⟩, ⟨26,66,92⟩, ⟨28,65,93⟩, ⟨29,75,104⟩, ⟨30,80,110⟩, ⟨31,58,89⟩,
      ⟨32,90,122⟩, ⟨33,78,111⟩, ⟨34,71,105⟩, ⟨36,72,108⟩, ⟨37,48,85⟩, ⟨38,39,77⟩,
      ⟨40,91,131⟩, ⟨41,45,86⟩, ⟨43,73,116⟩, ⟨44,94,138⟩, ⟨47,79,126⟩, ⟨49,84,133⟩,
      ⟨50,74,124⟩, ⟨52,68,120⟩, ⟨53,59,112⟩, ⟨54,55,109⟩, ⟨56,81,137⟩, ⟨57,70,127⟩,
      ⟨61,69,130⟩, ⟨62,67,129⟩],[],[⟨113,115⟩]⟩
  | 45 => ⟨[⟨6,112,118⟩, ⟨8,128,136⟩, ⟨9,76,85⟩, ⟨10,46,56⟩, ⟨11,120,131⟩, ⟨12,59,71⟩,
      ⟨13,108,121⟩, ⟨14,69,83⟩, ⟨15,91,106⟩, ⟨16,125,141⟩, ⟨17,64,81⟩, ⟨18,109,127⟩,
      ⟨19,96,115⟩, ⟨20,113,133⟩, ⟨21,93,114⟩, ⟨22,89,111⟩, ⟨23,117,140⟩, ⟨24,102,126⟩,
      ⟨25,105,130⟩, ⟨26,42,68⟩, ⟨27,107,134⟩, ⟨28,67,95⟩, ⟨29,63,92⟩, ⟨30,43,73⟩,
      ⟨31,41,72⟩, ⟨32,78,110⟩, ⟨33,70,103⟩, ⟨34,65,99⟩, ⟨35,88,123⟩, ⟨36,51,87⟩,
      ⟨37,98,135⟩, ⟨38,86,124⟩, ⟨39,100,139⟩, ⟨40,61,101⟩, ⟨44,94,138⟩, ⟨45,74,119⟩,
      ⟨47,57,104⟩, ⟨48,49,97⟩, ⟨50,66,116⟩, ⟨52,80,132⟩, ⟨53,90,143⟩, ⟨54,75,129⟩,
      ⟨55,82,137⟩, ⟨58,84,142⟩, ⟨60,62,122⟩],[],[⟨77,79⟩]⟩
  | 46 => ⟨[⟨6,105,111⟩, ⟨8,98,106⟩, ⟨9,114,123⟩, ⟨10,74,84⟩, ⟨11,104,115⟩, ⟨12,133,145⟩,
      ⟨13,124,137⟩, ⟨14,95,109⟩, ⟨15,131,146⟩, ⟨16,92,108⟩, ⟨17,99,116⟩, ⟨18,32,50⟩,
      ⟨19,35,54⟩, ⟨20,102,122⟩, ⟨21,117,138⟩, ⟨22,75,97⟩, ⟨23,120,143⟩, ⟨24,88,112⟩,
      ⟨25,62,87⟩, ⟨26,47,73⟩, ⟨27,100,127⟩, ⟨28,31,59⟩, ⟨29,72,101⟩, ⟨30,91,121⟩,
      ⟨33,103,136⟩, ⟨34,51,85⟩, ⟨36,77,113⟩, ⟨37,43,80⟩, ⟨38,81,119⟩, ⟨39,93,132⟩,
      ⟨40,89,129⟩, ⟨41,94,135⟩, ⟨42,65,107⟩, ⟨44,46,90⟩, ⟨45,96,141⟩, ⟨48,78,126⟩,
      ⟨49,79,128⟩, ⟨52,66,118⟩, ⟨53,57,110⟩, ⟨55,70,125⟩, ⟨56,83,139⟩, ⟨58,86,144⟩,
      ⟨60,82,142⟩, ⟨61,69,130⟩, ⟨63,71,134⟩, ⟨64,76,140⟩],[],[⟨67,68⟩]⟩
  | 47 => ⟨[⟨6,140,146⟩, ⟨8,81,89⟩, ⟨9,127,136⟩, ⟨10,131,141⟩, ⟨11,80,91⟩, ⟨12,94,106⟩,
      ⟨13,100,113⟩, ⟨14,53,67⟩, ⟨15,101,116⟩, ⟨16,133,149⟩, ⟨17,62,79⟩, ⟨18,117,135⟩,
      ⟨19,26,45⟩, ⟨20,102,122⟩, ⟨21,108,129⟩, ⟨22,123,145⟩, ⟨23,114,137⟩, ⟨24,86,110⟩,
      ⟨25,109,134⟩, ⟨27,85,112⟩, ⟨28,56,84⟩, ⟨29,59,88⟩, ⟨30,118,148⟩, ⟨31,34,65⟩,
      ⟨32,72,104⟩, ⟨33,87,120⟩, ⟨35,76,111⟩, ⟨36,71,107⟩, ⟨37,58,95⟩, ⟨38,92,130⟩,
      ⟨39,103,142⟩, ⟨40,43,83⟩, ⟨41,64,105⟩, ⟨42,90,132⟩, ⟨44,49,93⟩, ⟨46,75,121⟩,
      ⟨47,77,124⟩, ⟨48,96,144⟩, ⟨50,97,147⟩, ⟨51,68,119⟩, ⟨52,63,115⟩, ⟨54,74,128⟩,
      ⟨55,70,125⟩, ⟨57,69,126⟩, ⟨60,78,138⟩, ⟨61,82,143⟩, ⟨66,73,139⟩],[],[⟨98,99⟩]⟩
  | 48 => ⟨[⟨6,122,128⟩, ⟨8,89,97⟩, ⟨9,57,66⟩, ⟨10,134,144⟩, ⟨11,107,118⟩, ⟨12,124,136⟩,
      ⟨13,114,127⟩, ⟨14,112,126⟩, ⟨15,96,111⟩, ⟨16,87,103⟩, ⟨17,92,109⟩, ⟨18,65,83⟩,
      ⟨19,120,139⟩, ⟨20,117,137⟩, ⟨21,72,93⟩, ⟨22,58,80⟩, ⟨23,56,79⟩, ⟨24,123,147⟩,
      ⟨25,91,116⟩, ⟨26,106,132⟩, ⟨27,41,68⟩, ⟨28,76,104⟩, ⟨29,121,150⟩, ⟨30,108,138⟩,
      ⟨31,102,133⟩, ⟨32,98,130⟩, ⟨33,48,81⟩, ⟨34,50,84⟩, ⟨35,42,77⟩, ⟨36,95,131⟩,
      ⟨37,88,125⟩, ⟨38,40,78⟩, ⟨39,71,110⟩, ⟨43,99,142⟩, ⟨44,75,119⟩, ⟨45,55,100⟩,
      ⟨46,94,140⟩, ⟨47,101,148⟩, ⟨49,64,113⟩, ⟨51,54,105⟩, ⟨52,63,115⟩, ⟨53,90,143⟩,
      ⟨59,86,145⟩, ⟨60,69,129⟩, ⟨61,85,146⟩, ⟨62,73,135⟩, ⟨67,74,141⟩, ⟨70,82,152⟩],[],[⟨149,151⟩]⟩
  | 49 => ⟨[⟨6,62,68⟩, ⟨8,132,140⟩, ⟨9,82,91⟩, ⟨10,138,148⟩, ⟨11,93,104⟩, ⟨12,143,155⟩,
      ⟨13,134,147⟩, ⟨14,56,70⟩, ⟨15,90,105⟩, ⟨16,83,99⟩, ⟨17,119,136⟩, ⟨18,92,110⟩,
      ⟨19,77,96⟩, ⟨20,100,120⟩, ⟨21,124,145⟩, ⟨22,64,86⟩, ⟨23,129,152⟩, ⟨24,109,133⟩,
      ⟨26,128,154⟩, ⟨28,80,108⟩, ⟨29,58,87⟩, ⟨30,85,115⟩, ⟨31,113,144⟩, ⟨32,118,150⟩,
      ⟨33,94,127⟩, ⟨34,103,137⟩, ⟨35,107,142⟩, ⟨36,66,102⟩, ⟨37,114,151⟩, ⟨38,79,117⟩,
      ⟨39,67,106⟩, ⟨40,55,95⟩, ⟨41,89,130⟩, ⟨42,111,153⟩, ⟨43,69,112⟩, ⟨44,57,101⟩,
      ⟨45,71,116⟩, ⟨46,52,98⟩, ⟨47,76,123⟩, ⟨48,73,121⟩, ⟨49,97,146⟩, ⟨50,75,125⟩,
      ⟨51,88,139⟩, ⟨53,78,131⟩, ⟨54,72,126⟩, ⟨59,63,122⟩, ⟨60,81,141⟩, ⟨61,74,135⟩,
      ⟨65,84,149⟩],[],[⟨25,27⟩]⟩
  | 50 => ⟨[⟨6,112,118⟩, ⟨8,90,98⟩, ⟨9,111,120⟩, ⟨10,119,129⟩, ⟨11,48,59⟩, ⟨12,89,101⟩,
      ⟨13,108,121⟩, ⟨14,134,148⟩, ⟨15,80,95⟩, ⟨16,125,141⟩, ⟨17,27,44⟩, ⟨18,34,52⟩,
      ⟨19,139,158⟩, ⟨20,104,124⟩, ⟨21,106,127⟩, ⟨22,92,114⟩, ⟨23,132,155⟩, ⟨24,102,126⟩,
      ⟨25,63,88⟩, ⟨26,77,103⟩, ⟨28,123,151⟩, ⟨29,84,113⟩, ⟨30,55,85⟩, ⟨31,107,138⟩,
      ⟨32,122,154⟩, ⟨33,54,87⟩, ⟨35,110,145⟩, ⟨36,37,73⟩, ⟨38,62,100⟩, ⟨39,94,133⟩,
      ⟨40,41,81⟩, ⟨42,105,147⟩, ⟨43,109,152⟩, ⟨45,86,131⟩, ⟨46,71,117⟩, ⟨47,68,115⟩,
      ⟨49,67,116⟩, ⟨50,99,149⟩, ⟨51,91,142⟩, ⟨53,93,146⟩, ⟨56,97,153⟩, ⟨57,83,140⟩,
      ⟨58,70,128⟩, ⟨60,96,156⟩, ⟨61,69,130⟩, ⟨64,79,143⟩, ⟨65,72,137⟩, ⟨66,78,144⟩,
      ⟨74,76,150⟩, ⟨75,82,157⟩],[],[⟨135,136⟩]⟩
  | 51 => ⟨[⟨6,155,161⟩, ⟨8,114,122⟩, ⟨9,131,140⟩, ⟨10,72,82⟩, ⟨11,107,118⟩, ⟨12,138,150⟩,
      ⟨13,117,130⟩, ⟨14,44,58⟩, ⟨15,80,95⟩, ⟨16,100,116⟩, ⟨17,134,151⟩, ⟨18,75,93⟩,
      ⟨19,96,115⟩, ⟨20,124,144⟩, ⟨21,83,104⟩, ⟨22,125,147⟩, ⟨23,76,99⟩, ⟨24,133,157⟩,
      ⟨25,112,137⟩, ⟨26,103,129⟩, ⟨27,132,159⟩, ⟨28,50,78⟩, ⟨29,110,139⟩, ⟨30,105,135⟩,
      ⟨31,111,142⟩, ⟨32,60,92⟩, ⟨33,120,153⟩, ⟨34,47,81⟩, ⟨35,49,84⟩, ⟨36,113,149⟩,
      ⟨37,64,101⟩, ⟨38,108,146⟩, ⟨39,59,98⟩, ⟨40,79,119⟩, ⟨41,87,128⟩, ⟨42,106,148⟩,
      ⟨43,45,88⟩, ⟨46,77,123⟩, ⟨48,61,109⟩, ⟨51,94,145⟩, ⟨52,102,154⟩, ⟨53,68,121⟩,
      ⟨54,89,143⟩, ⟨55,97,152⟩, ⟨56,85,141⟩, ⟨57,69,126⟩, ⟨62,65,127⟩, ⟨63,73,136⟩,
      ⟨66,90,156⟩, ⟨67,91,158⟩, ⟨74,86,160⟩],[],[⟨70,71⟩]⟩
  | 52 => ⟨[⟨6,31,37⟩, ⟨8,82,90⟩, ⟨9,145,154⟩, ⟨10,148,158⟩, ⟨11,73,84⟩, ⟨12,68,80⟩,
      ⟨13,126,139⟩, ⟨14,105,119⟩, ⟨15,70,85⟩, ⟨16,117,133⟩, ⟨17,92,109⟩, ⟨18,97,115⟩,
      ⟨19,124,143⟩, ⟨20,130,150⟩, ⟨21,142,163⟩, ⟨22,76,98⟩, ⟨23,121,144⟩, ⟨24,125,149⟩,
      ⟨25,106,131⟩, ⟨26,138,164⟩, ⟨27,108,135⟩, ⟨28,86,114⟩, ⟨29,62,91⟩, ⟨30,59,89⟩,
      ⟨32,127,159⟩, ⟨33,113,146⟩, ⟨34,95,129⟩, ⟨35,112,147⟩, ⟨36,58,94⟩, ⟨38,102,140⟩,
      ⟨39,61,100⟩, ⟨40,116,156⟩, ⟨41,120,161⟩, ⟨42,111,153⟩, ⟨43,93,136⟩, ⟨44,74,118⟩,
      ⟨45,83,128⟩, ⟨46,57,103⟩, ⟨47,49,96⟩, ⟨48,104,152⟩, ⟨50,60,110⟩, ⟨51,81,132⟩,
      ⟨52,71,123⟩, ⟨53,107,160⟩, ⟨54,101,155⟩, ⟨55,67,122⟩, ⟨56,78,134⟩, ⟨63,99,162⟩,
      ⟨64,87,151⟩, ⟨65,72,137⟩, ⟨66,75,141⟩, ⟨69,88,157⟩],[],[⟨77,79⟩]⟩
  | 53 => ⟨[⟨6,80,86⟩, ⟨8,49,57⟩, ⟨9,119,128⟩, ⟨10,143,153⟩, ⟨11,36,47⟩, ⟨12,133,145⟩,
      ⟨13,61,74⟩, ⟨14,122,136⟩, ⟨15,100,115⟩, ⟨16,107,123⟩, ⟨17,89,106⟩, ⟨18,134,152⟩,
      ⟨19,131,150⟩, ⟨20,90,110⟩, ⟨21,96,117⟩, ⟨22,116,138⟩, ⟨23,82,105⟩, ⟨24,141,165⟩,
      ⟨25,29,54⟩, ⟨26,114,140⟩, ⟨27,137,164⟩, ⟨28,67,95⟩, ⟨30,130,160⟩, ⟨31,45,76⟩,
      ⟨32,126,158⟩, ⟨33,87,120⟩, ⟨34,59,93⟩, ⟨35,111,146⟩, ⟨37,98,135⟩, ⟨38,109,147⟩,
      ⟨39,58,97⟩, ⟨40,84,124⟩, ⟨41,103,144⟩, ⟨42,83,125⟩, ⟨43,113,156⟩, ⟨44,68,112⟩,
      ⟨46,75,121⟩, ⟨48,79,127⟩, ⟨50,92,142⟩, ⟨51,81,132⟩, ⟨52,102,154⟩, ⟨53,108,161⟩,
      ⟨55,63,118⟩, ⟨56,73,129⟩, ⟨60,88,148⟩, ⟨62,104,166⟩, ⟨64,99,163⟩, ⟨65,94,159⟩,
      ⟨66,101,167⟩, ⟨69,70,139⟩, ⟨71,91,162⟩, ⟨72,85,157⟩, ⟨77,78,155⟩],[],[⟨149,151⟩]⟩
  | 54 => ⟨[⟨6,148,154⟩, ⟨8,88,96⟩, ⟨9,68,77⟩, ⟨10,76,86⟩, ⟨11,155,166⟩, ⟨12,126,138⟩,
      ⟨13,128,141⟩, ⟨14,116,130⟩, ⟨15,112,127⟩, ⟨16,142,158⟩, ⟨17,57,74⟩, ⟨18,151,169⟩,
      ⟨19,103,122⟩, ⟨20,143,163⟩, ⟨21,119,140⟩, ⟨22,114,136⟩, ⟨23,95,118⟩, ⟨24,137,161⟩,
      ⟨25,98,123⟩, ⟨26,64,90⟩, ⟨27,129,156⟩, ⟨28,59,87⟩, ⟨29,75,104⟩, ⟨30,94,124⟩,
      ⟨31,131,162⟩, ⟨32,120,152⟩, ⟨33,99,132⟩, ⟨34,45,79⟩, ⟨35,54,89⟩, ⟨36,72,108⟩,
      ⟨37,97,134⟩, ⟨38,121,159⟩, ⟨39,107,146⟩, ⟨40,69,109⟩, ⟨41,106,147⟩, ⟨42,83,125⟩,
      ⟨46,71,117⟩, ⟨47,110,157⟩, ⟨48,91,139⟩, ⟨49,51,100⟩, ⟨50,85,135⟩, ⟨52,63,115⟩,
      ⟨53,111,164⟩, ⟨55,113,168⟩, ⟨56,93,149⟩, ⟨58,102,160⟩, ⟨60,73,133⟩, ⟨61,92,153⟩,
      ⟨62,82,144⟩, ⟨65,105,170⟩, ⟨66,101,167⟩, ⟨67,78,145⟩, ⟨70,80,150⟩, ⟨81,84,165⟩],[],[⟨43,44⟩]⟩
  | 55 => ⟨[⟨6,164,170⟩, ⟨8,150,158⟩, ⟨9,104,113⟩, ⟨10,64,74⟩, ⟨11,68,79⟩, ⟨12,134,146⟩,
      ⟨13,143,156⟩, ⟨14,130,144⟩, ⟨15,147,162⟩, ⟨16,103,119⟩, ⟨17,155,172⟩, ⟨18,88,106⟩,
      ⟨19,142,161⟩, ⟨20,129,149⟩, ⟨21,87,108⟩, ⟨22,75,97⟩, ⟨23,102,125⟩, ⟨24,116,140⟩,
      ⟨25,141,166⟩, ⟨26,107,133⟩, ⟨27,112,139⟩, ⟨28,35,63⟩, ⟨29,99,128⟩, ⟨30,115,145⟩,
      ⟨33,126,159⟩, ⟨34,56,90⟩, ⟨36,95,131⟩, ⟨37,117,154⟩, ⟨38,84,122⟩, ⟨39,85,124⟩,
      ⟨40,92,132⟩, ⟨41,55,96⟩, ⟨42,118,160⟩, ⟨43,109,152⟩, ⟨44,121,165⟩, ⟨45,65,110⟩,
      ⟨46,48,94⟩, ⟨47,91,138⟩, ⟨49,120,169⟩, ⟨50,61,111⟩, ⟨51,76,127⟩, ⟨52,62,114⟩,
      ⟨53,83,136⟩, ⟨54,69,123⟩, ⟨57,80,137⟩, ⟨58,77,135⟩, ⟨59,89,148⟩, ⟨60,93,153⟩,
      ⟨66,105,171⟩, ⟨67,100,167⟩, ⟨70,98,168⟩, ⟨71,86,157⟩, ⟨72,101,173⟩, ⟨73,78,151⟩,
      ⟨81,82,163⟩],[],[⟨31,32⟩]⟩
  | 56 => ⟨[⟨6,77,83⟩, ⟨8,146,154⟩, ⟨9,108,117⟩, ⟨10,137,147⟩, ⟨11,109,120⟩, ⟨12,159,171⟩,
      ⟨13,52,65⟩, ⟨14,121,135⟩, ⟨15,150,165⟩, ⟨16,58,74⟩, ⟨17,144,161⟩, ⟨18,93,111⟩,
      ⟨19,50,69⟩, ⟨20,155,175⟩, ⟨21,86,107⟩, ⟨22,37,59⟩, ⟨23,81,104⟩, ⟨24,119,143⟩,
      ⟨25,148,173⟩, ⟨26,138,164⟩, ⟨27,112,139⟩, ⟨28,102,130⟩, ⟨29,129,158⟩, ⟨30,88,118⟩,
      ⟨31,48,79⟩, ⟨32,100,132⟩, ⟨33,94,127⟩, ⟨34,80,114⟩, ⟨35,131,166⟩, ⟨36,140,176⟩,
      ⟨38,90,128⟩, ⟨39,124,163⟩, ⟨40,85,125⟩, ⟨41,95,136⟩, ⟨42,91,133⟩, ⟨43,106,149⟩,
      ⟨44,116,160⟩, ⟨45,60,105⟩, ⟨46,96,142⟩, ⟨47,76,123⟩, ⟨49,92,141⟩, ⟨51,101,152⟩,
      ⟨53,103,156⟩, ⟨54,56,110⟩, ⟨55,67,122⟩, ⟨57,115,172⟩, ⟨61,113,174⟩, ⟨62,64,126⟩,
      ⟨63,82,145⟩, ⟨66,68,134⟩, ⟨70,98,168⟩, ⟨71,99,170⟩, ⟨72,97,169⟩, ⟨73,84,157⟩,
      ⟨75,87,162⟩, ⟨78,89,167⟩],[],[⟨151,153⟩]⟩
  | 57 => ⟨[⟨6,141,147⟩, ⟨8,159,167⟩, ⟨9,144,153⟩, ⟨10,151,161⟩, ⟨11,149,160⟩, ⟨12,100,112⟩,
      ⟨13,103,116⟩, ⟨14,63,77⟩, ⟨15,79,94⟩, ⟨16,154,170⟩, ⟨17,110,127⟩, ⟨18,148,166⟩,
      ⟨20,158,178⟩, ⟨22,152,174⟩, ⟨23,146,169⟩, ⟨24,93,117⟩, ⟨25,111,136⟩, ⟨26,119,145⟩,
      ⟨27,58,85⟩, ⟨28,70,98⟩, ⟨29,76,105⟩, ⟨30,83,113⟩, ⟨31,108,139⟩, ⟨32,118,150⟩,
      ⟨33,66,99⟩, ⟨34,73,107⟩, ⟨35,138,173⟩, ⟨36,129,165⟩, ⟨37,86,123⟩, ⟨38,90,128⟩,
      ⟨39,140,179⟩, ⟨40,91,131⟩, ⟨41,102,143⟩, ⟨42,122,164⟩, ⟨43,89,132⟩, ⟨44,133,177⟩,
      ⟨45,126,171⟩, ⟨46,74,120⟩, ⟨47,68,115⟩, ⟨48,82,130⟩, ⟨49,75,124⟩, ⟨50,87,137⟩,
      ⟨51,104,155⟩, ⟨52,54,106⟩, ⟨53,72,125⟩, ⟨55,80,135⟩, ⟨56,101,157⟩, ⟨57,64,121⟩,
      ⟨59,109,168⟩, ⟨60,96,156⟩, ⟨61,81,142⟩, ⟨62,114,176⟩, ⟨65,69,134⟩, ⟨67,95,162⟩,
      ⟨71,92,163⟩, ⟨78,97,175⟩, ⟨84,88,172⟩],[],[⟨19,21⟩]⟩
  | 58 => ⟨[⟨6,171,177⟩, ⟨8,76,84⟩, ⟨9,164,173⟩, ⟨10,107,117⟩, ⟨11,120,131⟩, ⟨12,125,137⟩,
      ⟨13,155,168⟩, ⟨14,55,69⟩, ⟨15,165,180⟩, ⟨16,110,126⟩, ⟨17,124,141⟩, ⟨18,81,99⟩,
      ⟨19,148,167⟩, ⟨20,129,149⟩, ⟨21,132,153⟩, ⟨22,139,161⟩, ⟨23,112,135⟩, ⟨24,73,97⟩,
      ⟨25,29,54⟩, ⟨26,152,178⟩, ⟨27,100,127⟩, ⟨28,119,147⟩, ⟨30,136,166⟩, ⟨31,145,176⟩,
      ⟨32,61,93⟩, ⟨33,80,113⟩, ⟨34,106,140⟩, ⟨35,116,151⟩, ⟨36,143,179⟩, ⟨37,74,111⟩,
      ⟨38,57,95⟩, ⟨39,50,89⟩, ⟨40,75,115⟩, ⟨41,105,146⟩, ⟨42,102,144⟩, ⟨43,91,134⟩,
      ⟨44,77,121⟩, ⟨45,130,175⟩, ⟨46,108,154⟩, ⟨47,103,150⟩, ⟨48,85,133⟩, ⟨49,52,101⟩,
      ⟨51,71,122⟩, ⟨53,109,162⟩, ⟨56,114,170⟩, ⟨58,65,123⟩, ⟨59,79,138⟩, ⟨60,98,158⟩,
      ⟨62,66,128⟩, ⟨63,118,181⟩, ⟨64,78,142⟩, ⟨67,96,163⟩, ⟨68,104,172⟩, ⟨70,90,160⟩,
      ⟨72,87,159⟩, ⟨82,92,174⟩, ⟨83,86,169⟩, ⟨88,94,182⟩],[],[⟨156,157⟩]⟩
  | 59 => ⟨[⟨6,135,141⟩, ⟨8,161,169⟩, ⟨9,168,177⟩, ⟨10,144,154⟩, ⟨11,71,82⟩, ⟨12,136,148⟩,
      ⟨13,138,151⟩, ⟨14,164,178⟩, ⟨15,68,83⟩, ⟨16,126,142⟩, ⟨17,156,173⟩, ⟨18,95,113⟩,
      ⟨19,79,98⟩, ⟨20,109,129⟩, ⟨21,60,81⟩, ⟨22,123,145⟩, ⟨23,143,166⟩, ⟨24,100,124⟩,
      ⟨25,158,183⟩, ⟨26,139,165⟩, ⟨27,106,133⟩, ⟨28,93,121⟩, ⟨29,99,128⟩, ⟨30,78,108⟩,
      ⟨31,132,163⟩, ⟨32,147,179⟩, ⟨33,119,152⟩, ⟨34,125,159⟩, ⟨35,96,131⟩, ⟨36,75,111⟩,
      ⟨37,134,171⟩, ⟨38,52,90⟩, ⟨39,41,80⟩, ⟨40,140,180⟩, ⟨42,130,172⟩, ⟨43,110,153⟩,
      ⟨44,102,146⟩, ⟨45,58,103⟩, ⟨46,91,137⟩, ⟨47,67,114⟩, ⟨48,127,175⟩, ⟨49,63,112⟩,
      ⟨50,117,167⟩, ⟨51,69,120⟩, ⟨53,97,150⟩, ⟨54,64,118⟩, ⟨55,115,170⟩, ⟨56,104,160⟩,
      ⟨57,59,116⟩, ⟨61,94,155⟩, ⟨62,122,184⟩, ⟨70,92,162⟩, ⟨72,85,157⟩, ⟨73,76,149⟩,
      ⟨74,107,181⟩, ⟨77,105,182⟩, ⟨84,101,185⟩, ⟨86,88,174⟩, ⟨87,89,176⟩],[],[⟨65,66⟩]⟩
  | 60 => ⟨[⟨6,50,56⟩, ⟨8,28,36⟩, ⟨9,166,175⟩, ⟨10,91,101⟩, ⟨11,176,187⟩, ⟨12,155,167⟩,
      ⟨13,138,151⟩, ⟨14,172,186⟩, ⟨15,150,165⟩, ⟨16,55,71⟩, ⟨17,116,133⟩, ⟨18,104,122⟩,
      ⟨19,154,173⟩, ⟨20,159,179⟩, ⟨21,110,131⟩, ⟨22,95,117⟩, ⟨23,119,142⟩, ⟨24,68,92⟩,
      ⟨25,103,128⟩, ⟨26,40,66⟩, ⟨27,63,90⟩, ⟨29,107,136⟩, ⟨30,84,114⟩, ⟨31,125,156⟩,
      ⟨32,100,132⟩, ⟨33,113,146⟩, ⟨34,118,152⟩, ⟨35,112,147⟩, ⟨37,59,96⟩, ⟨38,126,164⟩,
      ⟨39,130,169⟩, ⟨41,108,149⟩, ⟨42,99,141⟩, ⟨43,140,183⟩, ⟨44,93,137⟩, ⟨45,98,143⟩,
      ⟨46,124,170⟩, ⟨47,135,182⟩, ⟨48,97,145⟩, ⟨49,109,158⟩, ⟨51,129,180⟩, ⟨52,105,157⟩,
      ⟨53,70,123⟩, ⟨54,134,188⟩, ⟨57,121,178⟩, ⟨58,127,185⟩, ⟨60,111,171⟩, ⟨61,78,139⟩,
      ⟨62,115,177⟩, ⟨64,120,184⟩, ⟨65,83,148⟩, ⟨67,77,144⟩, ⟨69,94,163⟩, ⟨72,102,174⟩,
      ⟨73,80,153⟩, ⟨74,88,162⟩, ⟨75,106,181⟩, ⟨76,85,161⟩, ⟨79,81,160⟩, ⟨82,86,168⟩],[],[⟨87,89⟩]⟩
  | 61 => ⟨[⟨6,139,145⟩, ⟨8,110,118⟩, ⟨9,127,136⟩, ⟨10,40,50⟩, ⟨11,131,142⟩, ⟨12,167,179⟩,
      ⟨13,171,184⟩, ⟨14,156,170⟩, ⟨15,125,140⟩, ⟨16,104,120⟩, ⟨17,70,87⟩, ⟨18,169,187⟩,
      ⟨19,161,180⟩, ⟨20,52,72⟩, ⟨21,94,115⟩, ⟨22,124,146⟩, ⟨23,75,98⟩, ⟨24,109,133⟩,
      ⟨25,163,188⟩, ⟨26,149,175⟩, ⟨27,47,74⟩, ⟨28,91,119⟩, ⟨29,162,191⟩, ⟨30,48,78⟩,
      ⟨31,121,152⟩, ⟨32,122,154⟩, ⟨33,117,150⟩, ⟨34,138,172⟩, ⟨35,129,164⟩, ⟨36,67,103⟩,
      ⟨37,114,151⟩, ⟨38,130,168⟩, ⟨39,53,92⟩, ⟨41,141,182⟩, ⟨42,143,185⟩, ⟨43,147,190⟩,
      ⟨44,116,160⟩, ⟨45,61,106⟩, ⟨46,77,123⟩, ⟨49,108,157⟩, ⟨51,102,153⟩, ⟨54,112,166⟩,
      ⟨55,73,128⟩, ⟨56,88,144⟩, ⟨57,69,126⟩, ⟨58,76,134⟩, ⟨59,99,158⟩, ⟨60,95,155⟩,
      ⟨62,86,148⟩, ⟨63,111,174⟩, ⟨64,68,132⟩, ⟨65,113,178⟩, ⟨66,93,159⟩, ⟨71,105,176⟩,
      ⟨79,107,186⟩, ⟨80,97,177⟩, ⟨81,84,165⟩, ⟨82,101,183⟩, ⟨83,90,173⟩, ⟨85,96,181⟩,
      ⟨89,100,189⟩],[],[⟨135,137⟩]⟩
  | 62 => ⟨[⟨6,146,152⟩, ⟨8,166,174⟩, ⟨9,88,97⟩, ⟨10,110,120⟩, ⟨11,95,106⟩, ⟨12,116,128⟩,
      ⟨13,118,131⟩, ⟨14,126,140⟩, ⟨15,171,186⟩, ⟨16,175,191⟩, ⟨17,177,194⟩, ⟨18,158,176⟩,
      ⟨19,30,49⟩, ⟨20,149,169⟩, ⟨21,122,143⟩, ⟨22,132,154⟩, ⟨23,150,173⟩, ⟨24,62,86⟩,
      ⟨25,139,164⟩, ⟨26,133,159⟩, ⟨27,135,162⟩, ⟨28,142,170⟩, ⟨29,79,108⟩, ⟨31,105,136⟩,
      ⟨32,125,157⟩, ⟨33,148,181⟩, ⟨34,117,151⟩, ⟨35,144,179⟩, ⟨36,93,129⟩, ⟨37,63,100⟩,
      ⟨38,83,121⟩, ⟨39,53,92⟩, ⟨40,127,167⟩, ⟨41,57,98⟩, ⟨42,69,111⟩, ⟨43,51,94⟩,
      ⟨44,101,145⟩, ⟨45,137,182⟩, ⟨46,141,187⟩, ⟨47,56,103⟩, ⟨48,113,161⟩, ⟨50,52,102⟩,
      ⟨54,58,112⟩, ⟨55,68,123⟩, ⟨59,134,193⟩, ⟨60,130,190⟩, ⟨61,119,180⟩, ⟨64,124,188⟩,
      ⟨65,107,172⟩, ⟨66,87,153⟩, ⟨67,71,138⟩, ⟨70,114,184⟩, ⟨72,91,163⟩, ⟨73,74,147⟩,
      ⟨75,85,160⟩, ⟨76,89,165⟩, ⟨77,115,192⟩, ⟨78,90,168⟩, ⟨80,109,189⟩, ⟨81,104,185⟩,
      ⟨82,96,178⟩, ⟨84,99,183⟩],[],[⟨155,156⟩]⟩
  | 63 => ⟨[⟨6,55,61⟩, ⟨8,163,171⟩, ⟨9,139,148⟩, ⟨10,40,50⟩, ⟨11,180,191⟩, ⟨12,117,129⟩,
      ⟨13,34,47⟩, ⟨14,72,86⟩, ⟨15,95,110⟩, ⟨16,153,169⟩, ⟨17,26,43⟩, ⟨18,59,77⟩,
      ⟨19,131,150⟩, ⟨20,164,184⟩, ⟨21,138,159⟩, ⟨22,165,187⟩, ⟨23,114,137⟩, ⟨24,134,158⟩,
      ⟨25,160,185⟩, ⟨27,135,162⟩, ⟨28,100,128⟩, ⟨29,75,104⟩, ⟨30,142,172⟩, ⟨31,113,144⟩,
      ⟨32,147,179⟩, ⟨33,124,157⟩, ⟨35,151,186⟩, ⟨36,154,190⟩, ⟨37,69,106⟩, ⟨38,143,181⟩,
      ⟨39,91,130⟩, ⟨41,78,119⟩, ⟨42,107,149⟩, ⟨44,133,177⟩, ⟨45,96,141⟩, ⟨46,63,109⟩,
      ⟨48,92,140⟩, ⟨49,125,174⟩, ⟨51,81,132⟩, ⟨52,93,145⟩, ⟨53,136,189⟩, ⟨54,98,152⟩,
      ⟨56,126,182⟩, ⟨57,111,168⟩, ⟨58,97,155⟩, ⟨60,123,183⟩, ⟨62,84,146⟩, ⟨64,112,176⟩,
      ⟨65,101,166⟩, ⟨66,127,193⟩, ⟨67,94,161⟩, ⟨68,88,156⟩, ⟨70,108,178⟩, ⟨71,99,170⟩,
      ⟨73,102,175⟩, ⟨74,118,192⟩, ⟨76,120,196⟩, ⟨79,116,195⟩, ⟨80,87,167⟩, ⟨82,115,197⟩,
      ⟨83,90,173⟩, ⟨85,103,188⟩, ⟨89,105,194⟩],[],[⟨121,122⟩]⟩
  | 64 => ⟨[⟨6,186,192⟩, ⟨8,168,176⟩, ⟨9,157,166⟩, ⟨10,145,155⟩, ⟨11,147,158⟩, ⟨12,25,37⟩,
      ⟨13,33,46⟩, ⟨14,121,135⟩, ⟨15,172,187⟩, ⟨16,110,126⟩, ⟨17,171,188⟩, ⟨18,173,191⟩,
      ⟨19,164,183⟩, ⟨20,95,115⟩, ⟨21,148,169⟩, ⟨22,119,141⟩, ⟨23,138,161⟩, ⟨24,85,109⟩,
      ⟨26,55,81⟩, ⟨27,73,100⟩, ⟨28,118,146⟩, ⟨29,165,194⟩, ⟨30,151,181⟩, ⟨31,136,167⟩,
      ⟨32,38,70⟩, ⟨34,144,178⟩, ⟨35,66,101⟩, ⟨36,84,120⟩, ⟨39,111,150⟩, ⟨40,140,180⟩,
      ⟨41,102,143⟩, ⟨42,92,134⟩, ⟨43,116,159⟩, ⟨44,149,193⟩, ⟨45,117,162⟩, ⟨47,105,152⟩,
      ⟨48,64,112⟩, ⟨49,133,182⟩, ⟨50,78,128⟩, ⟨51,72,123⟩, ⟨52,125,177⟩, ⟨53,132,185⟩,
      ⟨54,59,113⟩, ⟨56,97,153⟩, ⟨57,122,179⟩, ⟨58,137,195⟩, ⟨60,103,163⟩, ⟨61,69,130⟩,
      ⟨62,98,160⟩, ⟨63,76,139⟩, ⟨65,91,156⟩, ⟨67,87,154⟩, ⟨68,74,142⟩, ⟨71,127,198⟩,
      ⟨75,124,199⟩, ⟨77,93,170⟩, ⟨79,96,175⟩, ⟨80,104,184⟩, ⟨82,114,196⟩, ⟨83,107,190⟩,
      ⟨86,88,174⟩, ⟨89,108,197⟩, ⟨90,99,189⟩, ⟨94,106,200⟩],[],[⟨129,131⟩]⟩
  | 65 => ⟨[⟨6,167,173⟩, ⟨8,124,132⟩, ⟨9,182,191⟩, ⟨10,61,71⟩, ⟨11,46,57⟩, ⟨12,84,96⟩,
      ⟨13,127,140⟩, ⟨14,48,62⟩, ⟨15,169,184⟩, ⟨16,145,161⟩, ⟨17,136,153⟩, ⟨18,139,157⟩,
      ⟨19,90,109⟩, ⟨20,174,194⟩, ⟨21,164,185⟩, ⟨22,94,116⟩, ⟨23,68,91⟩, ⟨24,152,176⟩,
      ⟨25,98,123⟩, ⟨26,128,154⟩, ⟨27,148,175⟩, ⟨28,160,188⟩, ⟨29,114,143⟩, ⟨30,92,122⟩,
      ⟨31,113,144⟩, ⟨32,146,178⟩, ⟨33,170,203⟩, ⟨34,165,199⟩, ⟨35,77,112⟩, ⟨36,156,192⟩,
      ⟨37,101,138⟩, ⟨38,163,201⟩, ⟨39,40,79⟩, ⟨41,88,129⟩, ⟨42,76,118⟩, ⟨43,155,198⟩,
      ⟨44,142,186⟩, ⟨45,104,149⟩, ⟨47,83,130⟩, ⟨49,134,183⟩, ⟨50,147,197⟩, ⟨51,126,177⟩,
      ⟨52,119,171⟩, ⟨53,97,150⟩, ⟨54,135,189⟩, ⟨55,103,158⟩, ⟨56,131,187⟩, ⟨58,110,168⟩,
      ⟨59,78,137⟩, ⟨60,121,181⟩, ⟨63,70,133⟩, ⟨64,108,172⟩, ⟨65,125,190⟩, ⟨66,93,159⟩,
      ⟨67,74,141⟩, ⟨69,82,151⟩, ⟨72,107,179⟩, ⟨73,120,193⟩, ⟨75,87,162⟩, ⟨80,86,166⟩,
      ⟨81,99,180⟩, ⟨85,111,196⟩, ⟨89,106,195⟩, ⟨95,105,200⟩, ⟨100,102,202⟩],[],[⟨115,117⟩]⟩
  | 66 => ⟨[⟨6,159,165⟩, ⟨8,149,157⟩, ⟨9,188,197⟩, ⟨10,181,191⟩, ⟨11,101,112⟩, ⟨12,37,49⟩,
      ⟨13,113,126⟩, ⟨14,60,74⟩, ⟨15,108,123⟩, ⟨16,40,56⟩, ⟨17,170,187⟩, ⟨18,176,194⟩,
      ⟨19,134,153⟩, ⟨20,142,162⟩, ⟨21,55,76⟩, ⟨22,180,202⟩, ⟨23,150,173⟩, ⟨24,127,151⟩,
      ⟨25,136,161⟩, ⟨28,110,138⟩, ⟨29,171,200⟩, ⟨30,163,193⟩, ⟨31,141,172⟩, ⟨32,143,175⟩,
      ⟨33,114,147⟩, ⟨34,120,154⟩, ⟨35,121,156⟩, ⟨36,68,104⟩, ⟨38,129,167⟩, ⟨39,83,122⟩,
      ⟨41,133,174⟩, ⟨42,148,190⟩, ⟨43,103,146⟩, ⟨44,48,92⟩, ⟨45,158,203⟩, ⟨46,91,137⟩,
      ⟨47,105,152⟩, ⟨50,85,135⟩, ⟨51,93,144⟩, ⟨52,79,131⟩, ⟨53,124,177⟩, ⟨54,62,116⟩,
      ⟨57,139,196⟩, ⟨58,128,186⟩, ⟨59,96,155⟩, ⟨61,84,145⟩, ⟨63,106,169⟩, ⟨64,140,204⟩,
      ⟨65,95,160⟩, ⟨66,100,166⟩, ⟨67,132,199⟩, ⟨69,109,178⟩, ⟨70,115,185⟩, ⟨71,130,201⟩,
      ⟨72,117,189⟩, ⟨73,119,192⟩, ⟨75,89,164⟩, ⟨77,118,195⟩, ⟨78,90,168⟩, ⟨80,125,205⟩,
      ⟨81,98,179⟩, ⟨82,102,184⟩, ⟨86,97,183⟩, ⟨87,111,198⟩, ⟨88,94,182⟩, ⟨99,107,206⟩],[],[⟨26,27⟩]⟩
  | 67 => ⟨[⟨6,154,160⟩, ⟨8,187,195⟩, ⟨9,137,146⟩, ⟨10,196,206⟩, ⟨11,148,159⟩, ⟨12,155,167⟩,
      ⟨13,162,175⟩, ⟨14,177,191⟩, ⟨15,62,77⟩, ⟨16,125,141⟩, ⟨17,182,199⟩, ⟨18,90,108⟩,
      ⟨19,87,106⟩, ⟨20,131,151⟩, ⟨21,165,186⟩, ⟨22,150,172⟩, ⟨23,57,80⟩, ⟨24,81,105⟩,
      ⟨25,139,164⟩, ⟨26,157,183⟩, ⟨27,96,123⟩, ⟨28,112,140⟩, ⟨29,124,153⟩, ⟨30,168,198⟩,
      ⟨31,95,126⟩, ⟨32,142,174⟩, ⟨33,45,78⟩, ⟨34,98,132⟩, ⟨35,83,118⟩, ⟨36,169,205⟩,
      ⟨37,73,110⟩, ⟨38,64,102⟩, ⟨39,61,100⟩, ⟨40,152,192⟩, ⟨41,122,163⟩, ⟨42,147,189⟩,
      ⟨43,68,111⟩, ⟨44,92,136⟩, ⟨46,134,180⟩, ⟨47,109,156⟩, ⟨48,65,113⟩, ⟨49,89,138⟩,
      ⟨50,144,194⟩, ⟨51,130,181⟩, ⟨52,114,166⟩, ⟨53,117,170⟩, ⟨54,143,197⟩, ⟨55,135,190⟩,
      ⟨56,120,176⟩, ⟨58,127,185⟩, ⟨59,149,208⟩, ⟨60,101,161⟩, ⟨63,82,145⟩, ⟨66,67,133⟩,
      ⟨69,119,188⟩, ⟨70,88,158⟩, ⟨71,107,178⟩, ⟨72,121,193⟩, ⟨74,99,173⟩, ⟨75,129,204⟩,
      ⟨76,103,179⟩, ⟨79,128,207⟩, ⟨84,116,200⟩, ⟨85,86,171⟩, ⟨91,93,184⟩, ⟨94,115,209⟩,
      ⟨97,104,201⟩],[],[⟨202,203⟩]⟩
  | 68 => ⟨[⟨6,128,134⟩, ⟨8,186,194⟩, ⟨9,116,125⟩, ⟨10,192,202⟩, ⟨11,193,204⟩, ⟨12,133,145⟩,
      ⟨13,182,195⟩, ⟨14,88,102⟩, ⟨15,99,114⟩, ⟨16,119,135⟩, ⟨17,189,206⟩, ⟨18,180,198⟩,
      ⟨19,153,172⟩, ⟨20,188,208⟩, ⟨21,156,177⟩, ⟨22,141,163⟩, ⟨23,151,174⟩, ⟨24,124,148⟩,
      ⟨25,185,210⟩, ⟨26,106,132⟩, ⟨27,154,181⟩, ⟨28,95,123⟩, ⟨29,176,205⟩, ⟨30,91,121⟩,
      ⟨31,139,170⟩, ⟨32,45,77⟩, ⟨33,56,89⟩, ⟨34,48,82⟩, ⟨35,136,171⟩, ⟨36,94,130⟩,
      ⟨37,113,150⟩, ⟨38,149,187⟩, ⟨39,161,200⟩, ⟨40,70,110⟩, ⟨41,143,184⟩, ⟨42,167,209⟩,
      ⟨43,126,169⟩, ⟨44,118,162⟩, ⟨46,112,158⟩, ⟨47,68,115⟩, ⟨49,117,166⟩, ⟨50,140,190⟩,
      ⟨51,86,137⟩, ⟨52,127,179⟩, ⟨53,111,164⟩, ⟨54,75,129⟩, ⟨55,157,212⟩, ⟨57,81,138⟩,
      ⟨58,64,122⟩, ⟨59,144,203⟩, ⟨60,131,191⟩, ⟨61,85,146⟩, ⟨62,80,142⟩, ⟨63,120,183⟩,
      ⟨65,90,155⟩, ⟨66,93,159⟩, ⟨67,98,165⟩, ⟨69,78,147⟩, ⟨71,97,168⟩, ⟨72,101,173⟩,
      ⟨73,79,152⟩, ⟨74,104,178⟩, ⟨76,84,160⟩, ⟨83,92,175⟩, ⟨87,109,196⟩, ⟨96,105,201⟩,
      ⟨100,107,207⟩, ⟨103,108,211⟩],[],[⟨197,199⟩]⟩
  | 69 => ⟨[⟨6,160,166⟩, ⟨8,96,104⟩, ⟨9,97,106⟩, ⟨10,119,129⟩, ⟨11,144,155⟩, ⟨12,193,205⟩,
      ⟨13,196,209⟩, ⟨14,190,204⟩, ⟨15,99,114⟩, ⟨16,182,198⟩, ⟨17,142,159⟩, ⟨18,177,195⟩,
      ⟨19,126,145⟩, ⟨20,47,67⟩, ⟨21,158,179⟩, ⟨22,154,176⟩, ⟨23,58,81⟩, ⟨24,151,175⟩,
      ⟨25,189,214⟩, ⟨26,122,148⟩, ⟨27,109,136⟩, ⟨28,82,110⟩, ⟨29,135,164⟩, ⟨30,103,133⟩,
      ⟨31,161,192⟩, ⟨32,137,169⟩, ⟨33,147,180⟩, ⟨34,40,74⟩, ⟨35,89,124⟩, ⟨36,66,102⟩,
      ⟨37,170,207⟩, ⟨38,149,187⟩, ⟨39,76,115⟩, ⟨41,156,197⟩, ⟨42,90,132⟩, ⟨43,55,98⟩,
      ⟨44,140,184⟩, ⟨45,68,113⟩, ⟨46,127,173⟩, ⟨48,152,200⟩, ⟨49,59,108⟩, ⟨50,131,181⟩,
      ⟨51,117,168⟩, ⟨52,101,153⟩, ⟨53,85,138⟩, ⟨54,118,172⟩, ⟨56,150,206⟩, ⟨57,105,162⟩,
      ⟨60,134,194⟩, ⟨61,141,202⟩, ⟨62,95,157⟩, ⟨63,128,191⟩, ⟨64,146,210⟩, ⟨65,100,165⟩,
      ⟨69,143,212⟩, ⟨70,116,186⟩, ⟨71,107,178⟩, ⟨72,139,211⟩, ⟨73,130,203⟩, ⟨75,92,167⟩,
      ⟨77,111,188⟩, ⟨78,123,201⟩, ⟨79,84,163⟩, ⟨80,91,171⟩, ⟨83,125,208⟩, ⟨86,88,174⟩,
      ⟨87,112,199⟩, ⟨93,120,213⟩, ⟨94,121,215⟩],[],[⟨183,185⟩]⟩
  | 70 => ⟨[⟨6,134,140⟩, ⟨8,165,173⟩, ⟨9,195,204⟩, ⟨10,142,152⟩, ⟨11,149,160⟩, ⟨12,28,40⟩,
      ⟨13,68,81⟩, ⟨14,188,202⟩, ⟨15,144,159⟩, ⟨16,137,153⟩, ⟨17,183,200⟩, ⟨18,75,93⟩,
      ⟨19,23,42⟩, ⟨20,198,218⟩, ⟨21,157,178⟩, ⟨22,162,184⟩, ⟨24,168,192⟩, ⟨25,189,214⟩,
      ⟨26,186,212⟩, ⟨27,166,193⟩, ⟨29,132,161⟩, ⟨30,133,163⟩, ⟨31,154,185⟩, ⟨32,176,208⟩,
      ⟨33,112,145⟩, ⟨34,104,138⟩, ⟨35,172,207⟩, ⟨36,47,83⟩, ⟨37,86,123⟩, ⟨41,90,131⟩,
      ⟨43,170,213⟩, ⟨44,146,190⟩, ⟨45,130,175⟩, ⟨46,141,187⟩, ⟨48,100,148⟩, ⟨49,65,114⟩,
      ⟨50,101,151⟩, ⟨51,88,139⟩, ⟨52,103,155⟩, ⟨53,94,147⟩, ⟨54,143,197⟩, ⟨55,136,191⟩,
      ⟨56,118,174⟩, ⟨57,72,129⟩, ⟨58,92,150⟩, ⟨59,97,156⟩, ⟨60,66,126⟩, ⟨61,106,167⟩,
      ⟨62,96,158⟩, ⟨63,116,179⟩, ⟨64,113,177⟩, ⟨67,102,169⟩, ⟨69,125,194⟩, ⟨70,111,181⟩,
      ⟨71,109,180⟩, ⟨73,128,201⟩, ⟨74,122,196⟩, ⟨76,135,211⟩, ⟨77,105,182⟩, ⟨78,127,205⟩,
      ⟨79,85,164⟩, ⟨80,119,199⟩, ⟨82,121,203⟩, ⟨84,87,171⟩, ⟨89,120,209⟩, ⟨91,124,215⟩,
      ⟨95,115,210⟩, ⟨98,108,206⟩, ⟨99,117,216⟩, ⟨107,110,217⟩],[],[⟨38,39⟩]⟩
  | 71 => ⟨[⟨6,213,219⟩, ⟨8,101,109⟩, ⟨9,44,53⟩, ⟨10,134,144⟩, ⟨11,69,80⟩, ⟨12,81,93⟩,
      ⟨13,50,63⟩, ⟨14,156,170⟩, ⟨15,111,126⟩, ⟨16,138,154⟩, ⟨17,174,191⟩, ⟨18,30,48⟩,
      ⟨19,149,168⟩, ⟨20,180,200⟩, ⟨21,188,209⟩, ⟨22,74,96⟩, ⟨23,187,210⟩, ⟨24,112,136⟩,
      ⟨25,135,160⟩, ⟨26,182,208⟩, ⟨27,142,169⟩, ⟨28,97,125⟩, ⟨29,143,172⟩, ⟨31,155,186⟩,
      ⟨32,105,137⟩, ⟨33,140,173⟩, ⟨34,171,205⟩, ⟨35,129,164⟩, ⟨36,122,158⟩, ⟨37,177,214⟩,
      ⟨38,82,120⟩, ⟨39,181,220⟩, ⟨40,176,216⟩, ⟨41,89,130⟩, ⟨42,175,217⟩, ⟨43,116,159⟩,
      ⟨45,87,132⟩, ⟨46,157,203⟩, ⟨47,119,166⟩, ⟨49,152,201⟩, ⟨51,148,199⟩, ⟨52,145,197⟩,
      ⟨54,108,162⟩, ⟨55,106,161⟩, ⟨56,146,202⟩, ⟨57,110,167⟩, ⟨58,127,185⟩, ⟨59,124,183⟩,
      ⟨60,133,193⟩, ⟨61,151,212⟩, ⟨62,117,179⟩, ⟨64,147,211⟩, ⟨65,88,153⟩, ⟨66,99,165⟩,
      ⟨67,139,206⟩, ⟨68,150,218⟩, ⟨70,71,141⟩, ⟨72,123,195⟩, ⟨73,131,204⟩, ⟨75,103,178⟩,
      ⟨76,118,194⟩, ⟨77,115,192⟩, ⟨78,85,163⟩, ⟨79,128,207⟩, ⟨83,107,190⟩, ⟨84,114,198⟩,
      ⟨86,98,184⟩, ⟨92,104,196⟩, ⟨94,95,189⟩, ⟨100,121,221⟩, ⟨102,113,215⟩],[],[⟨90,91⟩]⟩
  | 72 => ⟨[⟨6,105,111⟩, ⟨8,153,161⟩, ⟨9,215,224⟩, ⟨10,106,116⟩, ⟨11,80,91⟩, ⟨12,85,97⟩,
      ⟨13,130,143⟩, ⟨14,195,209⟩, ⟨15,164,179⟩, ⟨16,177,193⟩, ⟨17,183,200⟩, ⟨18,194,212⟩,
      ⟨19,148,167⟩, ⟨20,166,186⟩, ⟨21,185,206⟩, ⟨22,120,142⟩, ⟨23,159,182⟩, ⟨24,78,102⟩,
      ⟨25,26,51⟩, ⟨28,180,208⟩, ⟨30,122,152⟩, ⟨31,87,118⟩, ⟨32,160,192⟩, ⟨33,172,205⟩,
      ⟨34,137,171⟩, ⟨35,109,144⟩, ⟨36,83,119⟩, ⟨37,141,178⟩, ⟨38,169,207⟩, ⟨39,64,103⟩,
      ⟨40,88,128⟩, ⟨41,98,139⟩, ⟨42,121,163⟩, ⟨43,170,213⟩, ⟨44,113,157⟩, ⟨45,129,174⟩,
      ⟨46,168,214⟩, ⟨47,115,162⟩, ⟨48,76,124⟩, ⟨49,150,199⟩, ⟨50,126,176⟩, ⟨52,62,114⟩,
      ⟨53,158,211⟩, ⟨54,165,219⟩, ⟨55,136,191⟩, ⟨56,131,187⟩, ⟨57,140,197⟩, ⟨58,138,196⟩,
      ⟨59,151,210⟩, ⟨60,156,216⟩, ⟨61,86,147⟩, ⟨63,127,190⟩, ⟨65,123,188⟩, ⟨66,79,145⟩,
      ⟨67,154,221⟩, ⟨68,133,201⟩, ⟨69,135,204⟩, ⟨70,132,202⟩, ⟨71,75,146⟩, ⟨72,101,173⟩,
      ⟨73,82,155⟩, ⟨74,149,223⟩, ⟨77,107,184⟩, ⟨81,94,175⟩, ⟨84,134,218⟩, ⟨89,92,181⟩,
      ⟨90,108,198⟩, ⟨93,96,189⟩, ⟨95,125,220⟩, ⟨99,104,203⟩, ⟨100,117,217⟩, ⟨110,112,222⟩],[],[⟨27,29⟩]⟩
  | 73 => ⟨[⟨6,188,194⟩, ⟨8,67,75⟩, ⟨9,132,141⟩, ⟨10,199,209⟩, ⟨11,138,149⟩, ⟨12,211,223⟩,
      ⟨13,190,203⟩, ⟨14,144,158⟩, ⟨15,174,189⟩, ⟨16,47,63⟩, ⟨17,156,173⟩, ⟨18,98,116⟩,
      ⟨19,151,170⟩, ⟨20,111,131⟩, ⟨21,53,74⟩, ⟨22,105,127⟩, ⟨23,204,227⟩, ⟨24,152,176⟩,
      ⟨25,185,210⟩, ⟨26,165,191⟩, ⟨27,106,133⟩, ⟨28,167,195⟩, ⟨29,196,225⟩, ⟨30,125,155⟩,
      ⟨31,126,157⟩, ⟨32,39,71⟩, ⟨33,154,187⟩, ⟨34,148,182⟩, ⟨35,178,213⟩, ⟨36,56,92⟩,
      ⟨37,143,180⟩, ⟨38,139,177⟩, ⟨40,129,169⟩, ⟨41,60,101⟩, ⟨42,124,166⟩, ⟨43,72,115⟩,
      ⟨44,171,215⟩, ⟨45,136,181⟩, ⟨46,122,168⟩, ⟨48,73,121⟩, ⟨49,153,202⟩, ⟨50,97,147⟩,
      ⟨51,99,150⟩, ⟨52,164,216⟩, ⟨54,172,226⟩, ⟨55,85,140⟩, ⟨57,162,219⟩, ⟨58,159,217⟩,
      ⟨59,102,161⟩, ⟨61,114,175⟩, ⟨62,117,179⟩, ⟨64,96,160⟩, ⟨65,128,193⟩, ⟨66,142,208⟩,
      ⟨68,146,214⟩, ⟨69,94,163⟩, ⟨70,135,205⟩, ⟨76,107,183⟩, ⟨77,145,222⟩, ⟨78,108,186⟩,
      ⟨80,112,192⟩, ⟨82,119,201⟩, ⟨83,137,220⟩, ⟨84,123,207⟩, ⟨86,120,206⟩, ⟨87,113,200⟩,
      ⟨88,110,198⟩, ⟨89,95,184⟩, ⟨90,134,224⟩, ⟨91,130,221⟩, ⟨93,104,197⟩, ⟨100,118,218⟩,
      ⟨103,109,212⟩],[],[⟨79,81⟩]⟩
  | 74 => ⟨[⟨6,183,189⟩, ⟨8,202,210⟩, ⟨9,149,158⟩, ⟨10,170,180⟩, ⟨11,148,159⟩, ⟨12,113,125⟩,
      ⟨13,207,220⟩, ⟨14,171,185⟩, ⟨15,66,81⟩, ⟨16,181,197⟩, ⟨17,199,216⟩, ⟨18,117,135⟩,
      ⟨19,102,121⟩, ⟨20,154,174⟩, ⟨21,200,221⟩, ⟨22,187,209⟩, ⟨23,175,198⟩, ⟨24,206,230⟩,
      ⟨25,190,215⟩, ⟨26,118,144⟩, ⟨27,130,157⟩, ⟨28,109,137⟩, ⟨29,194,223⟩, ⟨30,93,123⟩,
      ⟨31,133,164⟩, ⟨32,129,161⟩, ⟨33,105,138⟩, ⟨34,179,213⟩, ⟨35,68,103⟩, ⟨36,59,95⟩,
      ⟨37,145,182⟩, ⟨38,90,128⟩, ⟨39,156,195⟩, ⟨40,115,155⟩, ⟨41,85,126⟩, ⟨42,142,184⟩,
      ⟨43,150,193⟩, ⟨44,99,143⟩, ⟨45,91,136⟩, ⟨46,70,116⟩, ⟨47,92,139⟩, ⟨48,83,131⟩,
      ⟨49,163,212⟩, ⟨50,127,177⟩, ⟨51,69,120⟩, ⟨52,173,225⟩, ⟨53,151,204⟩, ⟨54,56,110⟩,
      ⟨55,167,222⟩, ⟨57,119,176⟩, ⟨58,166,224⟩, ⟨60,132,192⟩, ⟨61,165,226⟩, ⟨62,98,160⟩,
      ⟨63,140,203⟩, ⟨64,147,211⟩, ⟨65,88,153⟩, ⟨67,101,168⟩, ⟨71,134,205⟩, ⟨72,124,196⟩,
      ⟨73,146,219⟩, ⟨74,104,178⟩, ⟨75,152,227⟩, ⟨76,96,172⟩, ⟨77,141,218⟩, ⟨78,84,162⟩,
      ⟨79,107,186⟩, ⟨80,108,188⟩, ⟨82,87,169⟩, ⟨86,122,208⟩, ⟨89,112,201⟩, ⟨94,97,191⟩,
      ⟨100,114,214⟩, ⟨106,111,217⟩],[],[⟨228,229⟩]⟩
  | 75 => ⟨[⟨6,225,231⟩, ⟨8,160,168⟩, ⟨9,218,227⟩, ⟨10,86,96⟩, ⟨11,158,169⟩, ⟨12,195,207⟩,
      ⟨13,191,204⟩, ⟨14,219,233⟩, ⟨15,135,150⟩, ⟨16,161,177⟩, ⟨17,186,203⟩, ⟨18,145,163⟩,
      ⟨19,114,133⟩, ⟨20,92,112⟩, ⟨21,159,180⟩, ⟨22,23,45⟩, ⟨24,175,199⟩, ⟨25,146,171⟩,
      ⟨26,94,120⟩, ⟨27,140,167⟩, ⟨28,178,206⟩, ⟨29,108,137⟩, ⟨30,48,78⟩, ⟨31,182,213⟩,
      ⟨32,110,142⟩, ⟨33,49,82⟩, ⟨34,147,181⟩, ⟨35,152,187⟩, ⟨36,157,193⟩, ⟨37,173,210⟩,
      ⟨38,111,149⟩, ⟨39,155,194⟩, ⟨40,55,95⟩, ⟨41,185,226⟩, ⟨42,60,102⟩, ⟨43,141,184⟩,
      ⟨44,156,200⟩, ⟨46,151,197⟩, ⟨47,106,153⟩, ⟨50,170,220⟩, ⟨51,179,230⟩, ⟨52,69,121⟩,
      ⟨53,136,189⟩, ⟨54,72,126⟩, ⟨56,172,228⟩, ⟨57,166,223⟩, ⟨58,61,119⟩, ⟨59,79,138⟩,
      ⟨62,103,165⟩, ⟨63,91,154⟩, ⟨64,132,196⟩, ⟨65,99,164⟩, ⟨66,148,214⟩, ⟨67,162,229⟩,
      ⟨68,143,211⟩, ⟨70,122,192⟩, ⟨71,130,201⟩, ⟨73,129,202⟩, ⟨74,134,208⟩, ⟨75,113,188⟩,
      ⟨76,139,215⟩, ⟨77,144,221⟩, ⟨80,118,198⟩, ⟨81,109,190⟩, ⟨83,93,176⟩, ⟨84,90,174⟩,
      ⟨85,98,183⟩, ⟨87,125,212⟩, ⟨88,128,216⟩, ⟨89,116,205⟩, ⟨97,127,224⟩, ⟨100,117,217⟩,
      ⟨101,131,232⟩, ⟨104,105,209⟩, ⟨107,115,222⟩],[],[⟨123,124⟩]⟩
  | 76 => ⟨[⟨6,172,178⟩, ⟨8,33,41⟩, ⟨9,205,214⟩, ⟨10,45,55⟩, ⟨11,179,190⟩, ⟨12,13,25⟩,
      ⟨14,68,82⟩, ⟨15,216,231⟩, ⟨16,134,150⟩, ⟨17,100,117⟩, ⟨18,136,154⟩, ⟨19,201,220⟩,
      ⟨20,183,203⟩, ⟨21,35,56⟩, ⟨22,165,187⟩, ⟨23,184,207⟩, ⟨24,191,215⟩, ⟨26,210,236⟩,
      ⟨27,161,188⟩, ⟨28,180,208⟩, ⟨29,163,192⟩, ⟨30,144,174⟩, ⟨31,112,143⟩, ⟨32,202,234⟩,
      ⟨34,115,149⟩, ⟨36,116,152⟩, ⟨37,85,122⟩, ⟨38,156,194⟩, ⟨39,130,169⟩, ⟨40,126,166⟩,
      ⟨42,153,195⟩, ⟨43,155,198⟩, ⟨44,49,93⟩, ⟨46,173,219⟩, ⟨47,138,185⟩, ⟨48,151,199⟩,
      ⟨50,127,177⟩, ⟨51,111,162⟩, ⟨52,118,170⟩, ⟨53,92,145⟩, ⟨54,121,175⟩, ⟨57,164,221⟩,
      ⟨58,99,157⟩, ⟨59,158,217⟩, ⟨60,129,189⟩, ⟨61,74,135⟩, ⟨62,168,230⟩, ⟨63,146,209⟩,
      ⟨64,78,142⟩, ⟨65,160,225⟩, ⟨66,167,233⟩, ⟨67,137,204⟩, ⟨69,107,176⟩, ⟨70,159,229⟩,
      ⟨71,77,148⟩, ⟨72,109,181⟩, ⟨73,113,186⟩, ⟨75,147,222⟩, ⟨76,106,182⟩, ⟨79,133,212⟩,
      ⟨80,120,200⟩, ⟨81,90,171⟩, ⟨83,141,224⟩, ⟨84,139,223⟩, ⟨86,110,196⟩, ⟨87,119,206⟩,
      ⟨88,125,213⟩, ⟨89,108,197⟩, ⟨91,102,193⟩, ⟨94,124,218⟩, ⟨95,140,235⟩, ⟨96,132,228⟩,
      ⟨97,114,211⟩, ⟨98,128,226⟩, ⟨101,131,232⟩, ⟨104,123,227⟩],[],[⟨103,105⟩]⟩
  | 77 => ⟨[⟨6,129,135⟩, ⟨8,90,98⟩, ⟨9,26,35⟩, ⟨10,172,182⟩, ⟨11,59,70⟩, ⟨12,101,113⟩,
      ⟨13,166,179⟩, ⟨14,197,211⟩, ⟨15,154,169⟩, ⟨16,92,108⟩, ⟨17,209,226⟩, ⟨18,152,170⟩,
      ⟨19,106,125⟩, ⟨20,212,232⟩, ⟨21,186,207⟩, ⟨22,217,239⟩, ⟨23,57,80⟩, ⟨24,177,201⟩,
      ⟨25,143,168⟩, ⟨27,160,187⟩, ⟨28,100,128⟩, ⟨29,142,171⟩, ⟨30,189,219⟩, ⟨31,88,119⟩,
      ⟨32,158,190⟩, ⟨33,81,114⟩, ⟨34,191,225⟩, ⟨36,140,176⟩, ⟨37,124,161⟩, ⟨38,193,231⟩,
      ⟨39,116,155⟩, ⟨40,164,204⟩, ⟨41,105,146⟩, ⟨42,178,220⟩, ⟨43,130,173⟩, ⟨44,180,224⟩,
      ⟨45,183,228⟩, ⟨46,99,145⟩, ⟨47,141,188⟩, ⟨48,151,199⟩, ⟨49,84,133⟩, ⟨50,153,203⟩,
      ⟨51,147,198⟩, ⟨52,69,121⟩, ⟨53,58,111⟩, ⟨54,83,137⟩, ⟨55,107,162⟩, ⟨56,109,165⟩,
      ⟨60,167,227⟩, ⟨61,175,236⟩, ⟨62,123,185⟩, ⟨63,174,237⟩, ⟨64,120,184⟩, ⟨65,156,221⟩,
      ⟨66,115,181⟩, ⟨67,96,163⟩, ⟨68,126,194⟩, ⟨71,131,202⟩, ⟨72,138,210⟩, ⟨73,149,222⟩,
      ⟨74,132,206⟩, ⟨75,139,214⟩, ⟨76,159,235⟩, ⟨77,157,234⟩, ⟨78,122,200⟩, ⟨79,150,229⟩,
      ⟨82,136,218⟩, ⟨85,148,233⟩, ⟨86,110,196⟩, ⟨87,118,205⟩, ⟨89,134,223⟩, ⟨91,117,208⟩,
      ⟨93,102,195⟩, ⟨94,144,238⟩, ⟨95,97,192⟩, ⟨103,127,230⟩, ⟨104,112,216⟩],[],[⟨213,215⟩]⟩
  | 78 => ⟨[⟨6,189,195⟩, ⟨8,149,157⟩, ⟨9,111,120⟩, ⟨10,143,153⟩, ⟨11,134,145⟩, ⟨12,219,231⟩,
      ⟨13,179,192⟩, ⟨14,223,237⟩, ⟨15,211,226⟩, ⟨16,218,234⟩, ⟨17,182,199⟩, ⟨18,185,203⟩,
      ⟨19,214,233⟩, ⟨20,190,210⟩, ⟨21,175,196⟩, ⟨22,45,67⟩, ⟨23,110,133⟩, ⟨24,181,205⟩,
      ⟨25,159,184⟩, ⟨26,122,148⟩, ⟨27,113,140⟩, ⟨28,165,193⟩, ⟨29,115,144⟩, ⟨30,146,176⟩,
      ⟨31,63,94⟩, ⟨32,166,198⟩, ⟨33,139,172⟩, ⟨34,130,164⟩, ⟨35,180,215⟩, ⟨36,194,230⟩,
      ⟨37,41,78⟩, ⟨38,69,107⟩, ⟨39,44,83⟩, ⟨40,96,136⟩, ⟨42,171,213⟩, ⟨43,81,124⟩,
      ⟨46,92,138⟩, ⟨47,127,174⟩, ⟨48,158,206⟩, ⟨49,102,151⟩, ⟨50,112,162⟩, ⟨51,173,224⟩,
      ⟨52,156,208⟩, ⟨53,108,161⟩, ⟨54,114,168⟩, ⟨55,187,242⟩, ⟨56,135,191⟩, ⟨57,85,142⟩,
      ⟨58,163,221⟩, ⟨59,170,229⟩, ⟨60,178,238⟩, ⟨61,68,129⟩, ⟨62,93,155⟩, ⟨64,73,137⟩,
      ⟨65,167,232⟩, ⟨66,131,197⟩, ⟨70,116,186⟩, ⟨71,169,240⟩, ⟨72,80,152⟩, ⟨74,154,228⟩,
      ⟨75,160,235⟩, ⟨76,128,204⟩, ⟨77,132,209⟩, ⟨79,123,202⟩, ⟨82,101,183⟩, ⟨84,117,201⟩,
      ⟨86,126,212⟩, ⟨87,90,177⟩, ⟨88,100,188⟩, ⟨89,147,236⟩, ⟨91,150,241⟩, ⟨95,105,200⟩,
      ⟨97,125,222⟩, ⟨98,141,239⟩, ⟨99,121,220⟩, ⟨103,104,207⟩, ⟨106,119,225⟩, ⟨109,118,227⟩],[],[⟨216,217⟩]⟩
  | 79 => ⟨[⟨6,79,85⟩, ⟨8,225,233⟩, ⟨9,227,236⟩, ⟨10,166,176⟩, ⟨11,208,219⟩, ⟨12,179,191⟩,
      ⟨13,218,231⟩, ⟨14,103,117⟩, ⟨15,104,119⟩, ⟨16,164,180⟩, ⟨17,190,207⟩, ⟨18,175,193⟩,
      ⟨19,132,151⟩, ⟨20,222,242⟩, ⟨21,72,93⟩, ⟨22,210,232⟩, ⟨23,115,138⟩, ⟨24,202,226⟩,
      ⟨25,143,168⟩, ⟨26,189,215⟩, ⟨27,169,196⟩, ⟨28,77,105⟩, ⟨29,133,162⟩, ⟨30,141,171⟩,
      ⟨31,186,217⟩, ⟨32,192,224⟩, ⟨33,205,238⟩, ⟨34,150,184⟩, ⟨35,128,163⟩, ⟨36,185,221⟩,
      ⟨37,94,131⟩, ⟨38,140,178⟩, ⟨39,49,88⟩, ⟨40,174,214⟩, ⟨41,114,155⟩, ⟨42,110,152⟩,
      ⟨43,154,197⟩, ⟨44,195,239⟩, ⟨47,113,160⟩, ⟨48,153,201⟩, ⟨50,122,172⟩, ⟨51,158,209⟩,
      ⟨52,148,200⟩, ⟨53,91,144⟩, ⟨54,183,237⟩, ⟨55,126,181⟩, ⟨56,62,118⟩, ⟨57,159,216⟩,
      ⟨58,177,235⟩, ⟨59,90,149⟩, ⟨60,107,167⟩, ⟨61,74,135⟩, ⟨63,82,145⟩, ⟨64,147,211⟩,
      ⟨65,123,188⟩, ⟨66,157,223⟩, ⟨67,161,228⟩, ⟨68,78,146⟩, ⟨69,96,165⟩, ⟨70,134,204⟩,
      ⟨71,173,244⟩, ⟨73,121,194⟩, ⟨75,95,170⟩, ⟨76,127,203⟩, ⟨80,102,182⟩, ⟨81,125,206⟩,
      ⟨83,129,212⟩, ⟨84,136,220⟩, ⟨86,112,198⟩, ⟨87,156,243⟩, ⟨89,98,187⟩, ⟨92,142,234⟩,
      ⟨97,116,213⟩, ⟨99,100,199⟩, ⟨101,139,240⟩, ⟨106,124,230⟩, ⟨108,137,245⟩, ⟨109,120,229⟩,
      ⟨111,130,241⟩],[],[⟨45,46⟩]⟩
  | 81 => ⟨[⟨6,238,244⟩, ⟨8,110,118⟩, ⟨9,154,163⟩, ⟨10,160,170⟩, ⟨11,127,138⟩, ⟨12,239,251⟩,
      ⟨13,233,246⟩, ⟨14,214,228⟩, ⟨15,171,186⟩, ⟨16,207,223⟩, ⟨17,194,211⟩, ⟨18,115,133⟩,
      ⟨19,231,250⟩, ⟨20,120,140⟩, ⟨21,221,242⟩, ⟨22,226,248⟩, ⟨23,197,220⟩, ⟨24,152,176⟩,
      ⟨25,153,178⟩, ⟨26,117,143⟩, ⟨27,146,173⟩, ⟨28,136,164⟩, ⟨29,132,161⟩, ⟨30,81,111⟩,
      ⟨31,181,212⟩, ⟨32,177,209⟩, ⟨33,141,174⟩, ⟨34,191,225⟩, ⟨35,38,73⟩, ⟨36,101,137⟩,
      ⟨37,180,217⟩, ⟨39,204,243⟩, ⟨40,122,162⟩, ⟨41,89,130⟩, ⟨42,71,113⟩, ⟨43,175,218⟩,
      ⟨44,190,234⟩, ⟨45,187,232⟩, ⟨46,201,247⟩, ⟨47,145,192⟩, ⟨48,182,230⟩, ⟨49,167,216⟩,
      ⟨50,158,208⟩, ⟨51,198,249⟩, ⟨52,90,142⟩, ⟨53,104,157⟩, ⟨54,72,126⟩, ⟨55,134,189⟩,
      ⟨56,179,235⟩, ⟨57,128,185⟩, ⟨58,107,165⟩, ⟨59,85,144⟩, ⟨60,155,215⟩, ⟨61,168,229⟩,
      ⟨62,183,245⟩, ⟨63,156,219⟩, ⟨64,129,193⟩, ⟨65,119,184⟩, ⟨66,83,149⟩, ⟨67,84,151⟩,
      ⟨68,131,199⟩, ⟨69,78,147⟩, ⟨70,99,169⟩, ⟨74,166,240⟩, ⟨75,97,172⟩, ⟨76,148,224⟩,
      ⟨77,159,236⟩, ⟨79,109,188⟩, ⟨80,123,203⟩, ⟨82,124,206⟩, ⟨86,116,202⟩, ⟨87,135,222⟩,
      ⟨88,125,213⟩, ⟨91,150,241⟩, ⟨92,108,200⟩, ⟨93,112,205⟩, ⟨94,102,196⟩, ⟨95,100,195⟩,
      ⟨96,114,210⟩, ⟨98,139,237⟩, ⟨106,121,227⟩],[],[⟨103,105⟩]⟩
  | 82 => ⟨[⟨6,211,217⟩, ⟨8,198,206⟩, ⟨9,232,241⟩, ⟨10,236,246⟩, ⟨11,142,153⟩, ⟨12,181,193⟩,
      ⟨13,91,104⟩, ⟨14,202,216⟩, ⟨15,79,94⟩, ⟨16,158,174⟩, ⟨17,73,90⟩, ⟨18,235,253⟩,
      ⟨19,166,185⟩, ⟨20,175,195⟩, ⟨21,188,209⟩, ⟨22,225,247⟩, ⟨23,27,50⟩, ⟨24,155,179⟩,
      ⟨25,199,224⟩, ⟨26,110,136⟩, ⟨28,223,251⟩, ⟨29,97,126⟩, ⟨30,72,102⟩, ⟨31,161,192⟩,
      ⟨32,165,197⟩, ⟨33,167,200⟩, ⟨34,210,244⟩, ⟨35,96,131⟩, ⟨36,137,173⟩, ⟨37,98,135⟩,
      ⟨38,144,182⟩, ⟨39,215,254⟩, ⟨40,168,208⟩, ⟨41,172,213⟩, ⟨42,109,151⟩, ⟨43,171,214⟩,
      ⟨44,205,249⟩, ⟨47,115,162⟩, ⟨48,84,132⟩, ⟨49,85,134⟩, ⟨51,138,189⟩, ⟨52,191,243⟩,
      ⟨53,148,201⟩, ⟨54,149,203⟩, ⟨55,141,196⟩, ⟨56,194,250⟩, ⟨57,121,178⟩, ⟨58,164,222⟩,
      ⟨59,100,159⟩, ⟨60,147,207⟩, ⟨61,160,221⟩, ⟨62,65,127⟩, ⟨63,123,186⟩, ⟨64,170,234⟩,
      ⟨66,111,177⟩, ⟨67,116,183⟩, ⟨68,112,180⟩, ⟨69,169,238⟩, ⟨70,117,187⟩, ⟨71,156,227⟩,
      ⟨74,145,219⟩, ⟨75,143,218⟩, ⟨76,128,204⟩, ⟨77,86,163⟩, ⟨78,150,228⟩, ⟨80,146,226⟩,
      ⟨81,152,233⟩, ⟨82,157,239⟩, ⟨83,93,176⟩, ⟨87,103,190⟩, ⟨88,154,242⟩, ⟨89,95,184⟩,
      ⟨92,139,231⟩, ⟨99,130,229⟩, ⟨101,129,230⟩, ⟨105,107,212⟩, ⟨106,114,220⟩, ⟨108,140,248⟩,
      ⟨113,124,237⟩, ⟨118,122,240⟩, ⟨119,133,252⟩, ⟨120,125,245⟩],[],[⟨45,46⟩]⟩
  | 83 => ⟨[⟨6,176,182⟩, ⟨8,81,89⟩, ⟨9,197,206⟩, ⟨10,104,114⟩, ⟨11,173,184⟩, ⟨12,224,236⟩,
      ⟨13,20,33⟩, ⟨14,208,222⟩, ⟨15,233,248⟩, ⟨16,144,160⟩, ⟨17,171,188⟩, ⟨18,195,213⟩,
      ⟨19,221,240⟩, ⟨21,228,249⟩, ⟨22,153,175⟩, ⟨23,74,97⟩, ⟨24,215,239⟩, ⟨25,98,123⟩,
      ⟨26,69,95⟩, ⟨27,142,169⟩, ⟨28,110,138⟩, ⟨29,223,252⟩, ⟨30,186,216⟩, ⟨31,94,125⟩,
      ⟨32,158,190⟩, ⟨34,151,185⟩, ⟨35,161,196⟩, ⟨36,201,237⟩, ⟨37,167,204⟩, ⟨38,205,243⟩,
      ⟨39,191,230⟩, ⟨40,103,143⟩, ⟨41,118,159⟩, ⟨42,91,133⟩, ⟨43,137,180⟩, ⟨44,62,106⟩,
      ⟨45,132,177⟩, ⟨46,66,112⟩, ⟨47,146,193⟩, ⟨48,203,251⟩, ⟨49,183,232⟩, ⟨50,168,218⟩,
      ⟨51,68,119⟩, ⟨52,189,241⟩, ⟨53,181,234⟩, ⟨54,157,211⟩, ⟨55,124,179⟩, ⟨56,108,164⟩,
      ⟨57,170,227⟩, ⟨58,156,214⟩, ⟨59,113,172⟩, ⟨60,187,247⟩, ⟨61,192,253⟩, ⟨63,86,149⟩,
      ⟨64,165,229⟩, ⟨65,147,212⟩, ⟨67,178,245⟩, ⟨70,129,199⟩, ⟨71,92,163⟩, ⟨72,83,155⟩,
      ⟨73,162,235⟩, ⟨75,134,209⟩, ⟨76,174,250⟩, ⟨77,140,217⟩, ⟨78,116,194⟩, ⟨79,121,200⟩,
      ⟨80,166,246⟩, ⟨82,128,210⟩, ⟨84,141,225⟩, ⟨85,122,207⟩, ⟨87,139,226⟩, ⟨88,150,238⟩,
      ⟨90,152,242⟩, ⟨93,109,202⟩, ⟨96,102,198⟩, ⟨99,120,219⟩, ⟨100,154,254⟩, ⟨101,130,231⟩,
      ⟨105,115,220⟩, ⟨107,148,255⟩, ⟨111,145,256⟩, ⟨117,127,244⟩, ⟨126,131,257⟩],[],[⟨135,136⟩]⟩
  | 85 => ⟨[⟨6,199,205⟩, ⟨8,171,179⟩, ⟨9,86,95⟩, ⟨10,166,176⟩, ⟨11,227,238⟩, ⟨12,43,55⟩,
      ⟨13,244,257⟩, ⟨14,101,115⟩, ⟨15,62,77⟩, ⟨16,71,87⟩, ⟨17,114,131⟩, ⟨18,190,208⟩,
      ⟨19,214,233⟩, ⟨20,132,152⟩, ⟨21,170,191⟩, ⟨22,234,256⟩, ⟨23,124,147⟩, ⟨24,192,216⟩,
      ⟨25,163,188⟩, ⟨26,217,243⟩, ⟨27,196,223⟩, ⟨28,175,203⟩, ⟨29,98,127⟩, ⟨30,130,160⟩,
      ⟨31,224,255⟩, ⟨32,122,154⟩, ⟨33,226,259⟩, ⟨34,164,198⟩, ⟨35,207,242⟩, ⟨36,174,210⟩,
      ⟨37,118,155⟩, ⟨38,187,225⟩, ⟨39,219,258⟩, ⟨40,110,150⟩, ⟨41,172,213⟩, ⟨42,120,162⟩,
      ⟨44,165,209⟩, ⟨45,113,158⟩, ⟨46,195,241⟩, ⟨47,60,107⟩, ⟨48,215,263⟩, ⟨49,145,194⟩,
      ⟨50,128,178⟩, ⟨51,181,232⟩, ⟨52,109,161⟩, ⟨53,177,230⟩, ⟨54,157,211⟩, ⟨56,180,236⟩,
      ⟨57,129,186⟩, ⟨58,204,262⟩, ⟨63,197,260⟩, ⟨64,137,201⟩, ⟨65,102,167⟩, ⟨66,169,235⟩,
      ⟨67,76,143⟩, ⟨68,193,261⟩, ⟨69,116,185⟩, ⟨70,182,252⟩, ⟨72,134,206⟩, ⟨73,111,184⟩,
      ⟨74,144,218⟩, ⟨75,173,248⟩, ⟨78,142,220⟩, ⟨79,121,200⟩, ⟨80,88,168⟩, ⟨81,148,229⟩,
      ⟨82,140,222⟩, ⟨83,138,221⟩, ⟨84,99,183⟩, ⟨85,104,189⟩, ⟨89,139,228⟩, ⟨90,159,249⟩,
      ⟨91,149,240⟩, ⟨92,153,245⟩, ⟨93,119,212⟩, ⟨94,156,250⟩, ⟨96,141,237⟩, ⟨97,105,202⟩,
      ⟨100,146,246⟩, ⟨103,151,254⟩, ⟨106,133,239⟩, ⟨108,123,231⟩, ⟨112,135,247⟩, ⟨117,136,253⟩,
      ⟨125,126,251⟩],[],[⟨59,61⟩]⟩
  | 86 => ⟨[⟨6,134,140⟩, ⟨8,78,86⟩, ⟨9,226,235⟩, ⟨10,148,158⟩, ⟨11,73,84⟩, ⟨12,242,254⟩,
      ⟨13,147,160⟩, ⟨14,110,124⟩, ⟨15,74,89⟩, ⟨16,125,141⟩, ⟨17,221,238⟩, ⟨18,202,220⟩,
      ⟨19,217,236⟩, ⟨20,156,176⟩, ⟨21,168,189⟩, ⟨22,207,229⟩, ⟨25,199,224⟩, ⟨26,175,201⟩,
      ⟨27,218,245⟩, ⟨28,216,244⟩, ⟨29,184,213⟩, ⟨30,225,255⟩, ⟨31,120,151⟩, ⟨32,205,237⟩,
      ⟨33,219,252⟩, ⟨34,98,132⟩, ⟨35,230,265⟩, ⟨36,164,200⟩, ⟨37,130,167⟩, ⟨38,123,161⟩,
      ⟨39,46,85⟩, ⟨40,79,119⟩, ⟨41,174,215⟩, ⟨42,143,185⟩, ⟨43,197,240⟩, ⟨44,203,247⟩,
      ⟨45,166,211⟩, ⟨47,108,155⟩, ⟨48,162,210⟩, ⟨49,212,261⟩, ⟨50,94,144⟩, ⟨51,137,188⟩,
      ⟨52,126,178⟩, ⟨53,142,195⟩, ⟨54,133,187⟩, ⟨55,204,259⟩, ⟨56,153,209⟩, ⟨57,122,179⟩,
      ⟨58,173,231⟩, ⟨59,131,190⟩, ⟨60,196,256⟩, ⟨61,121,182⟩, ⟨62,92,154⟩, ⟨63,129,192⟩,
      ⟨64,198,262⟩, ⟨65,163,228⟩, ⟨66,127,193⟩, ⟨67,165,232⟩, ⟨68,146,214⟩, ⟨69,180,249⟩,
      ⟨70,194,264⟩, ⟨71,172,243⟩, ⟨72,186,258⟩, ⟨75,77,152⟩, ⟨76,181,257⟩, ⟨80,171,251⟩,
      ⟨81,96,177⟩, ⟨82,157,239⟩, ⟨83,87,170⟩, ⟨88,103,191⟩, ⟨90,93,183⟩, ⟨91,117,208⟩,
      ⟨95,138,233⟩, ⟨97,169,266⟩, ⟨99,135,234⟩, ⟨100,106,206⟩, ⟨101,159,260⟩, ⟨102,139,241⟩,
      ⟨104,149,253⟩, ⟨105,145,250⟩, ⟨107,115,222⟩, ⟨109,114,223⟩, ⟨111,116,227⟩, ⟨112,136,248⟩,
      ⟨113,150,263⟩, ⟨118,128,246⟩],[],[⟨23,24⟩]⟩
  | 89 => ⟨[⟨6,245,251⟩, ⟨8,23,31⟩, ⟨9,254,263⟩, ⟨10,215,225⟩, ⟨11,102,113⟩, ⟨12,108,120⟩,
      ⟨13,118,131⟩, ⟨14,133,147⟩, ⟨15,238,253⟩, ⟨16,211,227⟩, ⟨17,206,223⟩, ⟨18,152,170⟩,
      ⟨19,78,97⟩, ⟨20,71,91⟩, ⟨21,146,167⟩, ⟨22,173,195⟩, ⟨24,180,204⟩, ⟨25,243,268⟩,
      ⟨26,148,174⟩, ⟨27,126,153⟩, ⟨28,82,110⟩, ⟨29,200,229⟩, ⟨30,53,83⟩, ⟨32,205,237⟩,
      ⟨33,222,255⟩, ⟨34,88,122⟩, ⟨35,179,214⟩, ⟨36,156,192⟩, ⟨37,171,208⟩, ⟨38,220,258⟩,
      ⟨39,218,257⟩, ⟨40,186,226⟩, ⟨41,98,139⟩, ⟨42,159,201⟩, ⟨43,100,143⟩, ⟨44,188,232⟩,
      ⟨45,202,247⟩, ⟨46,135,181⟩, ⟨47,93,140⟩, ⟨48,212,260⟩, ⟨50,128,178⟩, ⟨52,164,216⟩,
      ⟨54,210,264⟩, ⟨55,129,184⟩, ⟨56,121,177⟩, ⟨57,134,191⟩, ⟨58,136,194⟩, ⟨59,158,217⟩,
      ⟨60,190,250⟩, ⟨61,183,244⟩, ⟨62,162,224⟩, ⟨63,119,182⟩, ⟨64,175,239⟩, ⟨65,168,233⟩,
      ⟨66,199,265⟩, ⟨67,161,228⟩, ⟨68,141,209⟩, ⟨69,166,235⟩, ⟨70,160,230⟩, ⟨72,187,259⟩,
      ⟨73,193,266⟩, ⟨74,198,272⟩, ⟨75,144,219⟩, ⟨76,87,163⟩, ⟨77,196,273⟩, ⟨79,157,236⟩,
      ⟨80,169,249⟩, ⟨81,189,270⟩, ⟨84,185,269⟩, ⟨85,155,240⟩, ⟨86,111,197⟩, ⟨89,145,234⟩,
      ⟨90,172,262⟩, ⟨92,115,207⟩, ⟨94,154,248⟩, ⟨95,151,246⟩, ⟨96,107,203⟩, ⟨99,176,275⟩,
      ⟨101,112,213⟩, ⟨103,149,252⟩, ⟨104,127,231⟩, ⟨105,116,221⟩, ⟨106,165,271⟩, ⟨109,132,241⟩,
      ⟨114,142,256⟩, ⟨117,125,242⟩, ⟨123,138,261⟩, ⟨124,150,274⟩, ⟨130,137,267⟩],[],[⟨49,51⟩]⟩
  | 90 => ⟨[⟨6,268,274⟩, ⟨8,121,129⟩, ⟨9,246,255⟩, ⟨10,266,276⟩, ⟨11,243,254⟩, ⟨12,217,229⟩,
      ⟨13,90,103⟩, ⟨14,123,137⟩, ⟨15,174,189⟩, ⟨16,257,273⟩, ⟨17,143,160⟩, ⟨18,249,267⟩,
      ⟨19,165,184⟩, ⟨20,119,139⟩, ⟨21,140,161⟩, ⟨22,187,209⟩, ⟨23,210,233⟩, ⟨24,178,202⟩,
      ⟨25,188,213⟩, ⟨26,190,216⟩, ⟨27,43,70⟩, ⟨28,203,231⟩, ⟨29,212,241⟩, ⟨30,248,278⟩,
      ⟨31,167,198⟩, ⟨32,163,195⟩, ⟨33,238,271⟩, ⟨34,228,262⟩, ⟨35,166,201⟩, ⟨36,132,168⟩,
      ⟨37,85,122⟩, ⟨38,133,171⟩, ⟨39,222,261⟩, ⟨40,104,144⟩, ⟨41,116,157⟩, ⟨42,185,227⟩,
      ⟨44,170,214⟩, ⟨45,175,220⟩, ⟨46,194,240⟩, ⟨47,68,115⟩, ⟨48,208,256⟩, ⟨49,177,226⟩,
      ⟨50,130,180⟩, ⟨51,141,192⟩, ⟨52,223,275⟩, ⟨53,153,206⟩, ⟨54,182,236⟩, ⟨55,215,270⟩,
      ⟨56,62,118⟩, ⟨57,93,150⟩, ⟨58,98,156⟩, ⟨59,124,183⟩, ⟨60,199,259⟩, ⟨61,191,252⟩,
      ⟨63,148,211⟩, ⟨64,205,269⟩, ⟨65,186,251⟩, ⟨66,179,245⟩, ⟨67,196,263⟩, ⟨69,86,155⟩,
      ⟨71,126,197⟩, ⟨72,193,265⟩, ⟨73,159,232⟩, ⟨74,95,169⟩, ⟨75,87,162⟩, ⟨76,88,164⟩,
      ⟨77,173,250⟩, ⟨78,146,224⟩, ⟨79,142,221⟩, ⟨80,96,176⟩, ⟨81,154,235⟩, ⟨82,136,218⟩,
      ⟨83,181,264⟩, ⟨84,135,219⟩, ⟨89,111,200⟩, ⟨91,151,242⟩, ⟨92,152,244⟩, ⟨94,145,239⟩,
      ⟨97,107,204⟩, ⟨99,131,230⟩, ⟨100,147,247⟩, ⟨101,106,207⟩, ⟨102,158,260⟩, ⟨105,172,277⟩,
      ⟨108,117,225⟩, ⟨109,149,258⟩, ⟨110,127,237⟩, ⟨114,120,234⟩, ⟨125,128,253⟩, ⟨134,138,272⟩],[],[⟨112,113⟩]⟩
  | 93 => ⟨[⟨6,198,204⟩, ⟨8,157,165⟩, ⟨9,251,260⟩, ⟨10,175,185⟩, ⟨11,136,147⟩, ⟨12,194,206⟩,
      ⟨13,186,199⟩, ⟨14,256,270⟩, ⟨15,37,52⟩, ⟨16,224,240⟩, ⟨17,257,274⟩, ⟨18,74,92⟩,
      ⟨19,212,231⟩, ⟨20,219,239⟩, ⟨21,145,166⟩, ⟨22,216,238⟩, ⟨23,114,137⟩, ⟨24,62,86⟩,
      ⟨25,229,254⟩, ⟨26,236,262⟩, ⟨27,245,272⟩, ⟨28,173,201⟩, ⟨29,46,75⟩, ⟨30,67,97⟩,
      ⟨31,222,253⟩, ⟨32,226,258⟩, ⟨33,163,196⟩, ⟨34,209,243⟩, ⟨35,146,181⟩, ⟨36,232,268⟩,
      ⟨38,162,200⟩, ⟨39,179,218⟩, ⟨40,207,247⟩, ⟨41,203,244⟩, ⟨42,84,126⟩, ⟨43,182,225⟩,
      ⟨44,169,213⟩, ⟨45,90,135⟩, ⟨47,237,284⟩, ⟨48,104,152⟩, ⟨49,215,264⟩, ⟨50,227,277⟩,
      ⟨51,142,193⟩, ⟨53,119,172⟩, ⟨54,133,187⟩, ⟨55,197,252⟩, ⟨56,85,141⟩, ⟨57,191,248⟩,
      ⟨58,184,242⟩, ⟨59,171,230⟩, ⟨60,107,167⟩, ⟨61,109,170⟩, ⟨63,81,144⟩, ⟨64,68,132⟩,
      ⟨65,168,233⟩, ⟨66,87,153⟩, ⟨69,177,246⟩, ⟨70,138,208⟩, ⟨71,117,188⟩, ⟨72,139,211⟩,
      ⟨73,155,228⟩, ⟨76,134,210⟩, ⟨77,128,205⟩, ⟨78,195,273⟩, ⟨79,180,259⟩, ⟨80,94,174⟩,
      ⟨82,183,265⟩, ⟨83,202,285⟩, ⟨88,192,280⟩, ⟨89,160,249⟩, ⟨91,143,234⟩, ⟨93,189,282⟩,
      ⟨95,176,271⟩, ⟨96,190,286⟩, ⟨98,178,276⟩, ⟨99,124,223⟩, ⟨100,150,250⟩, ⟨101,116,217⟩,
      ⟨102,118,220⟩, ⟨103,111,214⟩, ⟨105,164,269⟩, ⟨106,149,255⟩, ⟨108,113,221⟩, ⟨110,125,235⟩,
      ⟨112,129,241⟩, ⟨115,151,266⟩, ⟨120,159,279⟩, ⟨121,154,275⟩, ⟨122,161,283⟩, ⟨123,158,281⟩,
      ⟨127,140,267⟩, ⟨130,148,278⟩, ⟨131,156,287⟩],[],[⟨261,263⟩]⟩
  | 97 => ⟨[⟨6,157,163⟩, ⟨8,217,225⟩, ⟨9,278,287⟩, ⟨10,254,264⟩, ⟨11,172,183⟩, ⟨12,279,291⟩,
      ⟨13,189,202⟩, ⟨14,241,255⟩, ⟨15,188,203⟩, ⟨16,247,263⟩, ⟨17,139,156⟩, ⟨18,137,155⟩,
      ⟨19,81,100⟩, ⟨20,213,233⟩, ⟨21,99,120⟩, ⟨22,111,133⟩, ⟨23,266,289⟩, ⟨24,192,216⟩,
      ⟨25,220,245⟩, ⟨26,150,176⟩, ⟨27,211,238⟩, ⟨28,180,208⟩, ⟨29,95,124⟩, ⟨30,206,236⟩,
      ⟨31,222,253⟩, ⟨32,256,288⟩, ⟨33,198,231⟩, ⟨34,243,277⟩, ⟨35,194,229⟩, ⟨36,232,268⟩,
      ⟨37,64,101⟩, ⟨38,221,259⟩, ⟨39,207,246⟩, ⟨40,210,250⟩, ⟨41,126,167⟩, ⟨42,257,299⟩,
      ⟨43,134,177⟩, ⟨44,182,226⟩, ⟨45,235,280⟩, ⟨46,92,138⟩, ⟨47,94,141⟩, ⟨48,170,218⟩,
      ⟨49,212,261⟩, ⟨50,104,154⟩, ⟨51,230,281⟩, ⟨52,148,200⟩, ⟨53,209,262⟩, ⟨54,219,273⟩,
      ⟨55,242,297⟩, ⟨56,71,127⟩, ⟨57,227,284⟩, ⟨58,85,143⟩, ⟨59,164,223⟩, ⟨60,215,275⟩,
      ⟨61,204,265⟩, ⟨62,175,237⟩, ⟨63,115,178⟩, ⟨65,159,224⟩, ⟨66,121,187⟩, ⟨67,191,258⟩,
      ⟨68,105,173⟩, ⟨69,102,171⟩, ⟨70,174,244⟩, ⟨72,118,190⟩, ⟨73,132,205⟩, ⟨74,186,260⟩,
      ⟨75,201,276⟩, ⟨76,84,160⟩, ⟨77,197,274⟩, ⟨78,91,169⟩, ⟨79,214,293⟩, ⟨80,113,193⟩,
      ⟨82,166,248⟩, ⟨83,98,181⟩, ⟨86,199,285⟩, ⟨87,97,184⟩, ⟨88,195,283⟩, ⟨89,151,240⟩,
      ⟨90,179,269⟩, ⟨93,158,251⟩, ⟨96,196,292⟩, ⟨103,131,234⟩, ⟨106,165,271⟩, ⟨108,144,252⟩,
      ⟨110,185,295⟩, ⟨112,116,228⟩, ⟨114,125,239⟩, ⟨117,153,270⟩, ⟨119,130,249⟩, ⟨122,145,267⟩,
      ⟨123,149,272⟩, ⟨128,168,296⟩, ⟨129,161,290⟩, ⟨135,147,282⟩, ⟨136,162,298⟩, ⟨140,146,286⟩,
      ⟨142,152,294⟩],[],[⟨107,109⟩]⟩
  | _ => ⟨[],[],[]⟩

end TwoHams.MixedTable
end

/- EvenMixedReuse -/
section
namespace TwoHams.MixedTable
abbrev originalPrefix (_w t : ℕ) := prefix6 t
end TwoHams.MixedTable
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

/- EvenMixedWidth6 -/
section
namespace TwoHams.EvenMixed.Width6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem big (t : ℕ) (lo : 2*6-4<t) (bound : bounded 6 t) :
    Certificate 0 6 t 0 2 := by
  have left : t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=23 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=33 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=39 ∨ t=40 ∨ t=41 ∨ t=42 ∨ t=43 ∨ t=44 ∨ t=45 ∨ t=46 ∨ t=47 ∨ t=48 ∨ t=49 ∨ t=50 ∨ t=51 ∨ t=52 ∨ t=53 ∨ t=54 ∨ t=55 ∨ t=56 ∨ t=57 ∨ t=58 ∨ t=59 ∨ t=60 ∨ t=61 ∨ t=62 ∨ t=63 ∨ t=64 ∨ t=65 ∨ t=66 ∨ t=67 ∨ t=68 ∨ t=69 ∨ t=70 ∨ t=71 ∨ t=72 ∨ t=73 ∨ t=74 ∨ t=75 ∨ t=76 ∨ t=77 ∨ t=78 ∨ t=79 ∨ t=81 ∨ t=82 ∨ t=83 ∨ t=85 ∨ t=86 ∨ t=89 ∨ t=90 ∨ t=93 ∨ t=97 := by
    simp only [bounded,seed] at bound
    split_ifs at bound <;> omega
  refine ⟨MixedTable.originalPrefix 6 t,MixedPlan.valid_of_check ?_,?_⟩ <;> rcases left with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem c0_1_2_0 : Certificate 0 6 0 1 2 := by
  refine ⟨⟨[],[⟨6,12,8,10⟩],[⟨9,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_1_2_0 : Certificate 0 6 1 1 2 := by
  refine ⟨⟨[⟨6,9,15⟩],[⟨8,14,10,12⟩],[⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_6_0 : Certificate 0 6 1 0 6 := by
  refine ⟨⟨[⟨6,8,14⟩],[],[⟨9,10⟩,⟨11,12⟩,⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_2_24 : Certificate 24 6 1 0 2 := by
  refine ⟨⟨[⟨6,8,10⟩],[],[⟨9,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_3_26 : Certificate 26 6 1 0 3 := by
  refine ⟨⟨[⟨6,8,12⟩],[],[⟨9,0⟩,⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_4_28 : Certificate 28 6 1 0 4 := by
  refine ⟨⟨[⟨6,10,12⟩],[],[⟨8,9⟩,⟨11,0⟩,⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_5_30 : Certificate 30 6 1 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩],[],[⟨9,10⟩,⟨11,0⟩,⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_1_2_0 : Certificate 0 6 2 1 2 := by
  refine ⟨⟨[⟨6,12,18⟩,⟨8,9,17⟩],[⟨10,16,11,15⟩],[⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_6_0 : Certificate 0 6 2 0 6 := by
  refine ⟨⟨[⟨6,9,15⟩,⟨8,10,18⟩],[],[⟨11,12⟩,⟨13,14⟩,⟨16,17⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_2_30 : Certificate 30 6 2 0 2 := by
  refine ⟨⟨[⟨6,8,14⟩,⟨9,10,11⟩],[],[⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_3_32 : Certificate 32 6 2 0 3 := by
  refine ⟨⟨[⟨6,11,15⟩,⟨8,10,14⟩],[],[⟨9,0⟩,⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_4_34 : Certificate 34 6 2 0 4 := by
  refine ⟨⟨[⟨6,10,16⟩,⟨8,12,14⟩],[],[⟨9,0⟩,⟨11,13⟩,⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_5_36 : Certificate 36 6 2 0 5 := by
  refine ⟨⟨[⟨6,13,17⟩,⟨8,12,16⟩],[],[⟨9,10⟩,⟨11,0⟩,⟨14,15⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_1_2_0 : Certificate 0 6 3 1 2 := by
  refine ⟨⟨[⟨6,15,21⟩,⟨8,12,20⟩,⟨9,10,19⟩],[⟨11,16,13,14⟩],[⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_6_0 : Certificate 0 6 3 0 6 := by
  refine ⟨⟨[⟨6,12,18⟩,⟨8,9,17⟩,⟨10,11,21⟩],[],[⟨13,14⟩,⟨15,16⟩,⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_2_36 : Certificate 36 6 3 0 2 := by
  refine ⟨⟨[⟨6,10,16⟩,⟨8,11,17⟩,⟨9,12,15⟩],[],[⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_3_38 : Certificate 38 6 3 0 3 := by
  refine ⟨⟨[⟨6,12,18⟩,⟨8,14,16⟩,⟨10,13,15⟩],[],[⟨9,11⟩,⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_4_40 : Certificate 40 6 3 0 4 := by
  refine ⟨⟨[⟨6,12,18⟩,⟨8,9,17⟩,⟨10,14,16⟩],[],[⟨11,0⟩,⟨13,15⟩,⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_5_42 : Certificate 42 6 3 0 5 := by
  refine ⟨⟨[⟨6,16,20⟩,⟨8,10,18⟩,⟨12,13,17⟩],[],[⟨9,11⟩,⟨14,15⟩,⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_1_2_0 : Certificate 0 6 4 1 2 := by
  refine ⟨⟨[⟨6,15,21⟩,⟨8,16,24⟩,⟨9,14,23⟩,⟨10,12,22⟩],[⟨11,20,13,18⟩],[⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_6_0 : Certificate 0 6 4 0 6 := by
  refine ⟨⟨[⟨6,16,22⟩,⟨8,9,17⟩,⟨10,14,24⟩,⟨11,12,23⟩],[],[⟨13,15⟩,⟨18,19⟩,⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_2_42 : Certificate 42 6 4 0 2 := by
  refine ⟨⟨[⟨6,16,20⟩,⟨8,9,17⟩,⟨10,14,18⟩,⟨11,12,19⟩],[],[⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_3_44 : Certificate 44 6 4 0 3 := by
  refine ⟨⟨[⟨6,15,21⟩,⟨8,12,20⟩,⟨10,16,18⟩,⟨13,14,17⟩],[],[⟨9,11⟩,⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_4_46 : Certificate 46 6 4 0 4 := by
  refine ⟨⟨[⟨6,16,22⟩,⟨8,18,20⟩,⟨11,14,21⟩,⟨12,15,19⟩],[],[⟨9,10⟩,⟨13,0⟩,⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_5_48 : Certificate 48 6 4 0 5 := by
  refine ⟨⟨[⟨6,9,15⟩,⟨8,17,23⟩,⟨10,12,22⟩,⟨14,16,18⟩],[],[⟨11,19⟩,⟨13,0⟩,⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_1_2_0 : Certificate 0 6 5 1 2 := by
  refine ⟨⟨[⟨6,16,22⟩,⟨8,17,25⟩,⟨9,18,27⟩,⟨10,13,23⟩,⟨12,14,26⟩],[⟨11,24,15,20⟩],[⟨19,21⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_4_0 : Certificate 0 6 5 0 4 := by
  refine ⟨⟨[⟨6,16,22⟩,⟨8,15,23⟩,⟨9,11,20⟩,⟨10,14,24⟩,⟨12,13,25⟩],[],[⟨17,18⟩,⟨19,21⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_2_48 : Certificate 48 6 5 0 2 := by
  refine ⟨⟨[⟨6,9,15⟩,⟨8,17,23⟩,⟨10,18,20⟩,⟨11,16,21⟩,⟨12,14,22⟩],[],[⟨13,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_3_50 : Certificate 50 6 5 0 3 := by
  refine ⟨⟨[⟨6,9,15⟩,⟨8,16,24⟩,⟨10,18,22⟩,⟨12,17,21⟩,⟨13,14,23⟩],[],[⟨11,0⟩,⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_1_2_0 : Certificate 0 6 6 1 2 := by
  refine ⟨⟨[⟨6,22,28⟩,⟨8,17,25⟩,⟨9,20,29⟩,⟨10,16,26⟩,⟨11,19,30⟩,⟨13,14,27⟩],[⟨12,21,15,18⟩],[⟨23,24⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_4_0 : Certificate 0 6 6 0 4 := by
  refine ⟨⟨[⟨6,18,24⟩,⟨8,17,25⟩,⟨9,10,19⟩,⟨11,16,27⟩,⟨12,14,26⟩,⟨13,15,28⟩],[],[⟨20,21⟩,⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_2_54 : Certificate 54 6 6 0 2 := by
  refine ⟨⟨[⟨6,9,15⟩,⟨8,11,19⟩,⟨10,16,26⟩,⟨12,17,25⟩,⟨13,20,21⟩,⟨14,18,22⟩],[],[⟨23,24⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_3_56 : Certificate 56 6 6 0 3 := by
  refine ⟨⟨[⟨6,18,24⟩,⟨8,13,21⟩,⟨9,11,20⟩,⟨10,15,25⟩,⟨12,17,27⟩,⟨14,16,26⟩],[],[⟨19,0⟩,⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c7_1_2_0 : Certificate 0 6 7 1 2 := by
  refine ⟨⟨[⟨6,14,20⟩,⟨8,11,19⟩,⟨9,18,27⟩,⟨10,22,32⟩,⟨12,21,33⟩,⟨13,17,30⟩,⟨15,16,31⟩],[⟨25,29,26,28⟩],[⟨23,24⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c7_0_4_0 : Certificate 0 6 7 0 4 := by
  refine ⟨⟨[⟨6,19,25⟩,⟨8,18,26⟩,⟨9,14,23⟩,⟨10,20,30⟩,⟨11,13,24⟩,⟨12,17,29⟩,⟨15,16,31⟩],[],[⟨21,22⟩,⟨27,28⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c7_0_2_60 : Certificate 60 6 7 0 2 := by
  refine ⟨⟨[⟨6,19,25⟩,⟨8,18,26⟩,⟨9,12,21⟩,⟨10,23,27⟩,⟨11,20,29⟩,⟨13,15,28⟩,⟨14,22,24⟩],[],[⟨16,17⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c7_0_3_62 : Certificate 62 6 7 0 3 := by
  refine ⟨⟨[⟨6,17,23⟩,⟨8,10,18⟩,⟨9,16,25⟩,⟨11,21,30⟩,⟨12,24,26⟩,⟨13,22,27⟩,⟨14,20,28⟩],[],[⟨15,19⟩,⟨29,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c8_1_2_0 : Certificate 0 6 8 1 2 := by
  refine ⟨⟨[⟨6,19,25⟩,⟨8,13,21⟩,⟨9,27,36⟩,⟨10,24,34⟩,⟨11,22,33⟩,⟨12,23,35⟩,⟨14,16,30⟩,⟨15,17,32⟩],[⟨18,28,20,26⟩],[⟨29,31⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c8_0_4_0 : Certificate 0 6 8 0 4 := by
  refine ⟨⟨[⟨6,18,24⟩,⟨8,21,29⟩,⟨9,19,28⟩,⟨10,17,27⟩,⟨11,15,26⟩,⟨12,22,34⟩,⟨13,20,33⟩,⟨14,16,30⟩],[],[⟨23,25⟩,⟨31,32⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c8_0_2_66 : Certificate 66 6 8 0 2 := by
  refine ⟨⟨[⟨6,18,24⟩,⟨8,9,17⟩,⟨10,26,30⟩,⟨11,21,32⟩,⟨12,23,31⟩,⟨14,15,29⟩,⟨16,22,28⟩,⟨19,20,27⟩],[],[⟨13,25⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c8_0_3_68 : Certificate 68 6 8 0 3 := by
  refine ⟨⟨[⟨6,18,24⟩,⟨8,9,17⟩,⟨10,13,23⟩,⟨12,20,32⟩,⟨14,25,29⟩,⟨15,26,27⟩,⟨16,22,30⟩,⟨19,21,28⟩],[],[⟨11,33⟩,⟨31,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem short0 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*0+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 0=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 0=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 0=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 0=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 0 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c0_1_2_0 e1_2.1 e1_2.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  omega

private theorem short1 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*1+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 1=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 1=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 1=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 1=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 1 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c1_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_6 : 0 ≤ q ∧ 6 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c1_0_6_0 e0_6.1 e0_6.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=0 ∧ h=4) ∨ (q=0 ∧ h=5) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_2_24 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_3_26 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_4_28 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_5_30 (by decide) (by decide) total (by decide)

private theorem short2 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*2+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 2=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 2=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 2=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 2=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 2 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c2_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_6 : 0 ≤ q ∧ 6 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c2_0_6_0 e0_6.1 e0_6.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=0 ∧ h=4) ∨ (q=0 ∧ h=5) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_2_30 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_3_32 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_4_34 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_5_36 (by decide) (by decide) total (by decide)

private theorem short3 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*3+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 3=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 3=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 3=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 3=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 3 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c3_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_6 : 0 ≤ q ∧ 6 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c3_0_6_0 e0_6.1 e0_6.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=0 ∧ h=4) ∨ (q=0 ∧ h=5) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_2_36 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_3_38 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_4_40 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_5_42 (by decide) (by decide) total (by decide)

private theorem short4 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*4+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 4=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 4=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 4=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 4=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 4 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c4_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_6 : 0 ≤ q ∧ 6 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c4_0_6_0 e0_6.1 e0_6.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) ∨ (q=0 ∧ h=4) ∨ (q=0 ∧ h=5) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_2_42 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_3_44 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_4_46 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_5_48 (by decide) (by decide) total (by decide)

private theorem short5 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*5+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 5=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 5=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 5=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 5=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 5 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c5_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c5_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c5_0_2_48 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c5_0_3_50 (by decide) (by decide) total (by decide)

private theorem short6 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*6+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 6=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 6=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 6=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 6=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 6 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c6_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c6_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_0_2_54 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_0_3_56 (by decide) (by decide) total (by decide)

private theorem short7 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*7+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 7=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 7=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 7=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 7=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 7 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c7_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c7_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c7_0_2_60 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c7_0_3_62 (by decide) (by decide) total (by decide)

private theorem short8 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 6+3*8+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 6=7 ∧ 8=1 ∧ h=2))
    (_hard : ¬(6=4 ∧ 8=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ 8=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ 8=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n 8 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c8_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c8_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c8_0_2_66 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c8_0_3_68 (by decide) (by decide) total (by decide)

theorem small {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (t q h : ℕ)
    (ht : t ≤ 2*6-4) (hh : 2 ≤ h) (total : 6+3*t+4*q+h=n/2-1)
    (exc : ¬(n=26 ∧ 6=7 ∧ t=1 ∧ h=2))
    (hard : ¬(6=4 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(6=7 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(6=6 ∧ t=0 ∧ q=0)) :
    ExtendsCirculant n 6 (bulk n t q 0 h) := by
  interval_cases t
  · exact short0 even hn q h hh total exc hard
  · exact short1 even hn q h hh total exc hard
  · exact short2 even hn q h hh total exc hard
  · exact short3 even hn q h hh total exc hard
  · exact short4 even hn q h hh total exc hard
  · exact short5 even hn q h hh total exc hard
  · exact short6 even hn q h hh total exc hard
  · exact short7 even hn q h hh total exc hard
  · exact short8 even hn q h hh total exc hard

end TwoHams.EvenMixed.Width6
end

/- EvenMixedLarge -/
section
namespace TwoHams.EvenMixed

theorem large_certificate {w t : ℕ} (lo : 4 ≤ w) (hi : w ≤ 7) (finite : ∀ s, 2*w-4<s → bounded w s → Certificate 0 w s 0 2) (large : 2*w-4<t) :
    Certificate 0 w t 0 2 := by
  by_cases b : bounded w t
  · exact finite t large b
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
      apply finite s low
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

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1.H3]
  intro n ev hn inst w t q h eq hh total exc hard
  subst w
  by_cases span : 2*6-4<t
  · exact EvenMixed.Certificate.complete ev hn (Or.inl rfl) (EvenMixed.large_certificate (by decide) (by decide) EvenMixed.Width6.big span) (Nat.zero_le _) hh total (by omega)
  exact EvenMixed.Width6.small ev hn t q h (by omega) hh total exc hard
