import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H2_R1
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

private theorem c4_1_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 1 1 2 := by
  refine ⟨⟨[⟨5,6,11⟩],
      [⟨7,10,8,9⟩],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 1 0 4 := by
  refine ⟨⟨[⟨5,6,11⟩],
      [],
      [⟨7,8⟩, ⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_2_19 : ∃ P : MixedPlan, P.Valid 19 4 1 0 2 := by
  refine ⟨⟨[⟨5,6,8⟩],
      [],
      [⟨7,9⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_1_0_3_21 : ∃ P : MixedPlan, P.Valid 21 4 1 0 3 := by
  refine ⟨⟨[⟨5,6,10⟩],
      [],
      [⟨7,9⟩, ⟨8,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 2 1 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩],
      [⟨9,13,10,12⟩],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 2 0 4 := by
  refine ⟨⟨[⟨5,9,14⟩, ⟨6,7,13⟩],
      [],
      [⟨8,10⟩, ⟨11,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_2_25 : ∃ P : MixedPlan, P.Valid 25 4 2 0 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,10⟩],
      [],
      [⟨9,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_2_0_3_27 : ∃ P : MixedPlan, P.Valid 27 4 2 0 3 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,12⟩],
      [],
      [⟨9,10⟩, ⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 3 1 2 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨6,12,18⟩, ⟨7,10,17⟩],
      [⟨8,16,9,15⟩],
      [⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 3 0 4 := by
  refine ⟨⟨[⟨5,12,17⟩, ⟨6,10,16⟩, ⟨7,8,15⟩],
      [],
      [⟨9,11⟩, ⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_2_31 : ∃ P : MixedPlan, P.Valid 31 4 3 0 2 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩, ⟨9,10,12⟩],
      [],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_3_0_3_33 : ∃ P : MixedPlan, P.Valid 33 4 3 0 3 := by
  refine ⟨⟨[⟨5,6,11⟩, ⟨7,8,15⟩, ⟨9,10,14⟩],
      [],
      [⟨12,13⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 4 4 1 2 := by
  refine ⟨⟨[⟨5,17,22⟩, ⟨6,15,21⟩, ⟨7,13,20⟩, ⟨8,11,19⟩],
      [⟨12,18,14,16⟩],
      [⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_4_0 : ∃ P : MixedPlan, P.Valid 0 4 4 0 4 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨6,13,19⟩, ⟨7,11,18⟩, ⟨8,9,17⟩],
      [],
      [⟨10,12⟩, ⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_2_37 : ∃ P : MixedPlan, P.Valid 37 4 4 0 2 := by
  refine ⟨⟨[⟨5,13,18⟩, ⟨6,11,17⟩, ⟨7,9,16⟩, ⟨8,14,15⟩],
      [],
      [⟨10,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c4_4_0_3_39 : ∃ P : MixedPlan, P.Valid 39 4 4 0 3 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨6,12,18⟩, ⟨7,10,17⟩, ⟨11,13,15⟩],
      [],
      [⟨8,9⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 1 1 2 := by
  refine ⟨⟨[⟨5,7,12⟩],
      [⟨8,11,9,10⟩],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 1 0 4 := by
  refine ⟨⟨[⟨5,7,12⟩],
      [],
      [⟨8,9⟩, ⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_2_21 : ∃ P : MixedPlan, P.Valid 21 5 1 0 2 := by
  refine ⟨⟨[⟨5,7,9⟩],
      [],
      [⟨8,10⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_1_0_3_23 : ∃ P : MixedPlan, P.Valid 23 5 1 0 3 := by
  refine ⟨⟨[⟨5,7,11⟩],
      [],
      [⟨8,9⟩, ⟨10,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 2 1 2 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,17⟩],
      [⟨10,14,11,13⟩],
      [⟨15,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 2 0 4 := by
  refine ⟨⟨[⟨5,9,14⟩, ⟨7,8,15⟩],
      [],
      [⟨10,12⟩, ⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_2_27 : ∃ P : MixedPlan, P.Valid 27 5 2 0 2 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,10⟩],
      [],
      [⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_2_0_3_29 : ∃ P : MixedPlan, P.Valid 29 5 2 0 3 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,10,11⟩],
      [],
      [⟨9,13⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 3 1 2 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨7,12,19⟩, ⟨8,10,18⟩],
      [⟨13,17,14,16⟩],
      [⟨9,11⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 3 0 4 := by
  refine ⟨⟨[⟨5,10,15⟩, ⟨7,11,18⟩, ⟨8,9,17⟩],
      [],
      [⟨12,13⟩, ⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_2_33 : ∃ P : MixedPlan, P.Valid 33 5 3 0 2 := by
  refine ⟨⟨[⟨5,11,16⟩, ⟨7,8,15⟩, ⟨9,10,14⟩],
      [],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_3_0_3_35 : ∃ P : MixedPlan, P.Valid 35 5 3 0 3 := by
  refine ⟨⟨[⟨5,7,12⟩, ⟨8,9,17⟩, ⟨10,11,14⟩],
      [],
      [⟨13,15⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 4 1 2 := by
  refine ⟨⟨[⟨5,18,23⟩, ⟨7,15,22⟩, ⟨8,13,21⟩, ⟨9,11,20⟩],
      [⟨10,19,12,17⟩],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 4 0 4 := by
  refine ⟨⟨[⟨5,16,21⟩, ⟨7,11,18⟩, ⟨8,12,20⟩, ⟨9,10,19⟩],
      [],
      [⟨13,14⟩, ⟨15,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_2_39 : ∃ P : MixedPlan, P.Valid 39 5 4 0 2 := by
  refine ⟨⟨[⟨5,14,19⟩, ⟨7,11,18⟩, ⟨8,15,16⟩, ⟨9,13,17⟩],
      [],
      [⟨10,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_4_0_3_41 : ∃ P : MixedPlan, P.Valid 41 5 4 0 3 := by
  refine ⟨⟨[⟨5,15,20⟩, ⟨7,12,19⟩, ⟨8,10,18⟩, ⟨11,13,17⟩],
      [],
      [⟨9,16⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 5 1 2 := by
  refine ⟨⟨[⟨5,21,26⟩, ⟨7,18,25⟩, ⟨8,16,24⟩, ⟨9,14,23⟩, ⟨10,12,22⟩],
      [⟨11,17,13,15⟩],
      [⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 5 0 4 := by
  refine ⟨⟨[⟨5,19,24⟩, ⟨7,16,23⟩, ⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [],
      [⟨14,15⟩, ⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_2_45 : ∃ P : MixedPlan, P.Valid 45 5 5 0 2 := by
  refine ⟨⟨[⟨5,17,22⟩, ⟨7,14,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩, ⟨11,16,18⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_5_0_3_47 : ∃ P : MixedPlan, P.Valid 47 5 5 0 3 := by
  refine ⟨⟨[⟨5,18,23⟩, ⟨7,15,22⟩, ⟨8,13,21⟩, ⟨9,11,20⟩, ⟨12,16,19⟩],
      [],
      [⟨10,17⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_1_2_0 : ∃ P : MixedPlan, P.Valid 0 5 6 1 2 := by
  refine ⟨⟨[⟨5,24,29⟩, ⟨7,21,28⟩, ⟨8,19,27⟩, ⟨9,17,26⟩, ⟨10,15,25⟩, ⟨11,12,23⟩],
      [⟨16,22,18,20⟩],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_4_0 : ∃ P : MixedPlan, P.Valid 0 5 6 0 4 := by
  refine ⟨⟨[⟨5,22,27⟩, ⟨7,19,26⟩, ⟨8,13,21⟩, ⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [],
      [⟨15,17⟩, ⟨18,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_2_51 : ∃ P : MixedPlan, P.Valid 51 5 6 0 2 := by
  refine ⟨⟨[⟨5,20,25⟩, ⟨7,17,24⟩, ⟨8,15,23⟩, ⟨9,10,19⟩, ⟨11,18,22⟩, ⟨14,16,21⟩],
      [],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c5_6_0_3_53 : ∃ P : MixedPlan, P.Valid 53 5 6 0 3 := by
  refine ⟨⟨[⟨5,21,26⟩, ⟨7,18,25⟩, ⟨8,16,24⟩, ⟨9,11,20⟩, ⟨10,13,23⟩, ⟨14,17,22⟩],
      [],
      [⟨12,19⟩, ⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short4_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 1 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_1_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_1_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_1_0_2_19 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_1_0_3_21 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 2 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_2_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_2_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_2_0_2_25 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_2_0_3_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 3 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_3_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_3_0_2_31 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_3_0_3_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short4_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 4+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 4 4 h) (extra : 4=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 4))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c4_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c4_4_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c4_4_0_2_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c4_4_0_3_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 1 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_1_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_1_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_1_0_2_21 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_1_0_3_23 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 2 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_2_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_2_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_2_0_2_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_2_0_3_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 3 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_3_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_3_0_2_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_3_0_3_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 4 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_4_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_4_0_2_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_4_0_3_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_5 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*5+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 5 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 5 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_5_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_5_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_5_0_2_45 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_5_0_3_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short5_6 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 5+3*6+4*q+h=n/2)
    (exc : ¬ Exceptional n 5 6 h) (extra : 5=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    Realizes (Circulant n (jumps 5))ᶜ (bulk n 6 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c5_6_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c5_6_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c5_6_0_2_51 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c5_6_0_3_53 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

theorem realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w t q h : ℕ) (hw : 4 ≤ w) (up : w ≤ 5) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ Exceptional n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl
    · exact short4_1 odd pairs q h hh total exc extra
    · exact short4_2 odd pairs q h hh total exc extra
    · exact short4_3 odd pairs q h hh total exc extra
    · exact short4_4 odd pairs q h hh total exc extra
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact short5_1 odd pairs q h hh total exc extra
    · exact short5_2 odd pairs q h hh total exc extra
    · exact short5_3 odd pairs q h hh total exc extra
    · exact short5_4 odd pairs q h hh total exc extra
    · exact short5_5 odd pairs q h hh total exc extra
    · exact short5_6 odd pairs q h hh total exc extra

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

/- MixedPrefix4 -/
section
namespace TwoHams.MixedTable

private def prefix4 : ℕ → MixedPlan
  | 0 => ⟨[],[],[⟨5,6⟩]⟩
  | 5 => ⟨[⟨5,14,19⟩, ⟨6,12,18⟩, ⟨7,13,20⟩, ⟨8,9,17⟩, ⟨10,11,21⟩],[],[⟨15,16⟩]⟩
  | 6 => ⟨[⟨5,14,19⟩, ⟨6,18,24⟩, ⟨7,16,23⟩, ⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],[],[⟨15,17⟩]⟩
  | 7 => ⟨[⟨5,17,22⟩, ⟨6,19,25⟩, ⟨7,13,20⟩, ⟨8,10,18⟩, ⟨9,15,24⟩, ⟨11,16,27⟩,
      ⟨12,14,26⟩],[],[⟨21,23⟩]⟩
  | 8 => ⟨[⟨5,24,29⟩, ⟨6,15,21⟩, ⟨7,18,25⟩, ⟨8,11,19⟩, ⟨9,17,26⟩, ⟨10,20,30⟩,
      ⟨12,16,28⟩, ⟨13,14,27⟩],[],[⟨22,23⟩]⟩
  | 9 => ⟨[⟨5,20,25⟩, ⟨6,24,30⟩, ⟨7,21,28⟩, ⟨8,18,26⟩, ⟨9,23,32⟩, ⟨10,17,27⟩,
      ⟨11,22,33⟩, ⟨12,19,31⟩, ⟨13,16,29⟩],[],[⟨14,15⟩]⟩
  | 10 => ⟨[⟨5,16,21⟩, ⟨6,26,32⟩, ⟨7,29,36⟩, ⟨8,23,31⟩, ⟨9,13,22⟩, ⟨10,24,34⟩,
      ⟨11,17,28⟩, ⟨12,18,30⟩, ⟨14,19,33⟩, ⟨15,20,35⟩],[],[⟨25,27⟩]⟩
  | 11 => ⟨[⟨5,27,32⟩, ⟨6,30,36⟩, ⟨7,24,31⟩, ⟨8,21,29⟩, ⟨9,17,26⟩, ⟨10,18,28⟩,
      ⟨11,14,25⟩, ⟨12,22,34⟩, ⟨13,20,33⟩, ⟨15,23,38⟩, ⟨16,19,35⟩],[],[⟨37,39⟩]⟩
  | 12 => ⟨[⟨5,27,32⟩, ⟨6,19,25⟩, ⟨7,35,42⟩, ⟨8,22,30⟩, ⟨9,28,37⟩, ⟨10,21,31⟩,
      ⟨11,23,34⟩, ⟨12,24,36⟩, ⟨13,26,39⟩, ⟨14,15,29⟩, ⟨16,17,33⟩, ⟨18,20,38⟩],[],[⟨40,41⟩]⟩
  | 14 => ⟨[⟨5,23,28⟩, ⟨6,26,32⟩, ⟨7,41,48⟩, ⟨8,39,47⟩, ⟨9,24,33⟩, ⟨10,35,45⟩,
      ⟨11,20,31⟩, ⟨12,34,46⟩, ⟨13,17,30⟩, ⟨14,29,43⟩, ⟨15,27,42⟩, ⟨16,21,37⟩,
      ⟨18,22,40⟩, ⟨19,25,44⟩],[],[⟨36,38⟩]⟩
  | 15 => ⟨[⟨5,41,46⟩, ⟨6,36,42⟩, ⟨7,32,39⟩, ⟨8,26,34⟩, ⟨9,40,49⟩, ⟨10,38,48⟩,
      ⟨11,33,44⟩, ⟨12,31,43⟩, ⟨13,17,30⟩, ⟨14,15,29⟩, ⟨16,35,51⟩, ⟨18,19,37⟩,
      ⟨20,27,47⟩, ⟨21,24,45⟩, ⟨22,28,50⟩],[],[⟨23,25⟩]⟩
  | 16 => ⟨[⟨5,28,33⟩, ⟨6,42,48⟩, ⟨7,24,31⟩, ⟨8,37,45⟩, ⟨9,43,52⟩, ⟨10,41,51⟩,
      ⟨11,29,40⟩, ⟨12,32,44⟩, ⟨13,25,38⟩, ⟨14,22,36⟩, ⟨15,34,49⟩, ⟨16,23,39⟩,
      ⟨17,18,35⟩, ⟨19,27,46⟩, ⟨20,30,50⟩, ⟨21,26,47⟩],[],[⟨53,54⟩]⟩
  | 18 => ⟨[⟨5,10,15⟩, ⟨6,41,47⟩, ⟨7,46,53⟩, ⟨8,24,32⟩, ⟨9,50,59⟩, ⟨11,40,51⟩,
      ⟨12,30,42⟩, ⟨13,39,52⟩, ⟨14,31,45⟩, ⟨16,44,60⟩, ⟨17,38,55⟩, ⟨18,25,43⟩,
      ⟨19,29,48⟩, ⟨20,36,56⟩, ⟨21,37,58⟩, ⟨22,27,49⟩, ⟨23,34,57⟩, ⟨26,28,54⟩],[],[⟨33,35⟩]⟩
  | 19 => ⟨[⟨5,47,52⟩, ⟨6,17,23⟩, ⟨7,43,50⟩, ⟨8,40,48⟩, ⟨9,29,38⟩, ⟨10,39,49⟩,
      ⟨11,46,57⟩, ⟨12,24,36⟩, ⟨13,21,34⟩, ⟨14,41,55⟩, ⟨15,45,60⟩, ⟨16,42,58⟩,
      ⟨18,26,44⟩, ⟨19,37,56⟩, ⟨20,31,51⟩, ⟨22,32,54⟩, ⟨25,28,53⟩, ⟨27,35,62⟩,
      ⟨30,33,63⟩],[],[⟨59,61⟩]⟩
  | 20 => ⟨[⟨5,41,46⟩, ⟨6,50,56⟩, ⟨7,37,44⟩, ⟨8,40,48⟩, ⟨9,12,21⟩, ⟨10,53,63⟩,
      ⟨11,51,62⟩, ⟨13,47,60⟩, ⟨14,35,49⟩, ⟨15,42,57⟩, ⟨16,36,52⟩, ⟨17,28,45⟩,
      ⟨18,20,38⟩, ⟨19,24,43⟩, ⟨22,39,61⟩, ⟨23,32,55⟩, ⟨25,29,54⟩, ⟨26,33,59⟩,
      ⟨27,31,58⟩, ⟨30,34,64⟩],[],[⟨65,66⟩]⟩
  | 22 => ⟨[⟨5,53,58⟩, ⟨6,28,34⟩, ⟨7,30,37⟩, ⟨8,32,40⟩, ⟨9,62,71⟩, ⟨10,55,65⟩,
      ⟨11,43,54⟩, ⟨12,24,36⟩, ⟨13,51,64⟩, ⟨14,42,56⟩, ⟨15,52,67⟩, ⟨16,17,33⟩,
      ⟨18,45,63⟩, ⟨19,47,66⟩, ⟨20,39,59⟩, ⟨21,49,70⟩, ⟨22,35,57⟩, ⟨23,38,61⟩,
      ⟨25,44,69⟩, ⟨26,46,72⟩, ⟨27,41,68⟩, ⟨29,31,60⟩],[],[⟨48,50⟩]⟩
  | 23 => ⟨[⟨5,45,50⟩, ⟨6,37,43⟩, ⟨7,40,47⟩, ⟨8,66,74⟩, ⟨9,64,73⟩, ⟨10,62,72⟩,
      ⟨11,60,71⟩, ⟨12,58,70⟩, ⟨13,56,69⟩, ⟨14,53,67⟩, ⟨15,29,44⟩, ⟨16,36,52⟩,
      ⟨17,32,49⟩, ⟨18,28,46⟩, ⟨19,22,41⟩, ⟨20,39,59⟩, ⟨21,42,63⟩, ⟨23,38,61⟩,
      ⟨24,30,54⟩, ⟨25,26,51⟩, ⟨27,48,75⟩, ⟨31,34,65⟩, ⟨33,35,68⟩],[],[⟨55,57⟩]⟩
  | 24 => ⟨[⟨5,52,57⟩, ⟨6,53,59⟩, ⟨7,56,63⟩, ⟨8,36,44⟩, ⟨9,67,76⟩, ⟨10,45,55⟩,
      ⟨11,62,73⟩, ⟨14,51,65⟩, ⟨15,60,75⟩, ⟨16,17,33⟩, ⟨18,23,41⟩, ⟨19,49,68⟩,
      ⟨20,34,54⟩, ⟨21,37,58⟩, ⟨22,48,70⟩, ⟨24,40,64⟩, ⟨25,46,71⟩, ⟨26,35,61⟩,
      ⟨27,50,77⟩, ⟨28,38,66⟩, ⟨29,43,72⟩, ⟨30,39,69⟩, ⟨31,47,78⟩, ⟨32,42,74⟩],[],[⟨12,13⟩]⟩
  | 26 => ⟨[⟨5,65,70⟩, ⟨6,78,84⟩, ⟨7,52,59⟩, ⟨8,75,83⟩, ⟨9,73,82⟩, ⟨10,56,66⟩,
      ⟨11,43,54⟩, ⟨12,49,61⟩, ⟨13,22,35⟩, ⟨14,37,51⟩, ⟨15,45,60⟩, ⟨16,18,34⟩,
      ⟨17,47,64⟩, ⟨19,57,76⟩, ⟨20,38,58⟩, ⟨21,41,62⟩, ⟨23,30,53⟩, ⟨24,39,63⟩,
      ⟨25,42,67⟩, ⟨26,55,81⟩, ⟨27,44,71⟩, ⟨28,40,68⟩, ⟨29,50,79⟩, ⟨31,46,77⟩,
      ⟨32,48,80⟩, ⟨33,36,69⟩],[],[⟨72,74⟩]⟩
  | 27 => ⟨[⟨5,77,82⟩, ⟨6,62,68⟩, ⟨7,59,66⟩, ⟨8,56,64⟩, ⟨9,67,76⟩, ⟨10,73,83⟩,
      ⟨11,44,55⟩, ⟨12,45,57⟩, ⟨13,72,85⟩, ⟨14,70,84⟩, ⟨15,48,63⟩, ⟨16,65,81⟩,
      ⟨17,30,47⟩, ⟨18,33,51⟩, ⟨19,50,69⟩, ⟨20,29,49⟩, ⟨21,54,75⟩, ⟨22,58,80⟩,
      ⟨23,37,60⟩, ⟨24,28,52⟩, ⟨26,35,61⟩, ⟨31,43,74⟩, ⟨32,39,71⟩, ⟨34,53,87⟩,
      ⟨36,42,78⟩, ⟨38,41,79⟩, ⟨40,46,86⟩],[],[⟨25,27⟩]⟩
  | 28 => ⟨[⟨5,70,75⟩, ⟨6,66,72⟩, ⟨7,8,15⟩, ⟨9,10,19⟩, ⟨11,63,74⟩, ⟨12,55,67⟩,
      ⟨13,64,77⟩, ⟨14,59,73⟩, ⟨16,65,81⟩, ⟨17,27,44⟩, ⟨18,50,68⟩, ⟨20,41,61⟩,
      ⟨21,48,69⟩, ⟨22,56,78⟩, ⟨23,53,76⟩, ⟨24,62,86⟩, ⟨25,60,85⟩, ⟨26,31,57⟩,
      ⟨28,51,79⟩, ⟨29,54,83⟩, ⟨30,58,88⟩, ⟨34,46,80⟩, ⟨35,36,71⟩, ⟨37,47,84⟩,
      ⟨38,52,90⟩, ⟨39,43,82⟩, ⟨40,49,89⟩, ⟨42,45,87⟩],[],[⟨32,33⟩]⟩
  | 30 => ⟨[⟨5,71,76⟩, ⟨6,18,24⟩, ⟨7,77,84⟩, ⟨8,12,20⟩, ⟨9,46,55⟩, ⟨10,48,58⟩,
      ⟨11,75,86⟩, ⟨13,53,66⟩, ⟨14,69,83⟩, ⟨15,52,67⟩, ⟨16,54,70⟩, ⟨17,56,73⟩,
      ⟨19,63,82⟩, ⟨21,28,49⟩, ⟨22,68,90⟩, ⟨23,57,80⟩, ⟨25,64,89⟩, ⟨26,62,88⟩,
      ⟨27,65,92⟩, ⟨29,50,79⟩, ⟨30,31,61⟩, ⟨32,42,74⟩, ⟨33,39,72⟩, ⟨34,59,93⟩,
      ⟨35,60,95⟩, ⟨36,45,81⟩, ⟨37,41,78⟩, ⟨38,47,85⟩, ⟨40,51,91⟩, ⟨43,44,87⟩],[],[⟨94,96⟩]⟩
  | 31 => ⟨[⟨5,61,66⟩, ⟨6,63,69⟩, ⟨7,28,35⟩, ⟨8,67,75⟩, ⟨9,50,59⟩, ⟨10,85,95⟩,
      ⟨11,73,84⟩, ⟨12,82,94⟩, ⟨13,80,93⟩, ⟨14,34,48⟩, ⟨15,74,89⟩, ⟨16,71,87⟩,
      ⟨17,51,68⟩, ⟨18,42,60⟩, ⟨19,53,72⟩, ⟨20,76,96⟩, ⟨21,43,64⟩, ⟨22,56,78⟩,
      ⟨23,24,47⟩, ⟨25,45,70⟩, ⟨26,57,83⟩, ⟨27,31,58⟩, ⟨29,62,91⟩, ⟨30,49,79⟩,
      ⟨32,54,86⟩, ⟨33,65,98⟩, ⟨36,52,88⟩, ⟨37,55,92⟩, ⟨38,39,77⟩, ⟨40,41,81⟩,
      ⟨44,46,90⟩],[],[⟨97,99⟩]⟩
  | 32 => ⟨[⟨5,95,100⟩, ⟨6,57,63⟩, ⟨7,48,55⟩, ⟨8,59,67⟩, ⟨9,47,56⟩, ⟨10,52,62⟩,
      ⟨11,87,98⟩, ⟨12,85,97⟩, ⟨13,83,96⟩, ⟨14,80,94⟩, ⟨15,77,92⟩, ⟨16,74,90⟩,
      ⟨17,71,88⟩, ⟨18,64,82⟩, ⟨19,60,79⟩, ⟨20,61,81⟩, ⟨21,72,93⟩, ⟨22,69,91⟩,
      ⟨23,43,66⟩, ⟨24,30,54⟩, ⟨25,28,53⟩, ⟨26,44,70⟩, ⟨27,38,65⟩, ⟨29,39,68⟩,
      ⟨31,58,89⟩, ⟨32,46,78⟩, ⟨33,51,84⟩, ⟨34,42,76⟩, ⟨35,40,75⟩, ⟨36,37,73⟩,
      ⟨41,45,86⟩, ⟨49,50,99⟩],[],[⟨101,102⟩]⟩
  | 34 => ⟨[⟨5,89,94⟩, ⟨6,95,101⟩, ⟨7,93,100⟩, ⟨8,13,21⟩, ⟨9,57,66⟩, ⟨10,88,98⟩,
      ⟨11,18,29⟩, ⟨12,74,86⟩, ⟨14,69,83⟩, ⟨15,26,41⟩, ⟨16,80,96⟩, ⟨17,75,92⟩,
      ⟨19,72,91⟩, ⟨20,82,102⟩, ⟨22,54,76⟩, ⟨23,44,67⟩, ⟨24,55,79⟩, ⟨25,46,71⟩,
      ⟨27,63,90⟩, ⟨28,49,77⟩, ⟨30,48,78⟩, ⟨31,50,81⟩, ⟨32,52,84⟩, ⟨33,70,103⟩,
      ⟨34,53,87⟩, ⟨35,64,99⟩, ⟨36,37,73⟩, ⟨38,68,106⟩, ⟨39,58,97⟩, ⟨40,65,105⟩,
      ⟨42,43,85⟩, ⟨45,59,104⟩, ⟨47,61,108⟩, ⟨51,56,107⟩],[],[⟨60,62⟩]⟩
  | 35 => ⟨[⟨5,78,83⟩, ⟨6,66,72⟩, ⟨7,56,63⟩, ⟨8,62,70⟩, ⟨9,86,95⟩, ⟨10,16,26⟩,
      ⟨11,74,85⟩, ⟨12,93,105⟩, ⟨13,91,104⟩, ⟨14,87,101⟩, ⟨15,35,50⟩, ⟨17,89,106⟩,
      ⟨18,57,75⟩, ⟨19,71,90⟩, ⟨20,44,64⟩, ⟨21,46,67⟩, ⟨22,55,77⟩, ⟨23,61,84⟩,
      ⟨24,68,92⟩, ⟨25,28,53⟩, ⟨27,81,108⟩, ⟨29,82,111⟩, ⟨30,80,110⟩, ⟨31,76,107⟩,
      ⟨32,33,65⟩, ⟨34,39,73⟩, ⟨36,58,94⟩, ⟨37,42,79⟩, ⟨38,60,98⟩, ⟨40,69,109⟩,
      ⟨41,47,88⟩, ⟨43,59,102⟩, ⟨45,51,96⟩, ⟨48,52,100⟩, ⟨49,54,103⟩],[],[⟨97,99⟩]⟩
  | 36 => ⟨[⟨5,65,70⟩, ⟨6,60,66⟩, ⟨7,72,79⟩, ⟨8,37,45⟩, ⟨9,39,48⟩, ⟨10,52,62⟩,
      ⟨11,99,110⟩, ⟨12,97,109⟩, ⟨13,95,108⟩, ⟨14,92,106⟩, ⟨15,89,104⟩, ⟨16,86,102⟩,
      ⟨17,83,100⟩, ⟨18,80,98⟩, ⟨19,77,96⟩, ⟨20,56,76⟩, ⟨21,64,85⟩, ⟨22,53,75⟩,
      ⟨23,34,57⟩, ⟨24,69,93⟩, ⟨25,78,103⟩, ⟨26,61,87⟩, ⟨27,47,74⟩, ⟨28,63,91⟩,
      ⟨29,55,84⟩, ⟨30,38,68⟩, ⟨31,81,112⟩, ⟨32,41,73⟩, ⟨33,49,82⟩, ⟨35,59,94⟩,
      ⟨36,71,107⟩, ⟨40,50,90⟩, ⟨42,46,88⟩, ⟨43,58,101⟩, ⟨44,67,111⟩, ⟨51,54,105⟩],[],[⟨113,114⟩]⟩
  | 38 => ⟨[⟨5,58,63⟩, ⟨6,54,60⟩, ⟨7,103,110⟩, ⟨8,108,116⟩, ⟨9,59,68⟩, ⟨10,72,82⟩,
      ⟨11,102,113⟩, ⟨12,99,111⟩, ⟨13,76,89⟩, ⟨14,100,114⟩, ⟨15,69,84⟩, ⟨16,104,120⟩,
      ⟨17,70,87⟩, ⟨18,67,85⟩, ⟨19,88,107⟩, ⟨20,92,112⟩, ⟨21,53,74⟩, ⟨22,55,77⟩,
      ⟨23,86,109⟩, ⟨24,93,117⟩, ⟨25,80,105⟩, ⟨26,49,75⟩, ⟨27,64,91⟩, ⟨28,78,106⟩,
      ⟨29,52,81⟩, ⟨30,31,61⟩, ⟨32,33,65⟩, ⟨34,62,96⟩, ⟨35,66,101⟩, ⟨37,46,83⟩,
      ⟨39,56,95⟩, ⟨40,79,119⟩, ⟨41,57,98⟩, ⟨42,48,90⟩, ⟨43,51,94⟩, ⟨44,71,115⟩,
      ⟨45,73,118⟩, ⟨47,50,97⟩],[],[⟨36,38⟩]⟩
  | 39 => ⟨[⟨5,58,63⟩, ⟨6,70,76⟩, ⟨7,59,66⟩, ⟨8,27,35⟩, ⟨9,112,121⟩, ⟨10,99,109⟩,
      ⟨11,108,119⟩, ⟨12,62,74⟩, ⟨13,104,117⟩, ⟨14,101,115⟩, ⟨15,98,113⟩, ⟨16,95,111⟩,
      ⟨17,73,90⟩, ⟨18,89,107⟩, ⟨19,86,105⟩, ⟨20,83,103⟩, ⟨21,81,102⟩, ⟨22,78,100⟩,
      ⟨23,57,80⟩, ⟨24,82,106⟩, ⟨25,72,97⟩, ⟨26,61,87⟩, ⟨28,32,60⟩, ⟨29,56,85⟩,
      ⟨30,45,75⟩, ⟨31,65,96⟩, ⟨33,44,77⟩, ⟨34,37,71⟩, ⟨36,48,84⟩, ⟨38,53,91⟩,
      ⟨39,49,88⟩, ⟨40,52,92⟩, ⟨41,79,120⟩, ⟨42,68,110⟩, ⟨43,51,94⟩, ⟨46,47,93⟩,
      ⟨50,64,114⟩, ⟨54,69,123⟩, ⟨55,67,122⟩],[],[⟨116,118⟩]⟩
  | 40 => ⟨[⟨5,48,53⟩, ⟨6,118,124⟩, ⟨7,96,103⟩, ⟨8,77,85⟩, ⟨9,66,75⟩, ⟨10,83,93⟩,
      ⟨11,111,122⟩, ⟨12,109,121⟩, ⟨13,102,115⟩, ⟨14,98,112⟩, ⟨15,101,116⟩, ⟨16,84,100⟩,
      ⟨17,82,99⟩, ⟨18,92,110⟩, ⟨19,89,108⟩, ⟨20,86,106⟩, ⟨21,104,125⟩, ⟨22,45,67⟩,
      ⟨23,74,97⟩, ⟨24,47,71⟩, ⟨25,36,61⟩, ⟨26,87,113⟩, ⟨27,54,81⟩, ⟨28,60,88⟩,
      ⟨29,41,70⟩, ⟨30,49,79⟩, ⟨31,95,126⟩, ⟨32,37,69⟩, ⟨33,58,91⟩, ⟨34,42,76⟩,
      ⟨35,43,78⟩, ⟨38,56,94⟩, ⟨39,51,90⟩, ⟨40,80,120⟩, ⟨44,63,107⟩, ⟨46,59,105⟩,
      ⟨50,64,114⟩, ⟨52,65,117⟩, ⟨55,68,123⟩, ⟨57,62,119⟩],[],[⟨72,73⟩]⟩
  | 42 => ⟨[⟨5,102,107⟩, ⟨6,68,74⟩, ⟨7,99,106⟩, ⟨8,50,58⟩, ⟨9,82,91⟩, ⟨10,116,126⟩,
      ⟨11,118,129⟩, ⟨12,61,73⟩, ⟨13,56,69⟩, ⟨14,109,123⟩, ⟨15,27,42⟩, ⟨16,101,117⟩,
      ⟨17,93,110⟩, ⟨18,96,114⟩, ⟨19,62,81⟩, ⟨20,40,60⟩, ⟨21,24,45⟩, ⟨22,89,111⟩,
      ⟨23,52,75⟩, ⟨25,79,104⟩, ⟨26,71,97⟩, ⟨28,57,85⟩, ⟨29,90,119⟩, ⟨30,92,122⟩,
      ⟨31,77,108⟩, ⟨32,95,127⟩, ⟨33,87,120⟩, ⟨34,49,83⟩, ⟨35,80,115⟩, ⟨36,94,130⟩,
      ⟨37,63,100⟩, ⟨38,65,103⟩, ⟨39,86,125⟩, ⟨41,64,105⟩, ⟨43,88,131⟩, ⟨44,84,128⟩,
      ⟨46,67,113⟩, ⟨47,51,98⟩, ⟨48,76,124⟩, ⟨53,59,112⟩, ⟨54,78,132⟩, ⟨55,66,121⟩],[],[⟨70,72⟩]⟩
  | 43 => ⟨[⟨5,82,87⟩, ⟨6,73,79⟩, ⟨7,21,28⟩, ⟨8,59,67⟩, ⟨9,57,66⟩, ⟨10,97,107⟩,
      ⟨11,120,131⟩, ⟨12,118,130⟩, ⟨13,81,94⟩, ⟨14,113,127⟩, ⟨15,110,125⟩, ⟨16,119,135⟩,
      ⟨17,104,121⟩, ⟨18,45,63⟩, ⟨19,98,117⟩, ⟨20,95,115⟩, ⟨22,112,134⟩, ⟨23,88,111⟩,
      ⟨24,61,85⟩, ⟨25,83,108⟩, ⟨26,77,103⟩, ⟨27,51,78⟩, ⟨29,80,109⟩, ⟨30,76,106⟩,
      ⟨31,91,122⟩, ⟨32,69,101⟩, ⟨33,72,105⟩, ⟨34,65,99⟩, ⟨35,89,124⟩, ⟨36,60,96⟩,
      ⟨37,53,90⟩, ⟨38,48,86⟩, ⟨40,92,132⟩, ⟨42,74,116⟩, ⟨43,71,114⟩, ⟨44,56,100⟩,
      ⟨46,47,93⟩, ⟨49,84,133⟩, ⟨50,52,102⟩, ⟨54,75,129⟩, ⟨55,68,123⟩, ⟨58,70,128⟩,
      ⟨62,64,126⟩],[],[⟨39,41⟩]⟩
  | 44 => ⟨[⟨5,95,100⟩, ⟨6,77,83⟩, ⟨7,72,79⟩, ⟨8,59,67⟩, ⟨9,66,75⟩, ⟨10,125,135⟩,
      ⟨11,123,134⟩, ⟨12,121,133⟩, ⟨13,119,132⟩, ⟨14,116,130⟩, ⟨15,113,128⟩, ⟨16,110,126⟩,
      ⟨17,107,124⟩, ⟨18,104,122⟩, ⟨19,101,120⟩, ⟨20,98,118⟩, ⟨21,96,117⟩, ⟨22,93,115⟩,
      ⟨23,91,114⟩, ⟨24,87,111⟩, ⟨25,80,105⟩, ⟨26,58,84⟩, ⟨27,81,108⟩, ⟨28,62,90⟩,
      ⟨29,74,103⟩, ⟨30,64,94⟩, ⟨31,39,70⟩, ⟨32,65,97⟩, ⟨33,73,106⟩, ⟨34,52,86⟩,
      ⟨35,50,85⟩, ⟨36,40,76⟩, ⟨37,41,78⟩, ⟨38,44,82⟩, ⟨42,47,89⟩, ⟨43,49,92⟩,
      ⟨45,57,102⟩, ⟨46,53,99⟩, ⟨48,88,136⟩, ⟨51,61,112⟩, ⟨54,55,109⟩, ⟨56,71,127⟩,
      ⟨60,69,129⟩, ⟨63,68,131⟩],[],[⟨137,138⟩]⟩
  | 46 => ⟨[⟨5,41,46⟩, ⟨6,130,136⟩, ⟨7,55,62⟩, ⟨8,44,52⟩, ⟨9,105,114⟩, ⟨10,12,22⟩,
      ⟨11,83,94⟩, ⟨13,98,111⟩, ⟨14,127,141⟩, ⟨15,109,124⟩, ⟨16,92,108⟩, ⟨17,126,143⟩,
      ⟨18,89,107⟩, ⟨19,100,119⟩, ⟨20,53,73⟩, ⟨21,110,131⟩, ⟨23,90,113⟩, ⟨24,96,120⟩,
      ⟨25,87,112⟩, ⟨26,77,103⟩, ⟨27,68,95⟩, ⟨28,48,76⟩, ⟨29,42,71⟩, ⟨30,88,118⟩,
      ⟨31,91,122⟩, ⟨32,38,70⟩, ⟨33,82,115⟩, ⟨34,65,99⟩, ⟨35,45,80⟩, ⟨36,97,133⟩,
      ⟨37,102,139⟩, ⟨39,93,132⟩, ⟨40,81,121⟩, ⟨43,101,144⟩, ⟨47,69,116⟩, ⟨49,85,134⟩,
      ⟨50,75,125⟩, ⟨51,86,137⟩, ⟨54,63,117⟩, ⟨56,79,135⟩, ⟨57,72,129⟩, ⟨58,84,142⟩,
      ⟨59,64,123⟩, ⟨60,78,138⟩, ⟨61,67,128⟩, ⟨66,74,140⟩],[],[⟨104,106⟩]⟩
  | 47 => ⟨[⟨5,57,62⟩, ⟨6,121,127⟩, ⟨7,26,33⟩, ⟨8,100,108⟩, ⟨9,68,77⟩, ⟨10,76,86⟩,
      ⟨11,74,85⟩, ⟨12,130,142⟩, ⟨13,128,141⟩, ⟨14,98,112⟩, ⟨15,122,137⟩, ⟨16,119,135⟩,
      ⟨17,116,133⟩, ⟨18,113,131⟩, ⟨19,92,111⟩, ⟨20,89,109⟩, ⟨21,105,126⟩, ⟨22,48,70⟩,
      ⟨23,60,83⟩, ⟨24,66,90⟩, ⟨25,95,120⟩, ⟨27,96,123⟩, ⟨28,78,106⟩, ⟨29,43,72⟩,
      ⟨30,110,140⟩, ⟨31,56,87⟩, ⟨32,107,139⟩, ⟨34,35,69⟩, ⟨36,65,101⟩, ⟨37,99,136⟩,
      ⟨38,80,118⟩, ⟨39,75,114⟩, ⟨40,41,81⟩, ⟨42,46,88⟩, ⟨44,103,147⟩, ⟨45,84,129⟩,
      ⟨47,97,144⟩, ⟨49,94,143⟩, ⟨50,82,132⟩, ⟨51,64,115⟩, ⟨52,73,125⟩, ⟨53,93,146⟩,
      ⟨54,91,145⟩, ⟨55,79,134⟩, ⟨58,59,117⟩, ⟨61,63,124⟩, ⟨67,71,138⟩],[],[⟨102,104⟩]⟩
  | 50 => ⟨[⟨5,103,108⟩, ⟨6,101,107⟩, ⟨7,146,153⟩, ⟨8,27,35⟩, ⟨9,67,76⟩, ⟨10,95,105⟩,
      ⟨11,25,36⟩, ⟨12,92,104⟩, ⟨13,125,138⟩, ⟨14,83,97⟩, ⟨15,99,114⟩, ⟨16,134,150⟩,
      ⟨17,21,38⟩, ⟨18,111,129⟩, ⟨19,123,142⟩, ⟨20,131,151⟩, ⟨22,121,143⟩, ⟨23,132,155⟩,
      ⟨24,112,136⟩, ⟨26,96,122⟩, ⟨28,102,130⟩, ⟨29,98,127⟩, ⟨30,85,115⟩, ⟨31,110,141⟩,
      ⟨32,120,152⟩, ⟨33,86,119⟩, ⟨34,50,84⟩, ⟨37,91,128⟩, ⟨39,41,80⟩, ⟨40,48,88⟩,
      ⟨42,82,124⟩, ⟨43,106,149⟩, ⟨44,45,89⟩, ⟨46,47,93⟩, ⟨49,51,100⟩, ⟨52,74,126⟩,
      ⟨53,87,140⟩, ⟨54,55,109⟩, ⟨56,57,113⟩, ⟨58,59,117⟩, ⟨60,94,154⟩, ⟨61,78,139⟩,
      ⟨62,75,137⟩, ⟨63,81,144⟩, ⟨64,71,135⟩, ⟨65,68,133⟩, ⟨66,90,156⟩, ⟨69,79,148⟩,
      ⟨70,77,147⟩, ⟨72,73,145⟩],[],[⟨116,118⟩]⟩
  | 51 => ⟨[⟨5,86,91⟩, ⟨6,87,93⟩, ⟨7,85,92⟩, ⟨8,81,89⟩, ⟨9,148,157⟩, ⟨10,146,156⟩,
      ⟨11,144,155⟩, ⟨12,142,154⟩, ⟨13,140,153⟩, ⟨14,137,151⟩, ⟨15,134,149⟩, ⟨16,131,147⟩,
      ⟨17,128,145⟩, ⟨18,125,143⟩, ⟨19,122,141⟩, ⟨20,22,42⟩, ⟨21,75,96⟩, ⟨23,72,95⟩,
      ⟨24,70,94⟩, ⟨25,107,132⟩, ⟨26,104,130⟩, ⟨27,102,129⟩, ⟨28,69,97⟩, ⟨29,79,108⟩,
      ⟨30,44,74⟩, ⟨31,90,121⟩, ⟨32,71,103⟩, ⟨33,106,139⟩, ⟨34,101,135⟩, ⟨35,98,133⟩,
      ⟨36,100,136⟩, ⟨37,41,78⟩, ⟨38,80,118⟩, ⟨39,60,99⟩, ⟨40,65,105⟩, ⟨43,77,120⟩,
      ⟨45,82,127⟩, ⟨46,73,119⟩, ⟨47,112,159⟩, ⟨48,110,158⟩, ⟨49,67,116⟩, ⟨50,76,126⟩,
      ⟨51,63,114⟩, ⟨52,61,113⟩, ⟨53,56,109⟩, ⟨54,57,111⟩, ⟨55,83,138⟩, ⟨58,66,124⟩,
      ⟨59,64,123⟩, ⟨62,88,150⟩, ⟨68,84,152⟩],[],[⟨115,117⟩]⟩
  | 54 => ⟨[⟨5,163,168⟩, ⟨6,81,87⟩, ⟨7,159,166⟩, ⟨8,70,78⟩, ⟨9,155,164⟩, ⟨10,147,157⟩,
      ⟨11,149,160⟩, ⟨12,146,158⟩, ⟨13,143,156⟩, ⟨14,140,154⟩, ⟨15,138,153⟩, ⟨16,136,152⟩,
      ⟨17,133,150⟩, ⟨18,82,100⟩, ⟨19,86,105⟩, ⟨20,125,145⟩, ⟨21,76,97⟩, ⟨22,74,96⟩,
      ⟨23,139,162⟩, ⟨24,75,99⟩, ⟨25,112,137⟩, ⟨26,135,161⟩, ⟨27,107,134⟩, ⟨28,66,94⟩,
      ⟨29,72,101⟩, ⟨30,88,118⟩, ⟨31,92,123⟩, ⟨32,95,127⟩, ⟨33,111,144⟩, ⟨34,114,148⟩,
      ⟨35,89,124⟩, ⟨36,62,98⟩, ⟨37,130,167⟩, ⟨38,90,128⟩, ⟨39,64,103⟩, ⟨40,69,109⟩,
      ⟨41,67,108⟩, ⟨42,79,121⟩, ⟨43,59,102⟩, ⟨44,85,129⟩, ⟨45,65,110⟩, ⟨46,71,117⟩,
      ⟨47,73,120⟩, ⟨48,83,131⟩, ⟨49,77,126⟩, ⟨50,115,165⟩, ⟨51,91,142⟩, ⟨52,80,132⟩,
      ⟨53,60,113⟩, ⟨54,68,122⟩, ⟨55,61,116⟩, ⟨56,63,119⟩, ⟨57,84,141⟩, ⟨58,93,151⟩],[],[⟨104,106⟩]⟩
  | 58 => ⟨[⟨5,158,163⟩, ⟨6,160,166⟩, ⟨7,171,178⟩, ⟨8,169,177⟩, ⟨9,142,151⟩, ⟨10,67,77⟩,
      ⟨11,114,125⟩, ⟨12,63,75⟩, ⟨13,146,159⟩, ⟨14,102,116⟩, ⟨15,155,170⟩, ⟨16,164,180⟩,
      ⟨17,95,112⟩, ⟨18,135,153⟩, ⟨19,103,122⟩, ⟨20,110,130⟩, ⟨21,73,94⟩, ⟨22,66,88⟩,
      ⟨23,74,97⟩, ⟨24,138,162⟩, ⟨25,76,101⟩, ⟨26,64,90⟩, ⟨27,129,156⟩, ⟨28,89,117⟩,
      ⟨29,143,172⟩, ⟨30,145,175⟩, ⟨31,121,152⟩, ⟨32,68,100⟩, ⟨33,71,104⟩, ⟨34,123,157⟩,
      ⟨35,109,144⟩, ⟨36,82,118⟩, ⟨37,96,133⟩, ⟨38,69,107⟩, ⟨39,111,150⟩, ⟨40,127,167⟩,
      ⟨41,65,106⟩, ⟨42,134,176⟩, ⟨43,72,115⟩, ⟨44,124,168⟩, ⟨45,81,126⟩, ⟨46,108,154⟩,
      ⟨47,84,131⟩, ⟨48,93,141⟩, ⟨49,70,119⟩, ⟨50,98,148⟩, ⟨51,128,179⟩, ⟨52,80,132⟩,
      ⟨53,120,173⟩, ⟨54,86,140⟩, ⟨55,92,147⟩, ⟨56,83,139⟩, ⟨57,79,136⟩, ⟨58,91,149⟩,
      ⟨59,78,137⟩, ⟨60,105,165⟩, ⟨61,113,174⟩, ⟨62,99,161⟩],[],[⟨85,87⟩]⟩
  | _ => ⟨[],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bounded4 (t : ℕ) (enough : t=0 ∨ 2*4-4<t) (small : ¬ grows 4 t) : Base 4 t := by
  have list : t=0 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=22 ∨ t=23 ∨ t=24 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=38 ∨ t=39 ∨ t=40 ∨ t=42 ∨ t=43 ∨ t=44 ∨ t=46 ∨ t=47 ∨ t=50 ∨ t=51 ∨ t=54 ∨ t=58 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  refine ⟨prefix4 t,MixedPlan.valid_of_check ?_⟩
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.MixedTable
end

/- MixedPrefix5 -/
section
namespace TwoHams.MixedTable

private def prefix5 : ℕ → MixedPlan
  | 0 => ⟨[],[],[⟨5,7⟩]⟩
  | 7 => ⟨[⟨5,19,24⟩, ⟨7,14,21⟩, ⟨8,15,23⟩, ⟨9,18,27⟩, ⟨10,16,26⟩, ⟨11,17,28⟩,
      ⟨12,13,25⟩],[],[⟨20,22⟩]⟩
  | 8 => ⟨[⟨5,20,25⟩, ⟨7,15,22⟩, ⟨8,19,27⟩, ⟨9,21,30⟩, ⟨10,18,28⟩, ⟨11,12,23⟩,
      ⟨13,16,29⟩, ⟨14,17,31⟩],[],[⟨24,26⟩]⟩
  | 9 => ⟨[⟨5,21,26⟩, ⟨7,18,25⟩, ⟨8,23,31⟩, ⟨9,19,28⟩, ⟨10,22,32⟩, ⟨11,13,24⟩,
      ⟨12,15,27⟩, ⟨14,20,34⟩, ⟨16,17,33⟩],[],[⟨29,30⟩]⟩
  | 10 => ⟨[⟨5,20,25⟩, ⟨7,29,36⟩, ⟨8,26,34⟩, ⟨9,21,30⟩, ⟨10,27,37⟩, ⟨11,24,35⟩,
      ⟨12,19,31⟩, ⟨13,15,28⟩, ⟨14,18,32⟩, ⟨16,17,33⟩],[],[⟨22,23⟩]⟩
  | 11 => ⟨[⟨5,26,31⟩, ⟨7,21,28⟩, ⟨8,30,38⟩, ⟨9,27,36⟩, ⟨10,19,29⟩, ⟨11,13,24⟩,
      ⟨12,25,37⟩, ⟨14,20,34⟩, ⟨15,17,32⟩, ⟨16,23,39⟩, ⟨18,22,40⟩],[],[⟨33,35⟩]⟩
  | 12 => ⟨[⟨5,35,40⟩, ⟨7,29,36⟩, ⟨8,22,30⟩, ⟨9,33,42⟩, ⟨10,28,38⟩, ⟨11,20,31⟩,
      ⟨12,27,39⟩, ⟨13,24,37⟩, ⟨14,18,32⟩, ⟨15,19,34⟩, ⟨16,25,41⟩, ⟨17,26,43⟩],[],[⟨21,23⟩]⟩
  | 13 => ⟨[⟨5,33,38⟩, ⟨7,18,25⟩, ⟨8,35,43⟩, ⟨9,32,41⟩, ⟨10,21,31⟩, ⟨11,17,28⟩,
      ⟨12,22,34⟩, ⟨13,27,40⟩, ⟨14,30,44⟩, ⟨15,24,39⟩, ⟨16,29,45⟩, ⟨19,23,42⟩,
      ⟨20,26,46⟩],[],[⟨36,37⟩]⟩
  | 14 => ⟨[⟨5,44,49⟩, ⟨7,41,48⟩, ⟨8,32,40⟩, ⟨9,28,37⟩, ⟨10,29,39⟩, ⟨11,35,46⟩,
      ⟨12,19,31⟩, ⟨13,17,30⟩, ⟨14,24,38⟩, ⟨15,27,42⟩, ⟨16,20,36⟩, ⟨18,25,43⟩,
      ⟨21,26,47⟩, ⟨22,23,45⟩],[],[⟨33,34⟩]⟩
  | 16 => ⟨[⟨5,31,36⟩, ⟨7,28,35⟩, ⟨8,45,53⟩, ⟨9,43,52⟩, ⟨10,44,54⟩, ⟨11,40,51⟩,
      ⟨12,25,37⟩, ⟨13,42,55⟩, ⟨14,24,38⟩, ⟨15,34,49⟩, ⟨16,23,39⟩, ⟨17,33,50⟩,
      ⟨18,29,47⟩, ⟨19,22,41⟩, ⟨20,26,46⟩, ⟨21,27,48⟩],[],[⟨30,32⟩]⟩
  | 17 => ⟨[⟨5,52,57⟩, ⟨7,30,37⟩, ⟨8,48,56⟩, ⟨9,31,40⟩, ⟨10,45,55⟩, ⟨11,28,39⟩,
      ⟨12,46,58⟩, ⟨13,41,54⟩, ⟨14,36,50⟩, ⟨15,23,38⟩, ⟨16,26,42⟩, ⟨17,27,44⟩,
      ⟨18,33,51⟩, ⟨19,24,43⟩, ⟨20,29,49⟩, ⟨21,32,53⟩, ⟨22,25,47⟩],[],[⟨34,35⟩]⟩
  | 18 => ⟨[⟨5,55,60⟩, ⟨7,27,34⟩, ⟨8,51,59⟩, ⟨9,31,40⟩, ⟨10,28,38⟩, ⟨11,47,58⟩,
      ⟨12,44,56⟩, ⟨13,35,48⟩, ⟨14,39,53⟩, ⟨15,42,57⟩, ⟨16,33,49⟩, ⟨17,24,41⟩,
      ⟨18,43,61⟩, ⟨19,26,45⟩, ⟨20,30,50⟩, ⟨21,25,46⟩, ⟨22,32,54⟩, ⟨23,29,52⟩],[],[⟨36,37⟩]⟩
  | 20 => ⟨[⟨5,35,40⟩, ⟨7,34,41⟩, ⟨8,42,50⟩, ⟨9,29,38⟩, ⟨10,55,65⟩, ⟨11,32,43⟩,
      ⟨12,54,66⟩, ⟨13,46,59⟩, ⟨14,53,67⟩, ⟨15,48,63⟩, ⟨16,45,61⟩, ⟨17,47,64⟩,
      ⟨18,44,62⟩, ⟨19,39,58⟩, ⟨20,37,57⟩, ⟨21,31,52⟩, ⟨22,27,49⟩, ⟨23,33,56⟩,
      ⟨24,36,60⟩, ⟨25,26,51⟩],[],[⟨28,30⟩]⟩
  | 21 => ⟨[⟨5,56,61⟩, ⟨7,32,39⟩, ⟨8,59,67⟩, ⟨9,35,44⟩, ⟨10,55,65⟩, ⟨11,31,42⟩,
      ⟨12,36,48⟩, ⟨13,49,62⟩, ⟨14,52,66⟩, ⟨15,38,53⟩, ⟨16,30,46⟩, ⟨17,40,57⟩,
      ⟨18,33,51⟩, ⟨19,45,64⟩, ⟨20,27,47⟩, ⟨21,29,50⟩, ⟨22,41,63⟩, ⟨23,37,60⟩,
      ⟨24,34,58⟩, ⟨25,43,68⟩, ⟨26,28,54⟩],[],[⟨69,70⟩]⟩
  | 22 => ⟨[⟨5,28,33⟩, ⟨7,31,38⟩, ⟨8,39,47⟩, ⟨9,36,45⟩, ⟨10,54,64⟩, ⟨11,58,69⟩,
      ⟨12,60,72⟩, ⟨13,48,61⟩, ⟨14,43,57⟩, ⟨15,55,70⟩, ⟨16,51,67⟩, ⟨17,46,63⟩,
      ⟨18,32,50⟩, ⟨19,49,68⟩, ⟨20,53,73⟩, ⟨21,41,62⟩, ⟨22,37,59⟩, ⟨23,29,52⟩,
      ⟨24,42,66⟩, ⟨25,40,65⟩, ⟨26,30,56⟩, ⟨27,44,71⟩],[],[⟨34,35⟩]⟩
  | 24 => ⟨[⟨5,61,66⟩, ⟨7,36,43⟩, ⟨8,30,38⟩, ⟨9,59,68⟩, ⟨10,32,42⟩, ⟨11,33,44⟩,
      ⟨12,34,46⟩, ⟨13,62,75⟩, ⟨14,60,74⟩, ⟨15,57,72⟩, ⟨16,37,53⟩, ⟨17,54,71⟩,
      ⟨18,40,58⟩, ⟨19,51,70⟩, ⟨20,35,55⟩, ⟨21,31,52⟩, ⟨22,41,63⟩, ⟨23,56,79⟩,
      ⟨24,45,69⟩, ⟨25,39,64⟩, ⟨26,47,73⟩, ⟨27,49,76⟩, ⟨28,50,78⟩, ⟨29,48,77⟩],[],[⟨65,67⟩]⟩
  | 25 => ⟨[⟨5,77,82⟩, ⟨7,74,81⟩, ⟨8,72,80⟩, ⟨9,70,79⟩, ⟨10,41,51⟩, ⟨11,43,54⟩,
      ⟨12,63,75⟩, ⟨13,37,50⟩, ⟨14,39,53⟩, ⟨15,42,57⟩, ⟨16,62,78⟩, ⟨17,47,64⟩,
      ⟨18,55,73⟩, ⟨19,48,67⟩, ⟨20,56,76⟩, ⟨21,31,52⟩, ⟨22,49,71⟩, ⟨23,46,69⟩,
      ⟨24,35,59⟩, ⟨25,33,58⟩, ⟨26,34,60⟩, ⟨27,38,65⟩, ⟨28,40,68⟩, ⟨29,32,61⟩,
      ⟨30,36,66⟩],[],[⟨44,45⟩]⟩
  | 26 => ⟨[⟨5,35,40⟩, ⟨7,77,84⟩, ⟨8,75,83⟩, ⟨9,73,82⟩, ⟨10,71,81⟩, ⟨11,65,76⟩,
      ⟨12,46,58⟩, ⟨13,34,47⟩, ⟨14,60,74⟩, ⟨15,57,72⟩, ⟨16,39,55⟩, ⟨17,52,69⟩,
      ⟨18,43,61⟩, ⟨19,37,56⟩, ⟨20,44,64⟩, ⟨21,33,54⟩, ⟨22,41,63⟩, ⟨23,62,85⟩,
      ⟨24,42,66⟩, ⟨25,45,70⟩, ⟨26,53,79⟩, ⟨27,32,59⟩, ⟨28,50,78⟩, ⟨29,51,80⟩,
      ⟨30,38,68⟩, ⟨31,36,67⟩],[],[⟨48,49⟩]⟩
  | 28 => ⟨[⟨5,79,84⟩, ⟨7,81,88⟩, ⟨8,42,50⟩, ⟨9,76,85⟩, ⟨10,46,56⟩, ⟨11,63,74⟩,
      ⟨12,66,78⟩, ⟨13,44,57⟩, ⟨14,45,59⟩, ⟨15,43,58⟩, ⟨16,48,64⟩, ⟨17,34,51⟩,
      ⟨18,69,87⟩, ⟨19,35,54⟩, ⟨20,70,90⟩, ⟨21,62,83⟩, ⟨22,53,75⟩, ⟨23,49,72⟩,
      ⟨24,41,65⟩, ⟨25,36,61⟩, ⟨26,60,86⟩, ⟨27,55,82⟩, ⟨28,52,80⟩, ⟨29,38,67⟩,
      ⟨30,47,77⟩, ⟨31,37,68⟩, ⟨32,39,71⟩, ⟨33,40,73⟩],[],[⟨89,91⟩]⟩
  | 29 => ⟨[⟨5,36,41⟩, ⟨7,39,46⟩, ⟨8,84,92⟩, ⟨9,40,49⟩, ⟨10,35,45⟩, ⟨11,77,88⟩,
      ⟨12,75,87⟩, ⟨13,72,85⟩, ⟨14,43,57⟩, ⟨15,66,81⟩, ⟨16,44,60⟩, ⟨17,37,54⟩,
      ⟨18,56,74⟩, ⟨19,67,86⟩, ⟨20,42,62⟩, ⟨21,59,80⟩, ⟨22,51,73⟩, ⟨23,48,71⟩,
      ⟨24,58,82⟩, ⟨25,53,78⟩, ⟨26,64,90⟩, ⟨27,52,79⟩, ⟨28,65,93⟩, ⟨29,47,76⟩,
      ⟨30,61,91⟩, ⟨31,63,94⟩, ⟨32,38,70⟩, ⟨33,50,83⟩, ⟨34,55,89⟩],[],[⟨68,69⟩]⟩
  | 30 => ⟨[⟨5,44,49⟩, ⟨7,45,52⟩, ⟨8,87,95⟩, ⟨9,85,94⟩, ⟨10,38,48⟩, ⟨11,50,61⟩,
      ⟨12,53,65⟩, ⟨13,75,88⟩, ⟨14,58,72⟩, ⟨15,51,66⟩, ⟨16,46,62⟩, ⟨17,80,97⟩,
      ⟨18,36,54⟩, ⟨19,77,96⟩, ⟨20,63,83⟩, ⟨21,57,78⟩, ⟨22,69,91⟩, ⟨23,59,82⟩,
      ⟨24,60,84⟩, ⟨25,68,93⟩, ⟨26,55,81⟩, ⟨27,40,67⟩, ⟨28,64,92⟩, ⟨29,42,71⟩,
      ⟨30,56,86⟩, ⟨31,43,74⟩, ⟨32,47,79⟩, ⟨33,37,70⟩, ⟨34,39,73⟩, ⟨35,41,76⟩],[],[⟨89,90⟩]⟩
  | 32 => ⟨[⟨5,82,87⟩, ⟨7,55,62⟩, ⟨8,38,46⟩, ⟨9,67,76⟩, ⟨10,89,99⟩, ⟨11,86,97⟩,
      ⟨12,84,96⟩, ⟨13,40,53⟩, ⟨14,47,61⟩, ⟨15,41,56⟩, ⟨16,77,93⟩, ⟨17,43,60⟩,
      ⟨18,52,70⟩, ⟨19,73,92⟩, ⟨20,75,95⟩, ⟨21,64,85⟩, ⟨22,50,72⟩, ⟨23,58,81⟩,
      ⟨24,74,98⟩, ⟨25,44,69⟩, ⟨26,42,68⟩, ⟨27,39,66⟩, ⟨28,63,91⟩, ⟨29,54,83⟩,
      ⟨30,48,78⟩, ⟨31,49,80⟩, ⟨32,71,103⟩, ⟨33,57,90⟩, ⟨34,45,79⟩, ⟨35,59,94⟩,
      ⟨36,65,101⟩, ⟨37,51,88⟩],[],[⟨100,102⟩]⟩
  | 33 => ⟨[⟨5,43,48⟩, ⟨7,98,105⟩, ⟨8,47,55⟩, ⟨9,94,103⟩, ⟨10,92,102⟩, ⟨11,89,100⟩,
      ⟨12,87,99⟩, ⟨13,84,97⟩, ⟨14,52,66⟩, ⟨15,54,69⟩, ⟨16,49,65⟩, ⟨17,73,90⟩,
      ⟨18,70,88⟩, ⟨19,57,76⟩, ⟨20,42,62⟩, ⟨21,61,82⟩, ⟨22,64,86⟩, ⟨23,58,81⟩,
      ⟨24,39,63⟩, ⟨25,71,96⟩, ⟨26,75,101⟩, ⟨27,68,95⟩, ⟨28,44,72⟩, ⟨29,56,85⟩,
      ⟨30,53,83⟩, ⟨31,60,91⟩, ⟨32,74,106⟩, ⟨33,46,79⟩, ⟨34,59,93⟩, ⟨35,45,80⟩,
      ⟨36,41,77⟩, ⟨37,67,104⟩, ⟨38,40,78⟩],[],[⟨50,51⟩]⟩
  | 34 => ⟨[⟨5,44,49⟩, ⟨7,81,88⟩, ⟨8,99,107⟩, ⟨9,85,94⟩, ⟨10,42,52⟩, ⟨11,40,51⟩,
      ⟨12,89,101⟩, ⟨13,87,100⟩, ⟨14,43,57⟩, ⟨15,41,56⟩, ⟨16,58,74⟩, ⟨17,79,96⟩,
      ⟨18,62,80⟩, ⟨19,86,105⟩, ⟨20,73,93⟩, ⟨21,71,92⟩, ⟨22,46,68⟩, ⟨23,54,77⟩,
      ⟨24,45,69⟩, ⟨25,65,90⟩, ⟨26,50,76⟩, ⟨27,82,109⟩, ⟨28,47,75⟩, ⟨29,55,84⟩,
      ⟨30,78,108⟩, ⟨31,64,95⟩, ⟨32,72,104⟩, ⟨33,70,103⟩, ⟨34,63,97⟩, ⟨35,48,83⟩,
      ⟨36,66,102⟩, ⟨37,61,98⟩, ⟨38,53,91⟩, ⟨39,67,106⟩],[],[⟨59,60⟩]⟩
  | 36 => ⟨[⟨5,90,95⟩, ⟨7,45,52⟩, ⟨8,89,97⟩, ⟨9,46,55⟩, ⟨10,100,110⟩, ⟨11,43,54⟩,
      ⟨12,69,81⟩, ⟨13,51,64⟩, ⟨14,49,63⟩, ⟨15,88,103⟩, ⟨16,44,60⟩, ⟨17,84,101⟩,
      ⟨18,86,104⟩, ⟨19,47,66⟩, ⟨20,91,111⟩, ⟨21,61,82⟩, ⟨22,87,109⟩, ⟨23,92,115⟩,
      ⟨24,70,94⟩, ⟨25,74,99⟩, ⟨26,72,98⟩, ⟨27,56,83⟩, ⟨28,78,106⟩, ⟨29,48,77⟩,
      ⟨30,50,80⟩, ⟨31,62,93⟩, ⟨32,53,85⟩, ⟨33,42,75⟩, ⟨34,71,105⟩, ⟨35,79,114⟩,
      ⟨36,76,112⟩, ⟨37,65,102⟩, ⟨38,58,96⟩, ⟨39,68,107⟩, ⟨40,73,113⟩, ⟨41,67,108⟩],[],[⟨57,59⟩]⟩
  | 37 => ⟨[⟨5,90,95⟩, ⟨7,104,111⟩, ⟨8,55,63⟩, ⟨9,51,60⟩, ⟨10,46,56⟩, ⟨11,94,105⟩,
      ⟨12,103,115⟩, ⟨13,62,75⟩, ⟨14,85,99⟩, ⟨15,52,67⟩, ⟨16,58,74⟩, ⟨17,47,64⟩,
      ⟨18,48,66⟩, ⟨19,88,107⟩, ⟨20,96,116⟩, ⟨21,71,92⟩, ⟨22,43,65⟩, ⟨23,83,106⟩,
      ⟨24,44,68⟩, ⟨25,57,82⟩, ⟨26,61,87⟩, ⟨27,70,97⟩, ⟨28,73,101⟩, ⟨29,69,98⟩,
      ⟨30,72,102⟩, ⟨31,81,112⟩, ⟨32,54,86⟩, ⟨33,77,110⟩, ⟨34,84,118⟩, ⟨35,45,80⟩,
      ⟨36,78,114⟩, ⟨37,76,113⟩, ⟨38,79,117⟩, ⟨39,50,89⟩, ⟨40,53,93⟩, ⟨41,59,100⟩,
      ⟨42,49,91⟩],[],[⟨108,109⟩]⟩
  | 38 => ⟨[⟨5,116,121⟩, ⟨7,113,120⟩, ⟨8,111,119⟩, ⟨9,66,75⟩, ⟨10,107,117⟩, ⟨11,49,60⟩,
      ⟨12,102,114⟩, ⟨13,96,109⟩, ⟨14,69,83⟩, ⟨15,93,108⟩, ⟨16,51,67⟩, ⟨17,88,105⟩,
      ⟨18,85,103⟩, ⟨19,82,101⟩, ⟨20,80,100⟩, ⟨21,55,76⟩, ⟨22,77,99⟩, ⟨23,45,68⟩,
      ⟨24,47,71⟩, ⟨25,90,115⟩, ⟨26,48,74⟩, ⟨27,59,86⟩, ⟨28,50,78⟩, ⟨29,44,73⟩,
      ⟨30,54,84⟩, ⟨31,79,110⟩, ⟨32,57,89⟩, ⟨33,65,98⟩, ⟨34,72,106⟩, ⟨35,62,97⟩,
      ⟨36,58,94⟩, ⟨37,81,118⟩, ⟨38,53,91⟩, ⟨39,56,95⟩, ⟨40,52,92⟩, ⟨41,46,87⟩,
      ⟨42,70,112⟩, ⟨43,61,104⟩],[],[⟨63,64⟩]⟩
  | 40 => ⟨[⟨5,66,71⟩, ⟨7,76,83⟩, ⟨8,117,125⟩, ⟨9,59,68⟩, ⟨10,113,123⟩, ⟨11,108,119⟩,
      ⟨12,60,72⟩, ⟨13,109,122⟩, ⟨14,107,121⟩, ⟨15,47,62⟩, ⟨16,102,118⟩, ⟨17,110,127⟩,
      ⟨18,49,67⟩, ⟨19,55,74⟩, ⟨20,53,73⟩, ⟨21,90,111⟩, ⟨22,84,106⟩, ⟨23,56,79⟩,
      ⟨24,77,101⟩, ⟨25,80,105⟩, ⟨26,70,96⟩, ⟨27,88,115⟩, ⟨28,86,114⟩, ⟨29,75,104⟩,
      ⟨30,69,99⟩, ⟨31,85,116⟩, ⟨32,92,124⟩, ⟨33,58,91⟩, ⟨34,78,112⟩, ⟨35,46,81⟩,
      ⟨36,64,100⟩, ⟨37,89,126⟩, ⟨38,82,120⟩, ⟨39,48,87⟩, ⟨40,57,97⟩, ⟨41,52,93⟩,
      ⟨42,61,103⟩, ⟨43,51,94⟩, ⟨44,54,98⟩, ⟨45,50,95⟩],[],[⟨63,65⟩]⟩
  | 41 => ⟨[⟨5,51,56⟩, ⟨7,116,123⟩, ⟨8,118,126⟩, ⟨9,111,120⟩, ⟨10,60,70⟩, ⟨11,54,65⟩,
      ⟨12,105,117⟩, ⟨13,108,121⟩, ⟨14,113,127⟩, ⟨15,83,98⟩, ⟨16,114,130⟩, ⟨17,107,124⟩,
      ⟨18,78,96⟩, ⟨19,109,128⟩, ⟨20,84,104⟩, ⟨21,74,95⟩, ⟨22,58,80⟩, ⟨23,63,86⟩,
      ⟨24,76,100⟩, ⟨25,64,89⟩, ⟨26,55,81⟩, ⟨27,72,99⟩, ⟨28,97,125⟩, ⟨29,50,79⟩,
      ⟨30,73,103⟩, ⟨31,88,119⟩, ⟨32,61,93⟩, ⟨33,49,82⟩, ⟨34,53,87⟩, ⟨35,75,110⟩,
      ⟨36,66,102⟩, ⟨37,57,94⟩, ⟨38,47,85⟩, ⟨39,90,129⟩, ⟨40,52,92⟩, ⟨41,71,112⟩,
      ⟨42,59,101⟩, ⟨43,48,91⟩, ⟨44,62,106⟩, ⟨45,77,122⟩, ⟨46,69,115⟩],[],[⟨67,68⟩]⟩
  | 42 => ⟨[⟨5,128,133⟩, ⟨7,114,121⟩, ⟨8,55,63⟩, ⟨9,71,80⟩, ⟨10,117,127⟩, ⟨11,105,116⟩,
      ⟨12,92,104⟩, ⟨13,109,122⟩, ⟨14,110,124⟩, ⟨15,59,74⟩, ⟨16,107,123⟩, ⟨17,65,82⟩,
      ⟨18,60,78⟩, ⟨19,101,120⟩, ⟨20,67,87⟩, ⟨21,97,118⟩, ⟨22,73,95⟩, ⟨23,108,131⟩,
      ⟨24,52,76⟩, ⟨25,61,86⟩, ⟨26,77,103⟩, ⟨27,102,129⟩, ⟨28,56,84⟩, ⟨29,64,93⟩,
      ⟨30,100,130⟩, ⟨31,68,99⟩, ⟨32,79,111⟩, ⟨33,50,83⟩, ⟨34,62,96⟩, ⟨35,54,89⟩,
      ⟨36,90,126⟩, ⟨37,48,85⟩, ⟨38,75,113⟩, ⟨39,49,88⟩, ⟨40,66,106⟩, ⟨41,91,132⟩,
      ⟨42,70,112⟩, ⟨43,51,94⟩, ⟨44,81,125⟩, ⟨45,53,98⟩, ⟨46,69,115⟩, ⟨47,72,119⟩],[],[⟨57,58⟩]⟩
  | 44 => ⟨[⟨5,78,83⟩, ⟨7,61,68⟩, ⟨8,115,123⟩, ⟨9,58,67⟩, ⟨10,117,127⟩, ⟨11,59,70⟩,
      ⟨12,52,64⟩, ⟨13,116,129⟩, ⟨14,122,136⟩, ⟨15,119,134⟩, ⟨16,93,109⟩, ⟨17,57,74⟩,
      ⟨18,54,72⟩, ⟨19,89,108⟩, ⟨20,53,73⟩, ⟨21,99,120⟩, ⟨22,92,114⟩, ⟨23,79,102⟩,
      ⟨24,76,100⟩, ⟨25,113,138⟩, ⟨26,65,91⟩, ⟨27,112,139⟩, ⟨28,107,135⟩, ⟨29,96,125⟩,
      ⟨30,101,131⟩, ⟨31,106,137⟩, ⟨32,66,98⟩, ⟨33,51,84⟩, ⟨34,94,128⟩, ⟨35,62,97⟩,
      ⟨36,75,111⟩, ⟨37,87,124⟩, ⟨38,50,88⟩, ⟨39,56,95⟩, ⟨40,90,130⟩, ⟨41,69,110⟩,
      ⟨42,63,105⟩, ⟨43,60,103⟩, ⟨44,77,121⟩, ⟨45,81,126⟩, ⟨46,86,132⟩, ⟨47,71,118⟩,
      ⟨48,85,133⟩, ⟨49,55,104⟩],[],[⟨80,82⟩]⟩
  | 45 => ⟨[⟨5,82,87⟩, ⟨7,134,141⟩, ⟨8,128,136⟩, ⟨9,130,139⟩, ⟨10,65,75⟩, ⟨11,127,138⟩,
      ⟨12,67,79⟩, ⟨13,120,133⟩, ⟨14,56,70⟩, ⟨15,114,129⟩, ⟨16,119,135⟩, ⟨17,109,126⟩,
      ⟨18,71,89⟩, ⟨19,103,122⟩, ⟨20,80,100⟩, ⟨21,77,98⟩, ⟨22,101,123⟩, ⟨23,81,104⟩,
      ⟨24,116,140⟩, ⟨25,53,78⟩, ⟨26,99,125⟩, ⟨27,58,85⟩, ⟨28,64,92⟩, ⟨29,59,88⟩,
      ⟨30,72,102⟩, ⟨31,93,124⟩, ⟨32,54,86⟩, ⟨33,84,117⟩, ⟨34,76,110⟩, ⟨35,83,118⟩,
      ⟨36,106,142⟩, ⟨37,94,131⟩, ⟨38,52,90⟩, ⟨39,73,112⟩, ⟨40,57,97⟩, ⟨41,91,132⟩,
      ⟨42,95,137⟩, ⟨43,68,111⟩, ⟨44,69,113⟩, ⟨45,51,96⟩, ⟨46,61,107⟩, ⟨47,74,121⟩,
      ⟨48,60,108⟩, ⟨49,66,115⟩, ⟨50,55,105⟩],[],[⟨62,63⟩]⟩
  | 46 => ⟨[⟨5,140,145⟩, ⟨7,56,63⟩, ⟨8,54,62⟩, ⟨9,64,73⟩, ⟨10,113,123⟩, ⟨11,104,115⟩,
      ⟨12,58,70⟩, ⟨13,61,74⟩, ⟨14,120,134⟩, ⟨15,114,129⟩, ⟨16,119,135⟩, ⟨17,60,77⟩,
      ⟨18,109,127⟩, ⟨19,106,125⟩, ⟨20,76,96⟩, ⟨21,107,128⟩, ⟨22,88,110⟩, ⟨23,57,80⟩,
      ⟨24,108,132⟩, ⟨25,117,142⟩, ⟨26,59,85⟩, ⟨27,66,93⟩, ⟨28,75,103⟩, ⟨29,71,100⟩,
      ⟨30,69,99⟩, ⟨31,81,112⟩, ⟨32,105,137⟩, ⟨33,68,101⟩, ⟨34,84,118⟩, ⟨35,67,102⟩,
      ⟨36,95,131⟩, ⟨37,55,92⟩, ⟨38,83,121⟩, ⟨39,72,111⟩, ⟨40,82,122⟩, ⟨41,89,130⟩,
      ⟨42,52,94⟩, ⟨43,98,141⟩, ⟨44,53,97⟩, ⟨45,79,124⟩, ⟨46,87,133⟩, ⟨47,91,138⟩,
      ⟨48,78,126⟩, ⟨49,90,139⟩, ⟨50,86,136⟩, ⟨51,65,116⟩],[],[⟨143,144⟩]⟩
  | 48 => ⟨[⟨5,136,141⟩, ⟨7,82,89⟩, ⟨8,87,95⟩, ⟨9,139,148⟩, ⟨10,137,147⟩, ⟨11,134,145⟩,
      ⟨12,128,140⟩, ⟨13,129,142⟩, ⟨14,76,90⟩, ⟨15,123,138⟩, ⟨16,57,73⟩, ⟨17,118,135⟩,
      ⟨18,61,79⟩, ⟨19,131,150⟩, ⟨20,110,130⟩, ⟨21,112,133⟩, ⟨22,105,127⟩, ⟨23,69,92⟩,
      ⟨24,56,80⟩, ⟨25,124,149⟩, ⟨26,65,91⟩, ⟨27,116,143⟩, ⟨28,68,96⟩, ⟨29,78,107⟩,
      ⟨30,67,97⟩, ⟨31,54,85⟩, ⟨32,100,132⟩, ⟨33,93,126⟩, ⟨34,77,111⟩, ⟨35,63,98⟩,
      ⟨36,81,117⟩, ⟨37,88,125⟩, ⟨38,70,108⟩, ⟨39,83,122⟩, ⟨40,74,114⟩, ⟨41,58,99⟩,
      ⟨42,102,144⟩, ⟨43,60,103⟩, ⟨44,71,115⟩, ⟨45,59,104⟩, ⟨46,75,121⟩, ⟨47,62,109⟩,
      ⟨48,72,120⟩, ⟨49,64,113⟩, ⟨50,101,151⟩, ⟨51,55,106⟩, ⟨52,94,146⟩, ⟨53,66,119⟩],[],[⟨84,86⟩]⟩
  | 49 => ⟨[⟨5,69,74⟩, ⟨7,89,96⟩, ⟨8,60,68⟩, ⟨9,128,137⟩, ⟨10,80,90⟩, ⟨11,123,134⟩,
      ⟨12,136,148⟩, ⟨13,95,108⟩, ⟨14,64,78⟩, ⟨15,125,140⟩, ⟨16,135,151⟩, ⟨17,115,132⟩,
      ⟨18,93,111⟩, ⟨19,133,152⟩, ⟨20,83,103⟩, ⟨21,118,139⟩, ⟨22,122,144⟩, ⟨23,107,130⟩,
      ⟨24,63,87⟩, ⟨25,81,106⟩, ⟨26,56,82⟩, ⟨27,57,84⟩, ⟨28,76,104⟩, ⟨29,62,91⟩,
      ⟨30,112,142⟩, ⟨31,119,150⟩, ⟨32,121,153⟩, ⟨33,61,94⟩, ⟨34,65,99⟩, ⟨35,66,101⟩,
      ⟨36,77,113⟩, ⟨37,55,92⟩, ⟨38,59,97⟩, ⟨39,102,141⟩, ⟨40,105,145⟩, ⟨41,73,114⟩,
      ⟨42,85,127⟩, ⟨43,88,131⟩, ⟨44,110,154⟩, ⟨45,98,143⟩, ⟨46,70,116⟩, ⟨47,79,126⟩,
      ⟨48,72,120⟩, ⟨49,100,149⟩, ⟨50,67,117⟩, ⟨51,58,109⟩, ⟨52,86,138⟩, ⟨53,71,124⟩,
      ⟨54,75,129⟩],[],[⟨146,147⟩]⟩
  | 50 => ⟨[⟨5,90,95⟩, ⟨7,127,134⟩, ⟨8,147,155⟩, ⟨9,66,75⟩, ⟨10,143,153⟩, ⟨11,87,98⟩,
      ⟨12,116,128⟩, ⟨13,65,78⟩, ⟨14,131,145⟩, ⟨15,62,77⟩, ⟨16,63,79⟩, ⟨17,124,141⟩,
      ⟨18,121,139⟩, ⟨19,117,136⟩, ⟨20,118,138⟩, ⟨21,133,154⟩, ⟨22,71,93⟩, ⟨23,73,96⟩,
      ⟨24,57,81⟩, ⟨25,89,114⟩, ⟨26,60,86⟩, ⟨27,125,152⟩, ⟨28,64,92⟩, ⟨29,82,111⟩,
      ⟨30,126,156⟩, ⟨31,109,140⟩, ⟨32,76,108⟩, ⟨33,74,107⟩, ⟨34,67,101⟩, ⟨35,102,137⟩,
      ⟨36,83,119⟩, ⟨37,105,142⟩, ⟨38,113,151⟩, ⟨39,91,130⟩, ⟨40,59,99⟩, ⟨41,88,129⟩,
      ⟨42,80,122⟩, ⟨43,69,112⟩, ⟨44,100,144⟩, ⟨45,70,115⟩, ⟨46,58,104⟩, ⟨47,85,132⟩,
      ⟨48,72,120⟩, ⟨49,61,110⟩, ⟨50,56,106⟩, ⟨51,84,135⟩, ⟨52,94,146⟩, ⟨53,97,150⟩,
      ⟨54,103,157⟩, ⟨55,68,123⟩],[],[⟨148,149⟩]⟩
  | 52 => ⟨[⟨5,141,146⟩, ⟨7,112,119⟩, ⟨8,149,157⟩, ⟨9,134,143⟩, ⟨10,73,83⟩, ⟨11,74,85⟩,
      ⟨12,148,160⟩, ⟨13,124,137⟩, ⟨14,81,95⟩, ⟨15,136,151⟩, ⟨16,78,94⟩, ⟨17,79,96⟩,
      ⟨18,68,86⟩, ⟨19,58,77⟩, ⟨20,69,89⟩, ⟨21,123,144⟩, ⟨22,75,97⟩, ⟨23,80,103⟩,
      ⟨24,64,88⟩, ⟨25,128,153⟩, ⟨26,126,152⟩, ⟨27,129,156⟩, ⟨28,135,163⟩, ⟨29,132,161⟩,
      ⟨30,109,139⟩, ⟨31,60,91⟩, ⟨32,110,142⟩, ⟨33,59,92⟩, ⟨34,66,100⟩, ⟨35,98,133⟩,
      ⟨36,63,99⟩, ⟨37,108,145⟩, ⟨38,116,154⟩, ⟨39,101,140⟩, ⟨40,87,127⟩, ⟨41,114,155⟩,
      ⟨42,105,147⟩, ⟨43,82,125⟩, ⟨44,71,115⟩, ⟨45,117,162⟩, ⟨46,72,118⟩, ⟨47,84,131⟩,
      ⟨48,90,138⟩, ⟨49,62,111⟩, ⟨50,70,120⟩, ⟨51,107,158⟩, ⟨52,61,113⟩, ⟨53,106,159⟩,
      ⟨54,76,130⟩, ⟨55,67,122⟩, ⟨56,65,121⟩, ⟨57,93,150⟩],[],[⟨102,104⟩]⟩
  | 53 => ⟨[⟨5,135,140⟩, ⟨7,64,71⟩, ⟨8,87,95⟩, ⟨9,155,164⟩, ⟨10,149,159⟩, ⟨11,79,90⟩,
      ⟨12,62,74⟩, ⟨13,144,157⟩, ⟨14,114,128⟩, ⟨15,138,153⟩, ⟨16,96,112⟩, ⟨17,72,89⟩,
      ⟨18,59,77⟩, ⟨19,102,121⟩, ⟨20,122,142⟩, ⟨21,145,166⟩, ⟨22,94,116⟩, ⟨23,85,108⟩,
      ⟨24,83,107⟩, ⟨25,129,154⟩, ⟨26,67,93⟩, ⟨27,65,92⟩, ⟨28,60,88⟩, ⟨29,75,104⟩,
      ⟨30,61,91⟩, ⟨31,119,150⟩, ⟨32,101,133⟩, ⟨33,80,113⟩, ⟨34,126,160⟩, ⟨35,127,162⟩,
      ⟨36,120,156⟩, ⟨37,115,152⟩, ⟨38,110,148⟩, ⟨39,124,163⟩, ⟨40,118,158⟩, ⟨41,98,139⟩,
      ⟨42,105,147⟩, ⟨43,100,143⟩, ⟨44,97,141⟩, ⟨45,106,151⟩, ⟨46,63,109⟩, ⟨47,99,146⟩,
      ⟨48,84,132⟩, ⟨49,76,125⟩, ⟨50,86,136⟩, ⟨51,66,117⟩, ⟨52,82,134⟩, ⟨53,78,131⟩,
      ⟨54,111,165⟩, ⟨55,68,123⟩, ⟨56,81,137⟩, ⟨57,73,130⟩, ⟨58,103,161⟩],[],[⟨69,70⟩]⟩
  | 54 => ⟨[⟨5,64,69⟩, ⟨7,137,144⟩, ⟨8,159,167⟩, ⟨9,67,76⟩, ⟨10,155,165⟩, ⟨11,60,71⟩,
      ⟨12,150,162⟩, ⟨13,133,146⟩, ⟨14,93,107⟩, ⟨15,141,156⟩, ⟨16,61,77⟩, ⟨17,151,168⟩,
      ⟨18,70,88⟩, ⟨19,147,166⟩, ⟨20,128,148⟩, ⟨21,136,157⟩, ⟨22,72,94⟩, ⟨23,62,85⟩,
      ⟨24,118,142⟩, ⟨25,138,163⟩, ⟨26,113,139⟩, ⟨27,122,149⟩, ⟨28,89,117⟩, ⟨29,111,140⟩,
      ⟨30,78,108⟩, ⟨31,90,121⟩, ⟨32,80,112⟩, ⟨33,86,119⟩, ⟨34,101,135⟩, ⟨35,63,98⟩,
      ⟨36,68,104⟩, ⟨37,83,120⟩, ⟨38,96,134⟩, ⟨39,92,131⟩, ⟨40,66,106⟩, ⟨41,84,125⟩,
      ⟨42,87,129⟩, ⟨43,73,116⟩, ⟨44,65,109⟩, ⟨45,124,169⟩, ⟨46,81,127⟩, ⟨47,105,152⟩,
      ⟨48,82,130⟩, ⟨49,74,123⟩, ⟨50,95,145⟩, ⟨51,75,126⟩, ⟨52,91,143⟩, ⟨53,79,132⟩,
      ⟨54,110,164⟩, ⟨55,99,154⟩, ⟨56,97,153⟩, ⟨57,103,160⟩, ⟨58,100,158⟩, ⟨59,102,161⟩],[],[⟨114,115⟩]⟩
  | 56 => ⟨[⟨5,96,101⟩, ⟨7,161,168⟩, ⟨8,80,88⟩, ⟨9,136,145⟩, ⟨10,62,72⟩, ⟨11,95,106⟩,
      ⟨12,153,165⟩, ⟨13,68,81⟩, ⟨14,156,170⟩, ⟨15,143,158⟩, ⟨16,74,90⟩, ⟨17,142,159⟩,
      ⟨18,75,93⟩, ⟨19,148,167⟩, ⟨20,134,154⟩, ⟨21,131,152⟩, ⟨22,129,151⟩, ⟨23,126,149⟩,
      ⟨24,79,103⟩, ⟨25,121,146⟩, ⟨26,65,91⟩, ⟨27,83,110⟩, ⟨28,64,92⟩, ⟨29,135,164⟩,
      ⟨30,144,174⟩, ⟨31,89,120⟩, ⟨32,73,105⟩, ⟨33,140,173⟩, ⟨34,137,171⟩, ⟨35,112,147⟩,
      ⟨36,77,113⟩, ⟨37,85,122⟩, ⟨38,78,116⟩, ⟨39,69,108⟩, ⟨40,71,111⟩, ⟨41,109,150⟩,
      ⟨42,86,128⟩, ⟨43,98,141⟩, ⟨44,94,138⟩, ⟨45,124,169⟩, ⟨46,87,133⟩, ⟨47,115,162⟩,
      ⟨48,70,118⟩, ⟨49,123,172⟩, ⟨50,82,132⟩, ⟨51,104,155⟩, ⟨52,114,166⟩, ⟨53,107,160⟩,
      ⟨54,76,130⟩, ⟨55,84,139⟩, ⟨56,63,119⟩, ⟨57,100,157⟩, ⟨58,117,175⟩, ⟨59,66,125⟩,
      ⟨60,67,127⟩, ⟨61,102,163⟩],[],[⟨97,99⟩]⟩
  | 57 => ⟨[⟨5,82,87⟩, ⟨7,85,92⟩, ⟨8,83,91⟩, ⟨9,97,106⟩, ⟨10,69,79⟩, ⟨11,77,88⟩,
      ⟨12,66,78⟩, ⟨13,89,102⟩, ⟨14,160,174⟩, ⟨15,153,168⟩, ⟨16,68,84⟩, ⟨17,133,150⟩,
      ⟨18,138,156⟩, ⟨19,139,158⟩, ⟨20,137,157⟩, ⟨21,143,164⟩, ⟨22,154,176⟩, ⟨23,129,152⟩,
      ⟨24,127,151⟩, ⟨25,96,121⟩, ⟨26,122,148⟩, ⟨27,93,120⟩, ⟨28,67,95⟩, ⟨29,74,103⟩,
      ⟨30,125,155⟩, ⟨31,141,172⟩, ⟨32,146,178⟩, ⟨33,112,145⟩, ⟨34,81,115⟩, ⟨35,63,98⟩,
      ⟨36,130,166⟩, ⟨37,76,113⟩, ⟨38,94,132⟩, ⟨39,101,140⟩, ⟨40,107,147⟩, ⟨41,124,165⟩,
      ⟨42,100,142⟩, ⟨43,65,108⟩, ⟨44,126,170⟩, ⟨45,104,149⟩, ⟨46,117,163⟩, ⟨47,72,119⟩,
      ⟨48,123,171⟩, ⟨49,128,177⟩, ⟨50,86,136⟩, ⟨51,110,161⟩, ⟨52,64,116⟩, ⟨53,109,162⟩,
      ⟨54,90,144⟩, ⟨55,80,135⟩, ⟨56,75,131⟩, ⟨57,118,175⟩, ⟨58,111,169⟩, ⟨59,114,173⟩,
      ⟨60,99,159⟩, ⟨61,73,134⟩, ⟨62,105,167⟩],[],[⟨70,71⟩]⟩
  | 58 => ⟨[⟨5,69,74⟩, ⟨7,78,85⟩, ⟨8,95,103⟩, ⟨9,68,77⟩, ⟨10,72,82⟩, ⟨11,161,172⟩,
      ⟨12,122,134⟩, ⟨13,165,178⟩, ⟨14,110,124⟩, ⟨15,162,177⟩, ⟨16,158,174⟩, ⟨17,152,169⟩,
      ⟨18,150,168⟩, ⟨19,118,137⟩, ⟨20,147,167⟩, ⟨21,145,166⟩, ⟨22,119,141⟩, ⟨23,71,94⟩,
      ⟨24,64,88⟩, ⟨25,146,171⟩, ⟨26,86,112⟩, ⟨27,101,128⟩, ⟨28,65,93⟩, ⟨29,144,173⟩,
      ⟨30,84,114⟩, ⟨31,80,111⟩, ⟨32,143,175⟩, ⟨33,73,106⟩, ⟨34,92,126⟩, ⟨35,81,116⟩,
      ⟨36,89,125⟩, ⟨37,102,139⟩, ⟨38,142,180⟩, ⟨39,131,170⟩, ⟨40,123,163⟩, ⟨41,91,132⟩,
      ⟨42,75,117⟩, ⟨43,133,176⟩, ⟨44,135,179⟩, ⟨45,108,153⟩, ⟨46,113,159⟩, ⟨47,109,156⟩,
      ⟨48,107,155⟩, ⟨49,115,164⟩, ⟨50,70,120⟩, ⟨51,100,151⟩, ⟨52,96,148⟩, ⟨53,87,140⟩,
      ⟨54,76,130⟩, ⟨55,83,138⟩, ⟨56,98,154⟩, ⟨57,79,136⟩, ⟨58,99,157⟩, ⟨59,90,149⟩,
      ⟨60,121,181⟩, ⟨61,66,127⟩, ⟨62,67,129⟩, ⟨63,97,160⟩],[],[⟨104,105⟩]⟩
  | 60 => ⟨[⟨5,125,130⟩, ⟨7,178,185⟩, ⟨8,86,94⟩, ⟨9,79,88⟩, ⟨10,81,91⟩, ⟨11,170,181⟩,
      ⟨12,168,180⟩, ⟨13,85,98⟩, ⟨14,87,101⟩, ⟨15,159,174⟩, ⟨16,156,172⟩, ⟨17,154,171⟩,
      ⟨18,151,169⟩, ⟨19,148,167⟩, ⟨20,146,166⟩, ⟨21,143,164⟩, ⟨22,141,163⟩, ⟨23,138,161⟩,
      ⟨24,136,160⟩, ⟨25,133,158⟩, ⟨26,84,110⟩, ⟨27,128,155⟩, ⟨28,68,96⟩, ⟨29,66,95⟩,
      ⟨30,99,129⟩, ⟨31,75,106⟩, ⟨32,80,112⟩, ⟨33,83,116⟩, ⟨34,70,104⟩, ⟨35,127,162⟩,
      ⟨36,139,175⟩, ⟨37,145,182⟩, ⟨38,77,115⟩, ⟨39,74,113⟩, ⟨40,107,147⟩, ⟨41,82,123⟩,
      ⟨42,90,132⟩, ⟨43,144,187⟩, ⟨44,142,186⟩, ⟨45,89,134⟩, ⟨46,71,117⟩, ⟨47,105,152⟩,
      ⟨48,92,140⟩, ⟨49,108,157⟩, ⟨50,103,153⟩, ⟨51,69,120⟩, ⟨52,72,124⟩, ⟨53,97,150⟩,
      ⟨54,111,165⟩, ⟨55,122,177⟩, ⟨56,93,149⟩, ⟨57,78,135⟩, ⟨58,73,131⟩, ⟨59,67,126⟩,
      ⟨60,119,179⟩, ⟨61,76,137⟩, ⟨62,114,176⟩, ⟨63,121,184⟩, ⟨64,109,173⟩, ⟨65,118,183⟩],[],[⟨100,102⟩]⟩
  | 61 => ⟨[⟨5,171,176⟩, ⟨7,162,169⟩, ⟨8,95,103⟩, ⟨9,180,189⟩, ⟨10,138,148⟩, ⟨11,115,126⟩,
      ⟨12,86,98⟩, ⟨13,133,146⟩, ⟨14,163,177⟩, ⟨15,68,83⟩, ⟨16,159,175⟩, ⟨17,143,160⟩,
      ⟨18,84,102⟩, ⟨19,108,127⟩, ⟨20,152,172⟩, ⟨21,75,96⟩, ⟨22,166,188⟩, ⟨23,161,184⟩,
      ⟨24,70,94⟩, ⟨25,165,190⟩, ⟨26,157,183⟩, ⟨27,74,101⟩, ⟨28,153,181⟩, ⟨29,82,111⟩,
      ⟨30,156,186⟩, ⟨31,88,119⟩, ⟨32,91,123⟩, ⟨33,112,145⟩, ⟨34,72,106⟩, ⟨35,79,114⟩,
      ⟨36,99,135⟩, ⟨37,81,118⟩, ⟨38,144,182⟩, ⟨39,71,110⟩, ⟨40,73,113⟩, ⟨41,109,150⟩,
      ⟨42,128,170⟩, ⟨43,93,136⟩, ⟨44,77,121⟩, ⟨45,122,167⟩, ⟨46,132,178⟩, ⟨47,107,154⟩,
      ⟨48,137,185⟩, ⟨49,85,134⟩, ⟨50,67,117⟩, ⟨51,104,155⟩, ⟨52,97,149⟩, ⟨53,89,142⟩,
      ⟨54,120,174⟩, ⟨55,124,179⟩, ⟨56,69,125⟩, ⟨57,116,173⟩, ⟨58,129,187⟩, ⟨59,80,139⟩,
      ⟨60,87,147⟩, ⟨61,90,151⟩, ⟨62,78,140⟩, ⟨63,105,168⟩, ⟨64,100,164⟩, ⟨65,76,141⟩,
      ⟨66,92,158⟩],[],[⟨130,131⟩]⟩
  | 62 => ⟨[⟨5,71,76⟩, ⟨7,161,168⟩, ⟨8,99,107⟩, ⟨9,68,77⟩, ⟨10,104,114⟩, ⟨11,85,96⟩,
      ⟨12,72,84⟩, ⟨13,69,82⟩, ⟨14,176,190⟩, ⟨15,74,89⟩, ⟨16,143,159⟩, ⟨17,111,128⟩,
      ⟨18,174,192⟩, ⟨19,167,186⟩, ⟨20,171,191⟩, ⟨21,91,112⟩, ⟨22,83,105⟩, ⟨23,165,188⟩,
      ⟨24,157,181⟩, ⟨25,97,122⟩, ⟨26,123,149⟩, ⟨27,166,193⟩, ⟨28,98,126⟩, ⟨29,115,144⟩,
      ⟨30,100,130⟩, ⟨31,132,163⟩, ⟨32,146,178⟩, ⟨33,127,160⟩, ⟨34,155,189⟩, ⟨35,150,185⟩,
      ⟨36,148,184⟩, ⟨37,80,117⟩, ⟨38,137,175⟩, ⟨39,138,177⟩, ⟨40,142,182⟩, ⟨41,106,147⟩,
      ⟨42,131,173⟩, ⟨43,75,118⟩, ⟨44,90,134⟩, ⟨45,125,170⟩, ⟨46,108,154⟩, ⟨47,92,139⟩,
      ⟨48,81,129⟩, ⟨49,113,162⟩, ⟨50,95,145⟩, ⟨51,102,153⟩, ⟨52,120,172⟩, ⟨53,103,156⟩,
      ⟨54,87,141⟩, ⟨55,109,164⟩, ⟨56,124,180⟩, ⟨57,101,158⟩, ⟨58,78,136⟩, ⟨59,110,169⟩,
      ⟨60,119,179⟩, ⟨61,79,140⟩, ⟨62,73,135⟩, ⟨63,70,133⟩, ⟨64,88,152⟩, ⟨65,86,151⟩,
      ⟨66,121,187⟩, ⟨67,116,183⟩],[],[⟨93,94⟩]⟩
  | 65 => ⟨[⟨5,185,190⟩, ⟨7,93,100⟩, ⟨8,114,122⟩, ⟨9,189,198⟩, ⟨10,91,101⟩, ⟨11,77,88⟩,
      ⟨12,187,199⟩, ⟨13,180,193⟩, ⟨14,130,144⟩, ⟨15,177,192⟩, ⟨16,99,115⟩, ⟨17,145,162⟩,
      ⟨18,84,102⟩, ⟨19,94,113⟩, ⟨20,161,181⟩, ⟨21,158,179⟩, ⟨22,156,178⟩, ⟨23,173,196⟩,
      ⟨24,151,175⟩, ⟨25,169,194⟩, ⟨26,146,172⟩, ⟨27,174,201⟩, ⟨28,82,110⟩, ⟨29,138,167⟩,
      ⟨30,96,126⟩, ⟨31,155,186⟩, ⟨32,85,117⟩, ⟨33,83,116⟩, ⟨34,142,176⟩, ⟨35,153,188⟩,
      ⟨36,166,202⟩, ⟨37,120,157⟩, ⟨38,109,147⟩, ⟨39,97,136⟩, ⟨40,89,129⟩, ⟨41,90,131⟩,
      ⟨42,112,154⟩, ⟨43,98,141⟩, ⟨44,104,148⟩, ⟨45,74,119⟩, ⟨46,78,124⟩, ⟨47,76,123⟩,
      ⟨48,149,197⟩, ⟨49,111,160⟩, ⟨50,121,171⟩, ⟨51,86,137⟩, ⟨52,75,127⟩, ⟨53,79,132⟩,
      ⟨54,105,159⟩, ⟨55,80,135⟩, ⟨56,72,128⟩, ⟨57,134,191⟩, ⟨58,92,150⟩, ⟨59,106,165⟩,
      ⟨60,108,168⟩, ⟨61,103,164⟩, ⟨62,81,143⟩, ⟨63,107,170⟩, ⟨64,118,182⟩, ⟨65,87,152⟩,
      ⟨66,73,139⟩, ⟨67,133,200⟩, ⟨68,95,163⟩, ⟨69,71,140⟩, ⟨70,125,195⟩],[],[⟨183,184⟩]⟩
  | 66 => ⟨[⟨5,85,90⟩, ⟨7,182,189⟩, ⟨8,192,200⟩, ⟨9,150,159⟩, ⟨10,126,136⟩, ⟨11,92,103⟩,
      ⟨12,97,109⟩, ⟨13,157,170⟩, ⟨14,181,195⟩, ⟨15,91,106⟩, ⟨16,78,94⟩, ⟨17,76,93⟩,
      ⟨18,137,155⟩, ⟨19,80,99⟩, ⟨20,147,167⟩, ⟨21,143,164⟩, ⟨22,74,96⟩, ⟨23,79,102⟩,
      ⟨24,98,122⟩, ⟨25,82,107⟩, ⟨26,158,184⟩, ⟨27,169,196⟩, ⟨28,72,100⟩, ⟨29,176,205⟩,
      ⟨30,135,165⟩, ⟨31,172,203⟩, ⟨32,166,198⟩, ⟨33,101,134⟩, ⟨34,89,123⟩, ⟨35,86,121⟩,
      ⟨36,108,144⟩, ⟨37,141,178⟩, ⟨38,125,163⟩, ⟨39,160,199⟩, ⟨40,162,202⟩, ⟨41,110,151⟩,
      ⟨42,146,188⟩, ⟨43,161,204⟩, ⟨44,133,177⟩, ⟨45,148,193⟩, ⟨46,129,175⟩, ⟨47,95,142⟩,
      ⟨48,149,197⟩, ⟨49,152,201⟩, ⟨50,104,154⟩, ⟨51,117,168⟩, ⟨52,87,139⟩, ⟨53,77,130⟩,
      ⟨54,140,194⟩, ⟨55,128,183⟩, ⟨56,75,131⟩, ⟨57,81,138⟩, ⟨58,116,174⟩, ⟨59,73,132⟩,
      ⟨60,113,173⟩, ⟨61,118,179⟩, ⟨62,83,145⟩, ⟨63,124,187⟩, ⟨64,127,191⟩, ⟨65,115,180⟩,
      ⟨66,105,171⟩, ⟨67,119,186⟩, ⟨68,88,156⟩, ⟨69,84,153⟩, ⟨70,120,190⟩, ⟨71,114,185⟩],[],[⟨111,112⟩]⟩
  | 69 => ⟨[⟨5,98,103⟩, ⟨7,148,155⟩, ⟨8,128,136⟩, ⟨9,80,89⟩, ⟨10,163,173⟩, ⟨11,193,204⟩,
      ⟨12,190,202⟩, ⟨13,199,212⟩, ⟨14,91,105⟩, ⟨15,110,125⟩, ⟨16,93,109⟩, ⟨17,82,99⟩,
      ⟨18,122,140⟩, ⟨19,186,205⟩, ⟨20,88,108⟩, ⟨21,83,104⟩, ⟨22,111,133⟩, ⟨23,169,192⟩,
      ⟨24,187,211⟩, ⟨25,153,178⟩, ⟨26,182,208⟩, ⟨27,124,151⟩, ⟨28,101,129⟩, ⟨29,181,210⟩,
      ⟨30,85,115⟩, ⟨31,141,172⟩, ⟨32,139,171⟩, ⟨33,84,117⟩, ⟨34,79,113⟩, ⟨35,162,197⟩,
      ⟨36,138,174⟩, ⟨37,176,213⟩, ⟨38,157,195⟩, ⟨39,175,214⟩, ⟨40,137,177⟩, ⟨41,147,188⟩,
      ⟨42,167,209⟩, ⟨43,164,207⟩, ⟨44,76,120⟩, ⟨45,144,189⟩, ⟨46,81,127⟩, ⟨47,123,170⟩,
      ⟨48,118,166⟩, ⟨49,97,146⟩, ⟨50,134,184⟩, ⟨51,150,201⟩, ⟨52,102,154⟩, ⟨53,96,149⟩,
      ⟨54,107,161⟩, ⟨55,87,142⟩, ⟨56,112,168⟩, ⟨57,75,132⟩, ⟨58,100,158⟩, ⟨59,121,180⟩,
      ⟨60,143,203⟩, ⟨61,145,206⟩, ⟨62,94,156⟩, ⟨63,135,198⟩, ⟨64,130,194⟩, ⟨65,131,196⟩,
      ⟨66,86,152⟩, ⟨67,116,183⟩, ⟨68,92,160⟩, ⟨69,90,159⟩, ⟨70,95,165⟩, ⟨71,114,185⟩,
      ⟨72,119,191⟩, ⟨73,106,179⟩, ⟨74,126,200⟩],[],[⟨77,78⟩]⟩
  | 70 => ⟨[⟨5,206,211⟩, ⟨7,186,193⟩, ⟨8,194,202⟩, ⟨9,133,142⟩, ⟨10,191,201⟩, ⟨11,204,215⟩,
      ⟨12,188,200⟩, ⟨13,176,189⟩, ⟨14,195,209⟩, ⟨15,114,129⟩, ⟨16,169,185⟩, ⟨17,182,199⟩,
      ⟨18,85,103⟩, ⟨19,80,99⟩, ⟨20,136,156⟩, ⟨21,152,173⟩, ⟨22,95,117⟩, ⟨23,81,104⟩,
      ⟨24,137,161⟩, ⟨25,159,184⟩, ⟨26,179,205⟩, ⟨27,163,190⟩, ⟨28,132,160⟩, ⟨29,98,127⟩,
      ⟨30,183,213⟩, ⟨31,87,118⟩, ⟨32,88,120⟩, ⟨33,79,112⟩, ⟨34,76,110⟩, ⟨35,89,124⟩,
      ⟨36,108,144⟩, ⟨37,130,167⟩, ⟨38,83,121⟩, ⟨39,157,196⟩, ⟨40,113,153⟩, ⟨41,84,125⟩,
      ⟨42,105,147⟩, ⟨43,165,208⟩, ⟨44,134,178⟩, ⟨45,77,122⟩, ⟨46,164,210⟩, ⟨47,93,140⟩,
      ⟨48,166,214⟩, ⟨49,82,131⟩, ⟨50,96,146⟩, ⟨51,119,170⟩, ⟨52,123,175⟩, ⟨53,86,139⟩,
      ⟨54,97,151⟩, ⟨55,126,181⟩, ⟨56,141,197⟩, ⟨57,150,207⟩, ⟨58,91,149⟩, ⟨59,115,174⟩,
      ⟨60,138,198⟩, ⟨61,101,162⟩, ⟨62,109,171⟩, ⟨63,154,217⟩, ⟨64,128,192⟩, ⟨65,90,155⟩,
      ⟨66,92,158⟩, ⟨67,145,212⟩, ⟨68,135,203⟩, ⟨69,111,180⟩, ⟨70,78,148⟩, ⟨71,116,187⟩,
      ⟨72,100,172⟩, ⟨73,143,216⟩, ⟨74,94,168⟩, ⟨75,102,177⟩],[],[⟨106,107⟩]⟩
  | 73 => ⟨[⟨5,200,205⟩, ⟨7,218,225⟩, ⟨8,195,203⟩, ⟨9,96,105⟩, ⟨10,212,222⟩, ⟨11,83,94⟩,
      ⟨12,91,103⟩, ⟨13,93,106⟩, ⟨14,81,95⟩, ⟨15,100,115⟩, ⟨16,118,134⟩, ⟨17,206,223⟩,
      ⟨18,190,208⟩, ⟨19,131,150⟩, ⟨20,191,211⟩, ⟨21,119,140⟩, ⟨22,89,111⟩, ⟨23,179,202⟩,
      ⟨24,90,114⟩, ⟨25,133,158⟩, ⟨26,194,220⟩, ⟨27,170,197⟩, ⟨28,168,196⟩, ⟨29,87,116⟩,
      ⟨30,163,193⟩, ⟨31,155,186⟩, ⟨32,157,189⟩, ⟨33,97,130⟩, ⟨34,192,226⟩, ⟨35,85,120⟩,
      ⟨36,188,224⟩, ⟨37,141,178⟩, ⟨38,79,117⟩, ⟨39,182,221⟩, ⟨40,144,184⟩, ⟨41,112,153⟩,
      ⟨42,127,169⟩, ⟨43,80,123⟩, ⟨44,132,176⟩, ⟨45,107,152⟩, ⟨46,110,156⟩, ⟨47,172,219⟩,
      ⟨48,129,177⟩, ⟨49,138,187⟩, ⟨50,125,175⟩, ⟨51,109,160⟩, ⟨52,164,216⟩, ⟨53,121,174⟩,
      ⟨54,126,180⟩, ⟨55,99,154⟩, ⟨56,161,217⟩, ⟨57,142,199⟩, ⟨58,88,146⟩, ⟨59,108,167⟩,
      ⟨60,102,162⟩, ⟨61,122,183⟩, ⟨62,86,148⟩, ⟨63,84,147⟩, ⟨64,149,213⟩, ⟨65,145,210⟩,
      ⟨66,135,201⟩, ⟨67,92,159⟩, ⟨68,139,207⟩, ⟨69,82,151⟩, ⟨70,101,171⟩, ⟨71,143,214⟩,
      ⟨72,113,185⟩, ⟨73,136,209⟩, ⟨74,124,198⟩, ⟨75,98,173⟩, ⟨76,128,204⟩, ⟨77,104,181⟩,
      ⟨78,137,215⟩],[],[⟨165,166⟩]⟩
  | 74 => ⟨[⟨5,140,145⟩, ⟨7,105,112⟩, ⟨8,91,99⟩, ⟨9,210,219⟩, ⟨10,217,227⟩, ⟨11,87,98⟩,
      ⟨12,96,108⟩, ⟨13,125,138⟩, ⟨14,92,106⟩, ⟨15,143,158⟩, ⟨16,207,223⟩, ⟨17,205,222⟩,
      ⟨18,197,215⟩, ⟨19,168,187⟩, ⟨20,204,224⟩, ⟨21,162,183⟩, ⟨22,160,182⟩, ⟨23,90,113⟩,
      ⟨24,83,107⟩, ⟨25,171,196⟩, ⟨26,115,141⟩, ⟨27,167,194⟩, ⟨28,81,109⟩, ⟨29,93,122⟩,
      ⟨30,169,199⟩, ⟨31,178,209⟩, ⟨32,149,181⟩, ⟨33,85,118⟩, ⟨34,192,226⟩, ⟨35,137,172⟩,
      ⟨36,84,120⟩, ⟨37,119,156⟩, ⟨38,157,195⟩, ⟨39,159,198⟩, ⟨40,176,216⟩, ⟨41,179,220⟩,
      ⟨42,94,136⟩, ⟨43,86,129⟩, ⟨44,177,221⟩, ⟨45,82,127⟩, ⟨46,124,170⟩, ⟨47,95,142⟩,
      ⟨48,100,148⟩, ⟨49,117,166⟩, ⟨50,130,180⟩, ⟨51,150,201⟩, ⟨52,123,175⟩, ⟨53,80,133⟩,
      ⟨54,154,208⟩, ⟨55,151,206⟩, ⟨56,155,211⟩, ⟨57,131,188⟩, ⟨58,89,147⟩, ⟨59,134,193⟩,
      ⟨60,153,213⟩, ⟨61,102,163⟩, ⟨62,103,165⟩, ⟨63,101,164⟩, ⟨64,126,190⟩, ⟨65,121,186⟩,
      ⟨66,152,218⟩, ⟨67,135,202⟩, ⟨68,144,212⟩, ⟨69,116,185⟩, ⟨70,104,174⟩, ⟨71,132,203⟩,
      ⟨72,128,200⟩, ⟨73,88,161⟩, ⟨74,110,184⟩, ⟨75,139,214⟩, ⟨76,97,173⟩, ⟨77,114,191⟩,
      ⟨78,111,189⟩, ⟨79,146,225⟩],[],[⟨228,229⟩]⟩
  | 77 => ⟨[⟨5,188,193⟩, ⟨7,137,144⟩, ⟨8,110,118⟩, ⟨9,86,95⟩, ⟨10,166,176⟩, ⟨11,85,96⟩,
      ⟨12,200,212⟩, ⟨13,106,119⟩, ⟨14,191,205⟩, ⟨15,113,128⟩, ⟨16,211,227⟩, ⟨17,199,216⟩,
      ⟨18,204,222⟩, ⟨19,196,215⟩, ⟨20,208,228⟩, ⟨21,143,164⟩, ⟨22,185,207⟩, ⟨23,92,115⟩,
      ⟨24,170,194⟩, ⟨25,120,145⟩, ⟨26,103,129⟩, ⟨27,179,206⟩, ⟨28,210,238⟩, ⟨29,192,221⟩,
      ⟨30,172,202⟩, ⟨31,153,184⟩, ⟨32,201,233⟩, ⟨33,93,126⟩, ⟨34,91,125⟩, ⟨35,178,213⟩,
      ⟨36,195,231⟩, ⟨37,90,127⟩, ⟨38,116,154⟩, ⟨39,123,162⟩, ⟨40,94,134⟩, ⟨41,97,138⟩,
      ⟨42,88,130⟩, ⟨43,124,167⟩, ⟨44,107,151⟩, ⟨45,132,177⟩, ⟨46,114,160⟩, ⟨47,89,136⟩,
      ⟨48,189,237⟩, ⟨49,174,223⟩, ⟨50,186,236⟩, ⟨51,181,232⟩, ⟨52,87,139⟩, ⟨53,165,218⟩,
      ⟨54,98,152⟩, ⟨55,159,214⟩, ⟨56,142,198⟩, ⟨57,83,140⟩, ⟨58,105,163⟩, ⟨59,131,190⟩,
      ⟨60,122,182⟩, ⟨61,100,161⟩, ⟨62,135,197⟩, ⟨63,84,147⟩, ⟨64,156,220⟩, ⟨65,104,169⟩,
      ⟨66,109,175⟩, ⟨67,168,235⟩, ⟨68,149,217⟩, ⟨69,102,171⟩, ⟨70,117,187⟩, ⟨71,158,229⟩,
      ⟨72,101,173⟩, ⟨73,157,230⟩, ⟨74,150,224⟩, ⟨75,108,183⟩, ⟨76,133,209⟩, ⟨77,148,225⟩,
      ⟨78,141,219⟩, ⟨79,155,234⟩, ⟨80,146,226⟩, ⟨81,99,180⟩, ⟨82,121,203⟩],[],[⟨111,112⟩]⟩
  | 81 => ⟨[⟨5,115,120⟩, ⟨7,92,99⟩, ⟨8,226,234⟩, ⟨9,238,247⟩, ⟨10,236,246⟩, ⟨11,156,167⟩,
      ⟨12,231,243⟩, ⟨13,228,241⟩, ⟨14,225,239⟩, ⟨15,222,237⟩, ⟨16,105,121⟩, ⟨17,100,117⟩,
      ⟨18,104,122⟩, ⟨19,211,230⟩, ⟨20,229,249⟩, ⟨21,206,227⟩, ⟨22,89,111⟩, ⟨23,201,224⟩,
      ⟨24,199,223⟩, ⟨25,123,148⟩, ⟨26,194,220⟩, ⟨27,191,218⟩, ⟨28,188,216⟩, ⟨29,221,250⟩,
      ⟨30,116,146⟩, ⟨31,132,163⟩, ⟨32,103,135⟩, ⟨33,107,140⟩, ⟨34,210,244⟩, ⟨35,170,205⟩,
      ⟨36,129,165⟩, ⟨37,106,143⟩, ⟨38,162,200⟩, ⟨39,159,198⟩, ⟨40,157,197⟩, ⟨41,154,195⟩,
      ⟨42,151,193⟩, ⟨43,149,192⟩, ⟨44,108,152⟩, ⟨45,144,189⟩, ⟨46,93,139⟩, ⟨47,155,202⟩,
      ⟨48,136,184⟩, ⟨49,196,245⟩, ⟨50,130,180⟩, ⟨51,126,177⟩, ⟨52,183,235⟩, ⟨53,187,240⟩,
      ⟨54,91,145⟩, ⟨55,131,186⟩, ⟨56,125,181⟩, ⟨57,128,185⟩, ⟨58,110,168⟩, ⟨59,114,173⟩,
      ⟨60,182,242⟩, ⟨61,97,158⟩, ⟨62,147,209⟩, ⟨63,169,232⟩, ⟨64,96,160⟩, ⟨65,142,207⟩,
      ⟨66,109,175⟩, ⟨67,150,217⟩, ⟨68,98,166⟩, ⟨69,179,248⟩, ⟨70,94,164⟩, ⟨71,119,190⟩,
      ⟨72,102,174⟩, ⟨73,88,161⟩, ⟨74,138,212⟩, ⟨75,101,176⟩, ⟨76,127,203⟩, ⟨77,137,214⟩,
      ⟨78,141,219⟩, ⟨79,134,213⟩, ⟨80,153,233⟩, ⟨81,90,171⟩, ⟨82,133,215⟩, ⟨83,95,178⟩,
      ⟨84,124,208⟩, ⟨85,87,172⟩, ⟨86,118,204⟩],[],[⟨112,113⟩]⟩
  | _ => ⟨[],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bounded5 (t : ℕ) (enough : t=0 ∨ 2*5-4<t) (small : ¬ grows 5 t) : Base 5 t := by
  have list : t=0 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=16 ∨ t=17 ∨ t=18 ∨ t=20 ∨ t=21 ∨ t=22 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=32 ∨ t=33 ∨ t=34 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=40 ∨ t=41 ∨ t=42 ∨ t=44 ∨ t=45 ∨ t=46 ∨ t=48 ∨ t=49 ∨ t=50 ∨ t=52 ∨ t=53 ∨ t=54 ∨ t=56 ∨ t=57 ∨ t=58 ∨ t=60 ∨ t=61 ∨ t=62 ∨ t=65 ∨ t=66 ∨ t=69 ∨ t=70 ∨ t=73 ∨ t=74 ∨ t=77 ∨ t=81 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  refine ⟨prefix5 t,MixedPlan.valid_of_check ?_⟩
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H2_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H2_R1.H1]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.Base w t := by
      apply MixedTable.extend_to_all _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.bounded4 s enough small
      · exact MixedTable.bounded5 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.realizes odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
