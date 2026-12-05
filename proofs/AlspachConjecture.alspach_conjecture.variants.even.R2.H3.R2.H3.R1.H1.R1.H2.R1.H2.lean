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

private theorem c6_1_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 1 1 2 := by
  refine ⟨⟨[⟨6,8,14⟩],
      [⟨9,12,10,11⟩],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_6_0 : ∃ P : MixedPlan, P.Valid 0 6 1 0 6 := by
  refine ⟨⟨[⟨6,8,14⟩],
      [],
      [⟨9,10⟩, ⟨11,12⟩, ⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_2_23 : ∃ P : MixedPlan, P.Valid 23 6 1 0 2 := by
  refine ⟨⟨[⟨6,8,9⟩],
      [],
      [⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_3_25 : ∃ P : MixedPlan, P.Valid 25 6 1 0 3 := by
  refine ⟨⟨[⟨6,8,11⟩],
      [],
      [⟨9,10⟩, ⟨12,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_4_27 : ∃ P : MixedPlan, P.Valid 27 6 1 0 4 := by
  refine ⟨⟨[⟨6,8,13⟩],
      [],
      [⟨9,10⟩, ⟨11,12⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_1_0_5_29 : ∃ P : MixedPlan, P.Valid 29 6 1 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩],
      [],
      [⟨9,10⟩, ⟨11,12⟩, ⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 2 1 2 := by
  refine ⟨⟨[⟨6,12,18⟩, ⟨8,9,17⟩],
      [⟨10,16,11,15⟩],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_6_0 : ∃ P : MixedPlan, P.Valid 0 6 2 0 6 := by
  refine ⟨⟨[⟨6,12,18⟩, ⟨8,9,17⟩],
      [],
      [⟨10,11⟩, ⟨13,15⟩, ⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_2_29 : ∃ P : MixedPlan, P.Valid 29 6 2 0 2 := by
  refine ⟨⟨[⟨6,9,14⟩, ⟨8,10,11⟩],
      [],
      [⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_3_31 : ∃ P : MixedPlan, P.Valid 31 6 2 0 3 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,12⟩],
      [],
      [⟨11,13⟩, ⟨15,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_4_33 : ∃ P : MixedPlan, P.Valid 33 6 2 0 4 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,11,13⟩],
      [],
      [⟨10,12⟩, ⟨15,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_2_0_5_35 : ∃ P : MixedPlan, P.Valid 35 6 2 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,16⟩],
      [],
      [⟨11,12⟩, ⟨13,15⟩, ⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 3 1 2 := by
  refine ⟨⟨[⟨6,15,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩],
      [⟨11,16,13,14⟩],
      [⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_6_0 : ∃ P : MixedPlan, P.Valid 0 6 3 0 6 := by
  refine ⟨⟨[⟨6,15,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩],
      [],
      [⟨11,13⟩, ⟨14,16⟩, ⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_2_35 : ∃ P : MixedPlan, P.Valid 35 6 3 0 2 := by
  refine ⟨⟨[⟨6,11,17⟩, ⟨8,12,15⟩, ⟨9,10,16⟩],
      [],
      [⟨13,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_3_37 : ∃ P : MixedPlan, P.Valid 37 6 3 0 3 := by
  refine ⟨⟨[⟨6,12,18⟩, ⟨8,9,17⟩, ⟨10,11,16⟩],
      [],
      [⟨13,15⟩, ⟨14,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_4_39 : ∃ P : MixedPlan, P.Valid 39 6 3 0 4 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,19⟩, ⟨11,12,16⟩],
      [],
      [⟨13,15⟩, ⟨17,18⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_3_0_5_41 : ∃ P : MixedPlan, P.Valid 41 6 3 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,19⟩, ⟨11,12,18⟩],
      [],
      [⟨13,15⟩, ⟨16,17⟩, ⟨20,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 4 1 2 := by
  refine ⟨⟨[⟨6,18,24⟩, ⟨8,15,23⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [⟨16,20,17,19⟩],
      [⟨12,14⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_6_0 : ∃ P : MixedPlan, P.Valid 0 6 4 0 6 := by
  refine ⟨⟨[⟨6,18,24⟩, ⟨8,15,23⟩, ⟨9,13,22⟩, ⟨10,11,21⟩],
      [],
      [⟨12,14⟩, ⟨16,17⟩, ⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_2_41 : ∃ P : MixedPlan, P.Valid 41 6 4 0 2 := by
  refine ⟨⟨[⟨6,14,20⟩, ⟨8,11,19⟩, ⟨9,15,17⟩, ⟨10,13,18⟩],
      [],
      [⟨12,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_3_43 : ∃ P : MixedPlan, P.Valid 43 6 4 0 3 := by
  refine ⟨⟨[⟨6,15,21⟩, ⟨8,12,20⟩, ⟨9,10,19⟩, ⟨11,14,18⟩],
      [],
      [⟨13,17⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_4_45 : ∃ P : MixedPlan, P.Valid 45 6 4 0 4 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,19⟩, ⟨11,12,22⟩, ⟨13,15,17⟩],
      [],
      [⟨16,18⟩, ⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_4_0_5_47 : ∃ P : MixedPlan, P.Valid 47 6 4 0 5 := by
  refine ⟨⟨[⟨6,8,14⟩, ⟨9,10,19⟩, ⟨11,12,23⟩, ⟨13,16,18⟩],
      [],
      [⟨15,17⟩, ⟨20,21⟩, ⟨22,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_5_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 5 1 2 := by
  refine ⟨⟨[⟨6,21,27⟩, ⟨8,18,26⟩, ⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [⟨13,22,15,20⟩],
      [⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_5_0_4_0 : ∃ P : MixedPlan, P.Valid 0 6 5 0 4 := by
  refine ⟨⟨[⟨6,15,21⟩, ⟨8,17,25⟩, ⟨9,13,22⟩, ⟨10,14,24⟩, ⟨11,12,23⟩],
      [],
      [⟨16,18⟩, ⟨19,20⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_5_0_2_47 : ∃ P : MixedPlan, P.Valid 47 6 5 0 2 := by
  refine ⟨⟨[⟨6,17,23⟩, ⟨8,14,22⟩, ⟨9,12,21⟩, ⟨10,18,19⟩, ⟨11,16,20⟩],
      [],
      [⟨13,15⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_5_0_3_49 : ∃ P : MixedPlan, P.Valid 49 6 5 0 3 := by
  refine ⟨⟨[⟨6,18,24⟩, ⟨8,15,23⟩, ⟨9,13,22⟩, ⟨10,11,21⟩, ⟨12,17,20⟩],
      [],
      [⟨14,16⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_6_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 6 1 2 := by
  refine ⟨⟨[⟨6,24,30⟩, ⟨8,21,29⟩, ⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,15,26⟩, ⟨12,13,25⟩],
      [⟨14,20,16,18⟩],
      [⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_6_0_4_0 : ∃ P : MixedPlan, P.Valid 0 6 6 0 4 := by
  refine ⟨⟨[⟨6,22,28⟩, ⟨8,16,24⟩, ⟨9,14,23⟩, ⟨10,17,27⟩, ⟨11,15,26⟩, ⟨12,13,25⟩],
      [],
      [⟨18,19⟩, ⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_6_0_2_53 : ∃ P : MixedPlan, P.Valid 53 6 6 0 2 := by
  refine ⟨⟨[⟨6,20,26⟩, ⟨8,17,25⟩, ⟨9,15,24⟩, ⟨10,13,23⟩, ⟨12,19,22⟩, ⟨14,18,21⟩],
      [],
      [⟨11,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_6_0_3_55 : ∃ P : MixedPlan, P.Valid 55 6 6 0 3 := by
  refine ⟨⟨[⟨6,21,27⟩, ⟨8,18,26⟩, ⟨9,16,25⟩, ⟨10,14,24⟩, ⟨11,12,23⟩, ⟨13,20,22⟩],
      [],
      [⟨15,17⟩, ⟨19,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_7_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 7 1 2 := by
  refine ⟨⟨[⟨6,27,33⟩, ⟨8,24,32⟩, ⟨9,22,31⟩, ⟨10,20,30⟩, ⟨11,18,29⟩, ⟨12,14,26⟩, ⟨13,15,28⟩],
      [⟨19,25,21,23⟩],
      [⟨16,17⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_7_0_4_0 : ∃ P : MixedPlan, P.Valid 0 6 7 0 4 := by
  refine ⟨⟨[⟨6,25,31⟩, ⟨8,16,24⟩, ⟨9,21,30⟩, ⟨10,17,27⟩, ⟨11,18,29⟩, ⟨12,14,26⟩, ⟨13,15,28⟩],
      [],
      [⟨19,20⟩, ⟨22,23⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_7_0_2_59 : ∃ P : MixedPlan, P.Valid 59 6 7 0 2 := by
  refine ⟨⟨[⟨6,23,29⟩, ⟨8,20,28⟩, ⟨9,18,27⟩, ⟨10,14,24⟩, ⟨11,15,26⟩, ⟨12,13,25⟩, ⟨16,21,22⟩],
      [],
      [⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_7_0_3_61 : ∃ P : MixedPlan, P.Valid 61 6 7 0 3 := by
  refine ⟨⟨[⟨6,24,30⟩, ⟨8,21,29⟩, ⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,15,26⟩, ⟨12,13,25⟩, ⟨16,22,23⟩],
      [],
      [⟨14,20⟩, ⟨18,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_8_1_2_0 : ∃ P : MixedPlan, P.Valid 0 6 8 1 2 := by
  refine ⟨⟨[⟨6,30,36⟩, ⟨8,27,35⟩, ⟨9,25,34⟩, ⟨10,23,33⟩, ⟨11,21,32⟩, ⟨12,16,28⟩, ⟨13,18,31⟩, ⟨14,15,29⟩],
      [⟨17,22,19,20⟩],
      [⟨24,26⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_8_0_4_0 : ∃ P : MixedPlan, P.Valid 0 6 8 0 4 := by
  refine ⟨⟨[⟨6,17,23⟩, ⟨8,26,34⟩, ⟨9,24,33⟩, ⟨10,22,32⟩, ⟨11,18,29⟩, ⟨12,19,31⟩, ⟨13,15,28⟩, ⟨14,16,30⟩],
      [],
      [⟨20,21⟩, ⟨25,27⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_8_0_2_65 : ∃ P : MixedPlan, P.Valid 65 6 8 0 2 := by
  refine ⟨⟨[⟨6,26,32⟩, ⟨8,23,31⟩, ⟨9,21,30⟩, ⟨10,19,29⟩, ⟨11,13,24⟩, ⟨12,15,27⟩, ⟨17,20,28⟩, ⟨18,22,25⟩],
      [],
      [⟨14,16⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c6_8_0_3_67 : ∃ P : MixedPlan, P.Valid 67 6 8 0 3 := by
  refine ⟨⟨[⟨6,27,33⟩, ⟨8,24,32⟩, ⟨9,22,31⟩, ⟨10,20,30⟩, ⟨11,18,29⟩, ⟨12,14,26⟩, ⟨13,15,28⟩, ⟨19,23,25⟩],
      [],
      [⟨17,21⟩, ⟨16,0⟩]⟩,MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short6_1 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*1+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 1 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 1≠1 ∧ 1≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 1 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_1_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c6_1_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c6_1_0_2_23 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_1_0_3_25 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_1_0_4_27 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_1_0_5_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_2 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*2+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 2 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 2≠1 ∧ 2≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 2 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_2_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c6_2_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c6_2_0_2_29 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_2_0_3_31 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_2_0_4_33 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_2_0_5_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_3 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*3+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 3 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 3≠1 ∧ 3≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 3 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_3_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c6_3_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c6_3_0_2_35 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_3_0_3_37 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_3_0_4_39 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_3_0_5_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_4 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*4+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 4 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 4≠1 ∧ 4≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 4 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_4_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_certificate odd pairs c6_4_0_6_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 ∨ h=4 ∨ h=5 by omega) with rfl|rfl|rfl|rfl
  · exact from_certificate odd pairs c6_4_0_2_41 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_4_0_3_43 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_4_0_4_45 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_4_0_5_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_5 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*5+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 5 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 5≠1 ∧ 5≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 5 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_5_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c6_5_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c6_5_0_2_47 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_5_0_3_49 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_6 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*6+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 6 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 6≠1 ∧ 6≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 6 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_6_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c6_6_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c6_6_0_2_53 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_6_0_3_55 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_7 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*7+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 7 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 7≠1 ∧ 7≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 7 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_7_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c6_7_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c6_7_0_2_59 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_7_0_3_61 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

private theorem short6_8 {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (hh : 2 ≤ h) (total : 6+3*8+4*q+h=n/2)
    (exc : ¬ Exceptional n 6 8 h) (extra : 6=8 → q=0 ∧ h=2 ∧ 8≠1 ∧ 8≠2) :
    Realizes (Circulant n (jumps 6))ᶜ (bulk n 8 q 0 h) := by
  by_cases squares : 1 ≤ q
  · exact from_certificate odd pairs c6_8_1_2_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_certificate odd pairs c6_8_0_4_0 (Or.inl rfl) (by omega) (by omega) total (by decide)
  rcases (show h=2 ∨ h=3 by omega) with rfl|rfl
  · exact from_certificate odd pairs c6_8_0_2_65 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)
  · exact from_certificate odd pairs c6_8_0_3_67 (Or.inr (by obtain ⟨z,hz⟩ := odd; omega)) (by omega) (by omega) total (by decide)

theorem realizes {n : ℕ} [NeZero n] (odd : Odd n) (pairs : ConsecutivePairs n)
    (w t q h : ℕ) (hw : 6 ≤ w) (up : w ≤ 6) (ht : 0 < t) (short : t ≤ 2*w-4) (hh : 2 ≤ h)
    (total : w+3*t+4*q+h=n/2) (exc : ¬ Exceptional n w t h)
    (extra : w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) :
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h) := by
  interval_cases w
  · rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact short6_1 odd pairs q h hh total exc extra
    · exact short6_2 odd pairs q h hh total exc extra
    · exact short6_3 odd pairs q h hh total exc extra
    · exact short6_4 odd pairs q h hh total exc extra
    · exact short6_5 odd pairs q h hh total exc extra
    · exact short6_6 odd pairs q h hh total exc extra
    · exact short6_7 odd pairs q h hh total exc extra
    · exact short6_8 odd pairs q h hh total exc extra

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

/- MixedPrefix6 -/
section
namespace TwoHams.MixedTable

private def prefix6 : ℕ → MixedPlan
  | 0 => ⟨[],[],[⟨6,8⟩]⟩
  | 9 => ⟨[⟨6,22,28⟩, ⟨8,23,31⟩, ⟨9,24,33⟩, ⟨10,19,29⟩, ⟨11,15,26⟩, ⟨12,20,32⟩,
      ⟨13,17,30⟩, ⟨14,21,35⟩, ⟨16,18,34⟩],[],[⟨25,27⟩]⟩
  | 10 => ⟨[⟨6,24,30⟩, ⟨8,29,37⟩, ⟨9,22,31⟩, ⟨10,25,35⟩, ⟨11,21,32⟩, ⟨12,14,26⟩,
      ⟨13,23,36⟩, ⟨15,19,34⟩, ⟨16,17,33⟩, ⟨18,20,38⟩],[],[⟨27,28⟩]⟩
  | 11 => ⟨[⟨6,28,34⟩, ⟨8,29,37⟩, ⟨9,30,39⟩, ⟨10,22,32⟩, ⟨11,20,31⟩, ⟨12,26,38⟩,
      ⟨13,27,40⟩, ⟨14,19,33⟩, ⟨15,21,36⟩, ⟨16,25,41⟩, ⟨17,18,35⟩],[],[⟨23,24⟩]⟩
  | 12 => ⟨[⟨6,29,35⟩, ⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,32,42⟩, ⟨11,27,38⟩, ⟨12,22,34⟩,
      ⟨13,17,30⟩, ⟨14,25,39⟩, ⟨15,28,43⟩, ⟨16,20,36⟩, ⟨18,19,37⟩, ⟨21,23,44⟩],[],[⟨24,26⟩]⟩
  | 13 => ⟨[⟨6,34,40⟩, ⟨8,36,44⟩, ⟨9,20,29⟩, ⟨10,37,47⟩, ⟨11,24,35⟩, ⟨12,31,43⟩,
      ⟨13,26,39⟩, ⟨14,19,33⟩, ⟨15,27,42⟩, ⟨16,22,38⟩, ⟨17,28,45⟩, ⟨18,23,41⟩,
      ⟨21,25,46⟩],[],[⟨30,32⟩]⟩
  | 14 => ⟨[⟨6,28,34⟩, ⟨8,41,49⟩, ⟨9,39,48⟩, ⟨10,21,31⟩, ⟨11,35,46⟩, ⟨12,26,38⟩,
      ⟨13,29,42⟩, ⟨14,36,50⟩, ⟨15,30,45⟩, ⟨16,27,43⟩, ⟨17,23,40⟩, ⟨18,19,37⟩,
      ⟨20,24,44⟩, ⟨22,25,47⟩],[],[⟨32,33⟩]⟩
  | 15 => ⟨[⟨6,47,53⟩, ⟨8,26,34⟩, ⟨9,42,51⟩, ⟨10,33,43⟩, ⟨11,27,38⟩, ⟨12,32,44⟩,
      ⟨13,24,37⟩, ⟨14,21,35⟩, ⟨15,30,45⟩, ⟨16,36,52⟩, ⟨17,22,39⟩, ⟨18,28,46⟩,
      ⟨19,31,50⟩, ⟨20,29,49⟩, ⟨23,25,48⟩],[],[⟨40,41⟩]⟩
  | 16 => ⟨[⟨6,44,50⟩, ⟨8,35,43⟩, ⟨9,24,33⟩, ⟨10,38,48⟩, ⟨11,41,52⟩, ⟨12,30,42⟩,
      ⟨13,27,40⟩, ⟨14,39,53⟩, ⟨15,32,47⟩, ⟨16,20,36⟩, ⟨17,28,45⟩, ⟨18,19,37⟩,
      ⟨21,25,46⟩, ⟨22,34,56⟩, ⟨23,31,54⟩, ⟨26,29,55⟩],[],[⟨49,51⟩]⟩
  | 18 => ⟨[⟨6,56,62⟩, ⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,49,59⟩, ⟨11,46,57⟩, ⟨12,30,42⟩,
      ⟨13,39,52⟩, ⟨14,47,61⟩, ⟨15,45,60⟩, ⟨16,37,53⟩, ⟨17,27,44⟩, ⟨18,25,43⟩,
      ⟨19,29,48⟩, ⟨20,38,58⟩, ⟨21,34,55⟩, ⟨22,32,54⟩, ⟨23,28,51⟩, ⟨24,26,50⟩],[],[⟨35,36⟩]⟩
  | 19 => ⟨[⟨6,27,33⟩, ⟨8,56,64⟩, ⟨9,39,48⟩, ⟨10,47,57⟩, ⟨11,40,51⟩, ⟨12,31,43⟩,
      ⟨13,50,63⟩, ⟨14,32,46⟩, ⟨15,37,52⟩, ⟨16,38,54⟩, ⟨17,45,62⟩, ⟨18,42,60⟩,
      ⟨19,34,53⟩, ⟨20,41,61⟩, ⟨21,44,65⟩, ⟨22,36,58⟩, ⟨23,26,49⟩, ⟨24,35,59⟩,
      ⟨25,30,55⟩],[],[⟨28,29⟩]⟩
  | 20 => ⟨[⟨6,37,43⟩, ⟨8,59,67⟩, ⟨9,36,45⟩, ⟨10,32,42⟩, ⟨11,30,41⟩, ⟨12,40,52⟩,
      ⟨13,51,64⟩, ⟨14,33,47⟩, ⟨15,53,68⟩, ⟨16,50,66⟩, ⟨17,46,63⟩, ⟨18,39,57⟩,
      ⟨19,29,48⟩, ⟨20,35,55⟩, ⟨21,44,65⟩, ⟨22,27,49⟩, ⟨23,38,61⟩, ⟨24,34,58⟩,
      ⟨25,31,56⟩, ⟨26,28,54⟩],[],[⟨60,62⟩]⟩
  | 22 => ⟨[⟨6,44,50⟩, ⟨8,58,66⟩, ⟨9,30,39⟩, ⟨10,63,73⟩, ⟨11,57,68⟩, ⟨12,29,41⟩,
      ⟨13,33,46⟩, ⟨14,51,65⟩, ⟨15,49,64⟩, ⟨16,38,54⟩, ⟨17,43,60⟩, ⟨18,52,70⟩,
      ⟨19,37,56⟩, ⟨20,42,62⟩, ⟨21,53,74⟩, ⟨22,47,69⟩, ⟨23,32,55⟩, ⟨24,48,72⟩,
      ⟨25,36,61⟩, ⟨26,45,71⟩, ⟨27,40,67⟩, ⟨28,31,59⟩],[],[⟨34,35⟩]⟩
  | 23 => ⟨[⟨6,41,47⟩, ⟨8,68,76⟩, ⟨9,66,75⟩, ⟨10,67,77⟩, ⟨11,38,49⟩, ⟨12,60,72⟩,
      ⟨13,57,70⟩, ⟨14,36,50⟩, ⟨15,37,52⟩, ⟨16,35,51⟩, ⟨17,45,62⟩, ⟨18,46,64⟩,
      ⟨19,55,74⟩, ⟨20,53,73⟩, ⟨21,48,69⟩, ⟨22,32,54⟩, ⟨23,40,63⟩, ⟨24,34,58⟩,
      ⟨25,31,56⟩, ⟨26,39,65⟩, ⟨27,44,71⟩, ⟨28,33,61⟩, ⟨29,30,59⟩],[],[⟨42,43⟩]⟩
  | 24 => ⟨[⟨6,45,51⟩, ⟨8,63,71⟩, ⟨9,33,42⟩, ⟨10,65,75⟩, ⟨11,69,80⟩, ⟨12,56,68⟩,
      ⟨13,34,47⟩, ⟨14,46,60⟩, ⟨15,37,52⟩, ⟨16,39,55⟩, ⟨17,31,48⟩, ⟨18,41,59⟩,
      ⟨19,43,62⟩, ⟨20,53,73⟩, ⟨21,58,79⟩, ⟨22,50,72⟩, ⟨23,38,61⟩, ⟨24,54,78⟩,
      ⟨25,32,57⟩, ⟨26,44,70⟩, ⟨27,40,67⟩, ⟨28,49,77⟩, ⟨29,35,64⟩, ⟨30,36,66⟩],[],[⟨74,76⟩]⟩
  | 26 => ⟨[⟨6,80,86⟩, ⟨8,71,79⟩, ⟨9,73,82⟩, ⟨10,37,47⟩, ⟨11,43,54⟩, ⟨12,51,63⟩,
      ⟨13,33,46⟩, ⟨14,38,52⟩, ⟨15,69,84⟩, ⟨16,48,64⟩, ⟨17,49,66⟩, ⟨18,57,75⟩,
      ⟨19,58,77⟩, ⟨20,56,76⟩, ⟨21,62,83⟩, ⟨22,59,81⟩, ⟨23,55,78⟩, ⟨24,50,74⟩,
      ⟨25,36,61⟩, ⟨26,34,60⟩, ⟨27,40,67⟩, ⟨28,42,70⟩, ⟨29,39,68⟩, ⟨30,35,65⟩,
      ⟨31,41,72⟩, ⟨32,53,85⟩],[],[⟨44,45⟩]⟩
  | 27 => ⟨[⟨6,36,42⟩, ⟨8,44,52⟩, ⟨9,34,43⟩, ⟨10,76,86⟩, ⟨11,46,57⟩, ⟨12,37,49⟩,
      ⟨13,56,69⟩, ⟨14,53,67⟩, ⟨15,66,81⟩, ⟨16,58,74⟩, ⟨17,70,87⟩, ⟨18,54,72⟩,
      ⟨19,65,84⟩, ⟨20,59,79⟩, ⟨21,41,62⟩, ⟨22,63,85⟩, ⟨23,60,83⟩, ⟨24,64,88⟩,
      ⟨25,50,75⟩, ⟨26,47,73⟩, ⟨27,55,82⟩, ⟨28,61,89⟩, ⟨29,51,80⟩, ⟨30,48,78⟩,
      ⟨31,40,71⟩, ⟨32,45,77⟩, ⟨33,35,68⟩],[],[⟨38,39⟩]⟩
  | 28 => ⟨[⟨6,38,44⟩, ⟨8,45,53⟩, ⟨9,81,90⟩, ⟨10,79,89⟩, ⟨11,39,50⟩, ⟨12,63,75⟩,
      ⟨13,69,82⟩, ⟨14,70,84⟩, ⟨15,65,80⟩, ⟨16,41,57⟩, ⟨17,35,52⟩, ⟨18,36,54⟩,
      ⟨19,67,86⟩, ⟨20,40,60⟩, ⟨21,37,58⟩, ⟨22,56,78⟩, ⟨23,48,71⟩, ⟨24,59,83⟩,
      ⟨25,47,72⟩, ⟨26,61,87⟩, ⟨27,49,76⟩, ⟨28,64,92⟩, ⟨29,62,91⟩, ⟨30,43,73⟩,
      ⟨31,46,77⟩, ⟨32,42,74⟩, ⟨33,55,88⟩, ⟨34,51,85⟩],[],[⟨66,68⟩]⟩
  | 30 => ⟨[⟨6,90,96⟩, ⟨8,41,49⟩, ⟨9,55,64⟩, ⟨10,43,53⟩, ⟨11,78,89⟩, ⟨12,80,92⟩,
      ⟨13,48,61⟩, ⟨14,42,56⟩, ⟨15,58,73⟩, ⟨16,63,79⟩, ⟨17,77,94⟩, ⟨18,69,87⟩,
      ⟨19,57,76⟩, ⟨20,54,74⟩, ⟨21,70,91⟩, ⟨22,37,59⟩, ⟨23,72,95⟩, ⟨24,44,68⟩,
      ⟨25,60,85⟩, ⟨26,62,88⟩, ⟨27,39,66⟩, ⟨28,65,93⟩, ⟨29,38,67⟩, ⟨30,45,75⟩,
      ⟨31,40,71⟩, ⟨32,50,82⟩, ⟨33,51,84⟩, ⟨34,52,86⟩, ⟨35,46,81⟩, ⟨36,47,83⟩],[],[⟨97,98⟩]⟩
  | 31 => ⟨[⟨6,91,97⟩, ⟨8,48,56⟩, ⟨9,92,101⟩, ⟨10,44,54⟩, ⟨11,40,51⟩, ⟨12,47,59⟩,
      ⟨13,87,100⟩, ⟨14,50,64⟩, ⟨15,38,53⟩, ⟨16,65,81⟩, ⟨17,79,96⟩, ⟨18,71,89⟩,
      ⟨19,55,74⟩, ⟨20,68,88⟩, ⟨21,73,94⟩, ⟨22,76,98⟩, ⟨23,61,84⟩, ⟨24,42,66⟩,
      ⟨25,60,85⟩, ⟨26,49,75⟩, ⟨27,72,99⟩, ⟨28,39,67⟩, ⟨29,57,86⟩, ⟨30,63,93⟩,
      ⟨31,52,83⟩, ⟨32,58,90⟩, ⟨33,62,95⟩, ⟨34,46,80⟩, ⟨35,43,78⟩, ⟨36,41,77⟩,
      ⟨37,45,82⟩],[],[⟨69,70⟩]⟩
  | 32 => ⟨[⟨6,48,54⟩, ⟨8,42,50⟩, ⟨9,87,96⟩, ⟨10,43,53⟩, ⟨11,75,86⟩, ⟨12,39,51⟩,
      ⟨13,82,95⟩, ⟨14,66,80⟩, ⟨15,64,79⟩, ⟨16,41,57⟩, ⟨17,45,62⟩, ⟨18,63,81⟩,
      ⟨19,49,68⟩, ⟨20,83,103⟩, ⟨21,44,65⟩, ⟨22,69,91⟩, ⟨23,70,93⟩, ⟨24,60,84⟩,
      ⟨25,72,97⟩, ⟨26,73,99⟩, ⟨27,61,88⟩, ⟨28,74,102⟩, ⟨29,56,85⟩, ⟨30,47,77⟩,
      ⟨31,58,89⟩, ⟨32,46,78⟩, ⟨33,71,104⟩, ⟨34,67,101⟩, ⟨35,59,94⟩, ⟨36,40,76⟩,
      ⟨37,55,92⟩, ⟨38,52,90⟩],[],[⟨98,100⟩]⟩
  | 34 => ⟨[⟨6,104,110⟩, ⟨8,101,109⟩, ⟨9,91,100⟩, ⟨10,97,107⟩, ⟨11,51,62⟩, ⟨12,53,65⟩,
      ⟨13,90,103⟩, ⟨14,88,102⟩, ⟨15,43,58⟩, ⟨16,66,82⟩, ⟨17,79,96⟩, ⟨18,77,95⟩,
      ⟨19,55,74⟩, ⟨20,85,105⟩, ⟨21,50,71⟩, ⟨22,59,81⟩, ⟨23,41,64⟩, ⟨24,63,87⟩,
      ⟨25,67,92⟩, ⟨26,68,94⟩, ⟨27,49,76⟩, ⟨28,70,98⟩, ⟨29,44,73⟩, ⟨30,45,75⟩,
      ⟨31,52,83⟩, ⟨32,48,80⟩, ⟨33,60,93⟩, ⟨34,72,106⟩, ⟨35,54,89⟩, ⟨36,42,78⟩,
      ⟨37,47,84⟩, ⟨38,61,99⟩, ⟨39,69,108⟩, ⟨40,46,86⟩],[],[⟨56,57⟩]⟩
  | 35 => ⟨[⟨6,56,62⟩, ⟨8,44,52⟩, ⟨9,102,111⟩, ⟨10,84,94⟩, ⟨11,97,108⟩, ⟨12,101,113⟩,
      ⟨13,93,106⟩, ⟨14,91,105⟩, ⟨15,88,103⟩, ⟨16,64,80⟩, ⟨17,50,67⟩, ⟨18,55,73⟩,
      ⟨19,47,66⟩, ⟨20,49,69⟩, ⟨21,57,78⟩, ⟨22,77,99⟩, ⟨23,53,76⟩, ⟨24,83,107⟩,
      ⟨25,87,112⟩, ⟨26,42,68⟩, ⟨27,45,72⟩, ⟨28,82,110⟩, ⟨29,61,90⟩, ⟨30,59,89⟩,
      ⟨31,65,96⟩, ⟨32,60,92⟩, ⟨33,71,104⟩, ⟨34,51,85⟩, ⟨35,46,81⟩, ⟨36,43,79⟩,
      ⟨37,63,100⟩, ⟨38,48,86⟩, ⟨39,70,109⟩, ⟨40,58,98⟩, ⟨41,54,95⟩],[],[⟨74,75⟩]⟩
  | 36 => ⟨[⟨6,110,116⟩, ⟨8,107,115⟩, ⟨9,44,53⟩, ⟨10,101,111⟩, ⟨11,50,61⟩, ⟨12,94,106⟩,
      ⟨13,60,73⟩, ⟨14,78,92⟩, ⟨15,83,98⟩, ⟨16,75,91⟩, ⟨17,86,103⟩, ⟨18,84,102⟩,
      ⟨19,51,70⟩, ⟨20,46,66⟩, ⟨21,43,64⟩, ⟨22,59,81⟩, ⟨23,45,68⟩, ⟨24,76,100⟩,
      ⟨25,87,112⟩, ⟨26,79,105⟩, ⟨27,47,74⟩, ⟨28,71,99⟩, ⟨29,85,114⟩, ⟨30,58,88⟩,
      ⟨31,49,80⟩, ⟨32,72,104⟩, ⟨33,57,90⟩, ⟨34,48,82⟩, ⟨35,62,97⟩, ⟨36,77,113⟩,
      ⟨37,52,89⟩, ⟨38,55,93⟩, ⟨39,69,108⟩, ⟨40,56,96⟩, ⟨41,54,95⟩, ⟨42,67,109⟩],[],[⟨63,65⟩]⟩
  | 38 => ⟨[⟨6,63,69⟩, ⟨8,100,108⟩, ⟨9,111,120⟩, ⟨10,109,119⟩, ⟨11,107,118⟩, ⟨12,105,117⟩,
      ⟨13,102,115⟩, ⟨14,54,68⟩, ⟨15,97,112⟩, ⟨16,94,110⟩, ⟨17,62,79⟩, ⟨18,88,106⟩,
      ⟨19,55,74⟩, ⟨20,56,76⟩, ⟨21,92,113⟩, ⟨22,60,82⟩, ⟨23,93,116⟩, ⟨24,66,90⟩,
      ⟨25,52,77⟩, ⟨26,45,71⟩, ⟨27,58,85⟩, ⟨28,86,114⟩, ⟨29,46,75⟩, ⟨30,53,83⟩,
      ⟨31,67,98⟩, ⟨32,49,81⟩, ⟨33,51,84⟩, ⟨34,70,104⟩, ⟨35,64,99⟩, ⟨36,65,101⟩,
      ⟨37,59,96⟩, ⟨38,57,95⟩, ⟨39,50,89⟩, ⟨40,47,87⟩, ⟨41,80,121⟩, ⟨42,61,103⟩,
      ⟨43,48,91⟩, ⟨44,78,122⟩],[],[⟨72,73⟩]⟩
  | 39 => ⟨[⟨6,60,66⟩, ⟨8,116,124⟩, ⟨9,114,123⟩, ⟨10,112,122⟩, ⟨11,61,72⟩, ⟨12,108,120⟩,
      ⟨13,63,76⟩, ⟨14,97,111⟩, ⟨15,100,115⟩, ⟨16,94,110⟩, ⟨17,53,70⟩, ⟨18,80,98⟩,
      ⟨19,49,68⟩, ⟨20,57,77⟩, ⟨21,83,104⟩, ⟨22,99,121⟩, ⟨23,69,92⟩, ⟨24,64,88⟩,
      ⟨25,46,71⟩, ⟨26,48,74⟩, ⟨27,55,82⟩, ⟨28,85,113⟩, ⟨29,73,102⟩, ⟨30,87,117⟩,
      ⟨31,62,93⟩, ⟨32,54,86⟩, ⟨33,51,84⟩, ⟨34,75,109⟩, ⟨35,56,91⟩, ⟨36,65,101⟩,
      ⟨37,59,96⟩, ⟨38,67,105⟩, ⟨39,79,118⟩, ⟨40,50,90⟩, ⟨41,78,119⟩, ⟨42,47,89⟩,
      ⟨43,52,95⟩, ⟨44,81,125⟩, ⟨45,58,103⟩],[],[⟨106,107⟩]⟩
  | 40 => ⟨[⟨6,70,76⟩, ⟨8,103,111⟩, ⟨9,112,121⟩, ⟨10,67,77⟩, ⟨11,58,69⟩, ⟨12,107,119⟩,
      ⟨13,105,118⟩, ⟨14,106,120⟩, ⟨15,108,123⟩, ⟨16,100,116⟩, ⟨17,56,73⟩, ⟨18,96,114⟩,
      ⟨19,75,94⟩, ⟨20,89,109⟩, ⟨21,47,68⟩, ⟨22,63,85⟩, ⟨23,51,74⟩, ⟨24,48,72⟩,
      ⟨25,54,79⟩, ⟨26,65,91⟩, ⟨27,95,122⟩, ⟨28,50,78⟩, ⟨29,86,115⟩, ⟨30,62,92⟩,
      ⟨31,71,102⟩, ⟨32,49,81⟩, ⟨33,80,113⟩, ⟨34,90,124⟩, ⟨35,82,117⟩, ⟨36,61,97⟩,
      ⟨37,88,125⟩, ⟨38,66,104⟩, ⟨39,60,99⟩, ⟨40,87,127⟩, ⟨41,52,93⟩, ⟨42,59,101⟩,
      ⟨43,83,126⟩, ⟨44,84,128⟩, ⟨45,53,98⟩, ⟨46,64,110⟩],[],[⟨55,57⟩]⟩
  | 42 => ⟨[⟨6,74,80⟩, ⟨8,119,127⟩, ⟨9,55,64⟩, ⟨10,123,133⟩, ⟨11,120,131⟩, ⟨12,88,100⟩,
      ⟨13,117,130⟩, ⟨14,112,126⟩, ⟨15,109,124⟩, ⟨16,106,122⟩, ⟨17,84,101⟩, ⟨18,53,71⟩,
      ⟨19,58,77⟩, ⟨20,95,115⟩, ⟨21,52,73⟩, ⟨22,69,91⟩, ⟨23,63,86⟩, ⟨24,65,89⟩,
      ⟨25,107,132⟩, ⟨26,103,129⟩, ⟨27,70,97⟩, ⟨28,85,113⟩, ⟨29,105,134⟩, ⟨30,51,81⟩,
      ⟨31,61,92⟩, ⟨32,82,114⟩, ⟨33,57,90⟩, ⟨34,76,110⟩, ⟨35,83,118⟩, ⟨36,60,96⟩,
      ⟨37,79,116⟩, ⟨38,56,94⟩, ⟨39,72,111⟩, ⟨40,68,108⟩, ⟨41,87,128⟩, ⟨42,62,104⟩,
      ⟨43,59,102⟩, ⟨44,49,93⟩, ⟨45,54,99⟩, ⟨46,75,121⟩, ⟨47,78,125⟩, ⟨48,50,98⟩],[],[⟨66,67⟩]⟩
  | 43 => ⟨[⟨6,116,122⟩, ⟨8,69,77⟩, ⟨9,120,129⟩, ⟨10,70,80⟩, ⟨11,124,135⟩, ⟨12,109,121⟩,
      ⟨13,119,132⟩, ⟨14,114,128⟩, ⟨15,118,133⟩, ⟨16,110,126⟩, ⟨17,117,134⟩, ⟨18,90,108⟩,
      ⟨19,112,131⟩, ⟨20,91,111⟩, ⟨21,54,75⟩, ⟨22,63,85⟩, ⟨23,66,89⟩, ⟨24,71,95⟩,
      ⟨25,58,83⟩, ⟨26,76,102⟩, ⟨27,55,82⟩, ⟨28,50,78⟩, ⟨29,64,93⟩, ⟨30,100,130⟩,
      ⟨31,84,115⟩, ⟨32,81,113⟩, ⟨33,65,98⟩, ⟨34,60,94⟩, ⟨35,51,86⟩, ⟨36,52,88⟩,
      ⟨37,68,105⟩, ⟨38,59,97⟩, ⟨39,67,106⟩, ⟨40,87,127⟩, ⟨41,96,137⟩, ⟨42,57,99⟩,
      ⟨43,61,104⟩, ⟨44,92,136⟩, ⟨45,62,107⟩, ⟨46,79,125⟩, ⟨47,56,103⟩, ⟨48,53,101⟩,
      ⟨49,74,123⟩],[],[⟨72,73⟩]⟩
  | 44 => ⟨[⟨6,66,72⟩, ⟨8,56,64⟩, ⟨9,129,138⟩, ⟨10,53,63⟩, ⟨11,68,79⟩, ⟨12,123,135⟩,
      ⟨13,84,97⟩, ⟨14,98,112⟩, ⟨15,118,133⟩, ⟨16,57,73⟩, ⟨17,59,76⟩, ⟨18,106,124⟩,
      ⟨19,103,122⟩, ⟨20,101,121⟩, ⟨21,110,131⟩, ⟨22,95,117⟩, ⟨23,113,136⟩, ⟨24,116,140⟩,
      ⟨25,109,134⟩, ⟨26,74,100⟩, ⟨27,51,78⟩, ⟨28,52,80⟩, ⟨29,82,111⟩, ⟨30,60,90⟩,
      ⟨31,58,89⟩, ⟨32,83,115⟩, ⟨33,87,120⟩, ⟨34,91,125⟩, ⟨35,69,104⟩, ⟨36,92,128⟩,
      ⟨37,65,102⟩, ⟨38,61,99⟩, ⟨39,88,127⟩, ⟨40,86,126⟩, ⟨41,67,108⟩, ⟨42,54,96⟩,
      ⟨43,94,137⟩, ⟨44,70,114⟩, ⟨45,62,107⟩, ⟨46,93,139⟩, ⟨47,85,132⟩, ⟨48,71,119⟩,
      ⟨49,81,130⟩, ⟨50,55,105⟩],[],[⟨75,77⟩]⟩
  | 46 => ⟨[⟨6,64,70⟩, ⟨8,127,135⟩, ⟨9,122,131⟩, ⟨10,134,144⟩, ⟨11,79,90⟩, ⟨12,54,66⟩,
      ⟨13,63,76⟩, ⟨14,83,97⟩, ⟨15,58,73⟩, ⟨16,126,142⟩, ⟨17,124,141⟩, ⟨18,53,71⟩,
      ⟨19,59,78⟩, ⟨20,100,120⟩, ⟨21,112,133⟩, ⟨22,69,91⟩, ⟨23,84,107⟩, ⟨24,57,81⟩,
      ⟨25,77,102⟩, ⟨26,104,130⟩, ⟨27,65,92⟩, ⟨28,110,138⟩, ⟨29,86,115⟩, ⟨30,55,85⟩,
      ⟨31,98,129⟩, ⟨32,93,125⟩, ⟨33,99,132⟩, ⟨34,106,140⟩, ⟨35,108,143⟩, ⟨36,80,116⟩,
      ⟨37,74,111⟩, ⟨38,67,105⟩, ⟨39,82,121⟩, ⟨40,56,96⟩, ⟨41,87,128⟩, ⟨42,94,136⟩,
      ⟨43,60,103⟩, ⟨44,101,145⟩, ⟨45,72,117⟩, ⟨46,68,114⟩, ⟨47,62,109⟩, ⟨48,75,123⟩,
      ⟨49,88,137⟩, ⟨50,89,139⟩, ⟨51,95,146⟩, ⟨52,61,113⟩],[],[⟨118,119⟩]⟩
  | 47 => ⟨[⟨6,68,74⟩, ⟨8,99,107⟩, ⟨9,113,122⟩, ⟨10,88,98⟩, ⟨11,134,145⟩, ⟨12,132,144⟩,
      ⟨13,129,142⟩, ⟨14,127,141⟩, ⟨15,124,139⟩, ⟨16,121,137⟩, ⟨17,61,78⟩, ⟨18,130,148⟩,
      ⟨19,112,131⟩, ⟨20,82,102⟩, ⟨21,73,94⟩, ⟨22,67,89⟩, ⟨23,105,128⟩, ⟨24,62,86⟩,
      ⟨25,111,136⟩, ⟨26,65,91⟩, ⟨27,77,104⟩, ⟨28,55,83⟩, ⟨29,118,147⟩, ⟨30,103,133⟩,
      ⟨31,54,85⟩, ⟨32,84,116⟩, ⟨33,59,92⟩, ⟨34,56,90⟩, ⟨35,100,135⟩, ⟨36,57,93⟩,
      ⟨37,106,143⟩, ⟨38,70,108⟩, ⟨39,71,110⟩, ⟨40,79,119⟩, ⟨41,60,101⟩, ⟨42,72,114⟩,
      ⟨43,95,138⟩, ⟨44,81,125⟩, ⟨45,75,120⟩, ⟨46,80,126⟩, ⟨47,76,123⟩, ⟨48,69,117⟩,
      ⟨49,66,115⟩, ⟨50,96,146⟩, ⟨51,58,109⟩, ⟨52,97,149⟩, ⟨53,87,140⟩],[],[⟨63,64⟩]⟩
  | 48 => ⟨[⟨6,74,80⟩, ⟨8,73,81⟩, ⟨9,125,134⟩, ⟨10,139,149⟩, ⟨11,137,148⟩, ⟨12,135,147⟩,
      ⟨13,132,145⟩, ⟨14,130,144⟩, ⟨15,127,142⟩, ⟨16,124,140⟩, ⟨17,121,138⟩, ⟨18,118,136⟩,
      ⟨19,85,104⟩, ⟨20,103,123⟩, ⟨21,79,100⟩, ⟨22,90,112⟩, ⟨23,86,109⟩, ⟨24,102,126⟩,
      ⟨25,64,89⟩, ⟨26,56,82⟩, ⟨27,57,84⟩, ⟨28,55,83⟩, ⟨29,58,87⟩, ⟨30,113,143⟩,
      ⟨31,97,128⟩, ⟨32,60,92⟩, ⟨33,75,108⟩, ⟨34,62,96⟩, ⟨35,94,129⟩, ⟨36,63,99⟩,
      ⟨37,78,115⟩, ⟨38,72,110⟩, ⟨39,67,106⟩, ⟨40,91,131⟩, ⟨41,76,117⟩, ⟨42,59,101⟩,
      ⟨43,77,120⟩, ⟨44,107,151⟩, ⟨45,88,133⟩, ⟨46,65,111⟩, ⟨47,105,152⟩, ⟨48,93,141⟩,
      ⟨49,70,119⟩, ⟨50,66,116⟩, ⟨51,95,146⟩, ⟨52,98,150⟩, ⟨53,61,114⟩, ⟨54,68,122⟩],[],[⟨69,71⟩]⟩
  | 50 => ⟨[⟨6,76,82⟩, ⟨8,67,75⟩, ⟨9,65,74⟩, ⟨10,147,157⟩, ⟨11,68,79⟩, ⟨12,71,83⟩,
      ⟨13,145,158⟩, ⟨14,118,132⟩, ⟨15,108,123⟩, ⟨16,109,125⟩, ⟨17,110,127⟩, ⟨18,136,154⟩,
      ⟨19,124,143⟩, ⟨20,133,153⟩, ⟨21,73,94⟩, ⟨22,128,150⟩, ⟨23,126,149⟩, ⟨24,66,90⟩,
      ⟨25,87,112⟩, ⟨26,120,146⟩, ⟨27,64,91⟩, ⟨28,60,88⟩, ⟨29,86,115⟩, ⟨30,70,100⟩,
      ⟨31,61,92⟩, ⟨32,97,129⟩, ⟨33,122,155⟩, ⟨34,117,151⟩, ⟨35,121,156⟩, ⟨36,101,137⟩,
      ⟨37,102,139⟩, ⟨38,104,142⟩, ⟨39,77,116⟩, ⟨40,95,135⟩, ⟨41,103,144⟩, ⟨42,96,138⟩,
      ⟨43,98,141⟩, ⟨44,63,107⟩, ⟨45,69,114⟩, ⟨46,59,105⟩, ⟨47,72,119⟩, ⟨48,58,106⟩,
      ⟨49,62,111⟩, ⟨50,81,131⟩, ⟨51,89,140⟩, ⟨52,78,130⟩, ⟨53,99,152⟩, ⟨54,80,134⟩,
      ⟨55,93,148⟩, ⟨56,57,113⟩],[],[⟨84,85⟩]⟩
  | 51 => ⟨[⟨6,142,148⟩, ⟨8,85,93⟩, ⟨9,82,91⟩, ⟨10,124,134⟩, ⟨11,59,70⟩, ⟨12,77,89⟩,
      ⟨13,63,76⟩, ⟨14,67,81⟩, ⟨15,95,110⟩, ⟨16,133,149⟩, ⟨17,136,153⟩, ⟨18,79,97⟩,
      ⟨19,135,154⟩, ⟨20,119,139⟩, ⟨21,137,158⟩, ⟨22,129,151⟩, ⟨23,127,150⟩, ⟨24,78,102⟩,
      ⟨25,69,94⟩, ⟨26,60,86⟩, ⟨27,90,117⟩, ⟨28,113,141⟩, ⟨29,118,147⟩, ⟨30,101,131⟩,
      ⟨31,74,105⟩, ⟨32,123,155⟩, ⟨33,107,140⟩, ⟨34,122,156⟩, ⟨35,64,99⟩, ⟨36,68,104⟩,
      ⟨37,109,146⟩, ⟨38,58,96⟩, ⟨39,61,100⟩, ⟨40,66,106⟩, ⟨41,84,125⟩, ⟨42,73,115⟩,
      ⟨43,83,126⟩, ⟨44,72,116⟩, ⟨45,87,132⟩, ⟨46,111,157⟩, ⟨47,112,159⟩, ⟨48,80,128⟩,
      ⟨49,71,120⟩, ⟨50,88,138⟩, ⟨51,92,143⟩, ⟨52,62,114⟩, ⟨53,108,161⟩, ⟨54,98,152⟩,
      ⟨55,75,130⟩, ⟨56,65,121⟩, ⟨57,103,160⟩],[],[⟨144,145⟩]⟩
  | 52 => ⟨[⟨6,96,102⟩, ⟨8,70,78⟩, ⟨9,65,74⟩, ⟨10,139,149⟩, ⟨11,143,154⟩, ⟨12,61,73⟩,
      ⟨13,137,150⟩, ⟨14,130,144⟩, ⟨15,141,156⟩, ⟨16,101,117⟩, ⟨17,146,163⟩, ⟨18,68,86⟩,
      ⟨19,66,85⟩, ⟨20,95,115⟩, ⟨21,72,93⟩, ⟨22,131,153⟩, ⟨23,100,123⟩, ⟨24,83,107⟩,
      ⟨25,64,89⟩, ⟨26,125,151⟩, ⟨27,97,124⟩, ⟨28,59,87⟩, ⟨29,113,142⟩, ⟨30,60,90⟩,
      ⟨31,79,110⟩, ⟨32,94,126⟩, ⟨33,103,136⟩, ⟨34,127,161⟩, ⟨35,98,133⟩, ⟨36,104,140⟩,
      ⟨37,71,108⟩, ⟨38,119,157⟩, ⟨39,121,160⟩, ⟨40,118,158⟩, ⟨41,111,152⟩, ⟨42,120,162⟩,
      ⟨43,116,159⟩, ⟨44,62,106⟩, ⟨45,69,114⟩, ⟨46,63,109⟩, ⟨47,88,135⟩, ⟨48,84,132⟩,
      ⟨49,99,148⟩, ⟨50,105,155⟩, ⟨51,77,128⟩, ⟨52,112,164⟩, ⟨53,92,145⟩, ⟨54,75,129⟩,
      ⟨55,67,122⟩, ⟨56,91,147⟩, ⟨57,81,138⟩, ⟨58,76,134⟩],[],[⟨80,82⟩]⟩
  | 54 => ⟨[⟨6,86,92⟩, ⟨8,68,76⟩, ⟨9,88,97⟩, ⟨10,63,73⟩, ⟨11,142,153⟩, ⟨12,77,89⟩,
      ⟨13,87,100⟩, ⟨14,91,105⟩, ⟨15,78,93⟩, ⟨16,94,110⟩, ⟨17,85,102⟩, ⟨18,150,168⟩,
      ⟨19,145,164⟩, ⟨20,138,158⟩, ⟨21,148,169⟩, ⟨22,140,162⟩, ⟨23,123,146⟩, ⟨24,83,107⟩,
      ⟨25,109,134⟩, ⟨26,70,96⟩, ⟨27,143,170⟩, ⟨28,129,157⟩, ⟨29,137,166⟩, ⟨30,135,165⟩,
      ⟨31,136,167⟩, ⟨32,122,154⟩, ⟨33,108,141⟩, ⟨34,117,151⟩, ⟨35,95,130⟩, ⟨36,84,120⟩,
      ⟨37,75,112⟩, ⟨38,125,163⟩, ⟨39,72,111⟩, ⟨40,119,159⟩, ⟨41,106,147⟩, ⟨42,62,104⟩,
      ⟨43,90,133⟩, ⟨44,71,115⟩, ⟨45,99,144⟩, ⟨46,82,128⟩, ⟨47,67,114⟩, ⟨48,113,161⟩,
      ⟨49,103,152⟩, ⟨50,81,131⟩, ⟨51,98,149⟩, ⟨52,80,132⟩, ⟨53,74,127⟩, ⟨54,64,118⟩,
      ⟨55,61,116⟩, ⟨56,65,121⟩, ⟨57,69,126⟩, ⟨58,66,124⟩, ⟨59,101,160⟩, ⟨60,79,139⟩],[],[⟨155,156⟩]⟩
  | 55 => ⟨[⟨6,79,85⟩, ⟨8,65,73⟩, ⟨9,63,72⟩, ⟨10,135,145⟩, ⟨11,142,153⟩, ⟨12,160,172⟩,
      ⟨13,157,170⟩, ⟨14,70,84⟩, ⟨15,158,173⟩, ⟨16,155,171⟩, ⟨17,124,141⟩, ⟨18,97,115⟩,
      ⟨19,69,88⟩, ⟨20,80,100⟩, ⟨21,77,98⟩, ⟨22,71,93⟩, ⟨23,106,129⟩, ⟨24,130,154⟩,
      ⟨25,91,116⟩, ⟨26,139,165⟩, ⟨27,90,117⟩, ⟨28,118,146⟩, ⟨29,114,143⟩, ⟨30,121,151⟩,
      ⟨31,89,120⟩, ⟨32,127,159⟩, ⟨33,78,111⟩, ⟨34,133,167⟩, ⟨35,126,161⟩, ⟨36,68,104⟩,
      ⟨37,76,113⟩, ⟨38,64,102⟩, ⟨39,99,138⟩, ⟨40,96,136⟩, ⟨41,128,169⟩, ⟨42,66,108⟩,
      ⟨43,101,144⟩, ⟨44,105,149⟩, ⟨45,62,107⟩, ⟨46,86,132⟩, ⟨47,119,166⟩, ⟨48,75,123⟩,
      ⟨49,82,131⟩, ⟨50,87,137⟩, ⟨51,74,125⟩, ⟨52,112,164⟩, ⟨53,81,134⟩, ⟨54,109,163⟩,
      ⟨55,67,122⟩, ⟨56,94,150⟩, ⟨57,83,140⟩, ⟨58,110,168⟩, ⟨59,103,162⟩, ⟨60,92,152⟩,
      ⟨61,95,156⟩],[],[⟨147,148⟩]⟩
  | 56 => ⟨[⟨6,159,165⟩, ⟨8,161,169⟩, ⟨9,88,97⟩, ⟨10,68,78⟩, ⟨11,156,167⟩, ⟨12,92,104⟩,
      ⟨13,140,153⟩, ⟨14,129,143⟩, ⟨15,139,154⟩, ⟨16,148,164⟩, ⟨17,158,175⟩, ⟨18,87,105⟩,
      ⟨19,70,89⟩, ⟨20,63,83⟩, ⟨21,134,155⟩, ⟨22,73,95⟩, ⟨23,145,168⟩, ⟨24,128,152⟩,
      ⟨25,77,102⟩, ⟨26,64,90⟩, ⟨27,149,176⟩, ⟨28,144,172⟩, ⟨29,69,98⟩, ⟨30,96,126⟩,
      ⟨31,86,117⟩, ⟨32,67,99⟩, ⟨33,80,113⟩, ⟨34,107,141⟩, ⟨35,81,116⟩, ⟨36,115,151⟩,
      ⟨37,85,122⟩, ⟨38,100,138⟩, ⟨39,103,142⟩, ⟨40,106,146⟩, ⟨41,79,120⟩, ⟨42,118,160⟩,
      ⟨43,130,173⟩, ⟨44,91,135⟩, ⟨45,65,110⟩, ⟨46,124,170⟩, ⟨47,76,123⟩, ⟨48,114,162⟩,
      ⟨49,82,131⟩, ⟨50,121,171⟩, ⟨51,112,163⟩, ⟨52,84,136⟩, ⟨53,94,147⟩, ⟨54,71,125⟩,
      ⟨55,119,174⟩, ⟨56,101,157⟩, ⟨57,93,150⟩, ⟨58,108,166⟩, ⟨59,74,133⟩, ⟨60,72,132⟩,
      ⟨61,66,127⟩, ⟨62,75,137⟩],[],[⟨109,111⟩]⟩
  | 58 => ⟨[⟨6,78,84⟩, ⟨8,174,182⟩, ⟨9,83,92⟩, ⟨10,69,79⟩, ⟨11,86,97⟩, ⟨12,106,118⟩,
      ⟨13,113,126⟩, ⟨14,68,82⟩, ⟨15,72,87⟩, ⟨16,156,172⟩, ⟨17,151,168⟩, ⟨18,112,130⟩,
      ⟨19,145,164⟩, ⟨20,155,175⟩, ⟨21,140,161⟩, ⟨22,149,171⟩, ⟨23,135,158⟩, ⟨24,80,104⟩,
      ⟨25,141,166⟩, ⟨26,143,169⟩, ⟨27,90,117⟩, ⟨28,110,138⟩, ⟨29,91,120⟩, ⟨30,150,180⟩,
      ⟨31,71,102⟩, ⟨32,77,109⟩, ⟨33,144,177⟩, ⟨34,65,99⟩, ⟨35,124,159⟩, ⟨36,85,121⟩,
      ⟨37,142,179⟩, ⟨38,70,108⟩, ⟨39,137,176⟩, ⟨40,96,136⟩, ⟨41,129,170⟩, ⟨42,81,123⟩,
      ⟨43,88,131⟩, ⟨44,95,139⟩, ⟨45,89,134⟩, ⟨46,76,122⟩, ⟨47,101,148⟩, ⟨48,133,181⟩,
      ⟨49,103,152⟩, ⟨50,115,165⟩, ⟨51,74,125⟩, ⟨52,75,127⟩, ⟨53,66,119⟩, ⟨54,100,154⟩,
      ⟨55,107,162⟩, ⟨56,111,167⟩, ⟨57,116,173⟩, ⟨58,105,163⟩, ⟨59,73,132⟩, ⟨60,93,153⟩,
      ⟨61,67,128⟩, ⟨62,98,160⟩, ⟨63,94,157⟩, ⟨64,114,178⟩],[],[⟨146,147⟩]⟩
  | 59 => ⟨[⟨6,172,178⟩, ⟨8,73,81⟩, ⟨9,176,185⟩, ⟨10,112,122⟩, ⟨11,159,170⟩, ⟨12,77,89⟩,
      ⟨13,167,180⟩, ⟨14,102,116⟩, ⟨15,86,101⟩, ⟨16,157,173⟩, ⟨17,154,171⟩, ⟨18,151,169⟩,
      ⟨19,145,164⟩, ⟨20,90,110⟩, ⟨21,107,128⟩, ⟨22,125,147⟩, ⟨23,83,106⟩, ⟨24,155,179⟩,
      ⟨25,133,158⟩, ⟨26,88,114⟩, ⟨27,150,177⟩, ⟨28,75,103⟩, ⟨29,76,105⟩, ⟨30,68,98⟩,
      ⟨31,153,184⟩, ⟨32,99,131⟩, ⟨33,113,146⟩, ⟨34,66,100⟩, ⟨35,130,165⟩, ⟨36,72,108⟩,
      ⟨37,126,163⟩, ⟨38,143,181⟩, ⟨39,144,183⟩, ⟨40,121,161⟩, ⟨41,111,152⟩, ⟨42,118,160⟩,
      ⟨43,132,175⟩, ⟨44,104,148⟩, ⟨45,123,168⟩, ⟨46,96,142⟩, ⟨47,70,117⟩, ⟨48,87,135⟩,
      ⟨49,80,129⟩, ⟨50,91,141⟩, ⟨51,69,120⟩, ⟨52,82,134⟩, ⟨53,71,124⟩, ⟨54,84,138⟩,
      ⟨55,85,140⟩, ⟨56,93,149⟩, ⟨57,109,166⟩, ⟨58,79,137⟩, ⟨59,115,174⟩, ⟨60,67,127⟩,
      ⟨61,78,139⟩, ⟨62,74,136⟩, ⟨63,119,182⟩, ⟨64,92,156⟩, ⟨65,97,162⟩],[],[⟨94,95⟩]⟩
  | 60 => ⟨[⟨6,81,87⟩, ⟨8,103,111⟩, ⟨9,75,84⟩, ⟨10,162,172⟩, ⟨11,91,102⟩, ⟨12,171,183⟩,
      ⟨13,157,170⟩, ⟨14,90,104⟩, ⟨15,163,178⟩, ⟨16,164,180⟩, ⟨17,92,109⟩, ⟨18,94,112⟩,
      ⟨19,96,115⟩, ⟨20,149,169⟩, ⟨21,146,167⟩, ⟨22,143,165⟩, ⟨23,159,182⟩, ⟨24,77,101⟩,
      ⟨25,151,176⟩, ⟨26,153,179⟩, ⟨27,158,185⟩, ⟨28,128,156⟩, ⟨29,137,166⟩, ⟨30,88,118⟩,
      ⟨31,76,107⟩, ⟨32,123,155⟩, ⟨33,93,126⟩, ⟨34,108,142⟩, ⟨35,86,121⟩, ⟨36,124,160⟩,
      ⟨37,68,105⟩, ⟨38,82,120⟩, ⟨39,113,152⟩, ⟨40,79,119⟩, ⟨41,132,173⟩, ⟨42,133,175⟩,
      ⟨43,71,114⟩, ⟨44,144,188⟩, ⟨45,95,140⟩, ⟨46,70,116⟩, ⟨47,89,136⟩, ⟨48,99,147⟩,
      ⟨49,78,127⟩, ⟨50,98,148⟩, ⟨51,110,161⟩, ⟨52,125,177⟩, ⟨53,97,150⟩, ⟨54,100,154⟩,
      ⟨55,83,138⟩, ⟨56,74,130⟩, ⟨57,117,174⟩, ⟨58,129,187⟩, ⟨59,122,181⟩, ⟨60,85,145⟩,
      ⟨61,80,141⟩, ⟨62,106,168⟩, ⟨63,72,135⟩, ⟨64,67,131⟩, ⟨65,69,134⟩, ⟨66,73,139⟩],[],[⟨184,186⟩]⟩
  | 62 => ⟨[⟨6,89,95⟩, ⟨8,179,187⟩, ⟨9,156,165⟩, ⟨10,183,193⟩, ⟨11,74,85⟩, ⟨12,69,81⟩,
      ⟨13,176,189⟩, ⟨14,163,177⟩, ⟨15,158,173⟩, ⟨16,166,182⟩, ⟨17,93,110⟩, ⟨18,160,178⟩,
      ⟨19,119,138⟩, ⟨20,77,97⟩, ⟨21,79,100⟩, ⟨22,76,98⟩, ⟨23,147,170⟩, ⟨24,144,168⟩,
      ⟨25,142,167⟩, ⟨26,99,125⟩, ⟨27,86,113⟩, ⟨28,122,150⟩, ⟨29,75,104⟩, ⟨30,129,159⟩,
      ⟨31,153,184⟩, ⟨32,140,172⟩, ⟨33,82,115⟩, ⟨34,112,146⟩, ⟨35,116,151⟩, ⟨36,107,143⟩,
      ⟨37,148,185⟩, ⟨38,154,192⟩, ⟨39,91,130⟩, ⟨40,87,127⟩, ⟨41,121,162⟩, ⟨42,78,120⟩,
      ⟨43,92,135⟩, ⟨44,84,128⟩, ⟨45,73,118⟩, ⟨46,88,134⟩, ⟨47,124,171⟩, ⟨48,83,131⟩,
      ⟨49,145,194⟩, ⟨50,141,191⟩, ⟨51,72,123⟩, ⟨52,103,155⟩, ⟨53,111,164⟩, ⟨54,136,190⟩,
      ⟨55,133,188⟩, ⟨56,105,161⟩, ⟨57,80,137⟩, ⟨58,94,152⟩, ⟨59,90,149⟩, ⟨60,126,186⟩,
      ⟨61,96,157⟩, ⟨62,70,132⟩, ⟨63,106,169⟩, ⟨64,117,181⟩, ⟨65,109,174⟩, ⟨66,114,180⟩,
      ⟨67,108,175⟩, ⟨68,71,139⟩],[],[⟨101,102⟩]⟩
  | 63 => ⟨[⟨6,115,121⟩, ⟨8,170,178⟩, ⟨9,73,82⟩, ⟨10,91,101⟩, ⟨11,87,98⟩, ⟨12,173,185⟩,
      ⟨13,77,90⟩, ⟨14,182,196⟩, ⟨15,175,190⟩, ⟨16,92,108⟩, ⟨17,83,100⟩, ⟨18,117,135⟩,
      ⟨19,160,179⟩, ⟨20,156,176⟩, ⟨21,78,99⟩, ⟨22,75,97⟩, ⟨23,96,119⟩, ⟨24,71,95⟩,
      ⟨25,134,159⟩, ⟨26,79,105⟩, ⟨27,89,116⟩, ⟨28,114,142⟩, ⟨29,81,110⟩, ⟨30,74,104⟩,
      ⟨31,141,172⟩, ⟨32,136,168⟩, ⟨33,162,195⟩, ⟨34,130,164⟩, ⟨35,76,111⟩, ⟨36,127,163⟩,
      ⟨37,137,174⟩, ⟨38,133,171⟩, ⟨39,70,109⟩, ⟨40,148,188⟩, ⟨41,113,154⟩, ⟨42,124,166⟩,
      ⟨43,150,193⟩, ⟨44,88,132⟩, ⟨45,122,167⟩, ⟨46,140,186⟩, ⟨47,147,194⟩, ⟨48,107,155⟩,
      ⟨49,138,187⟩, ⟨50,103,153⟩, ⟨51,106,157⟩, ⟨52,131,183⟩, ⟨53,139,192⟩, ⟨54,143,197⟩,
      ⟨55,125,180⟩, ⟨56,72,128⟩, ⟨57,112,169⟩, ⟨58,126,184⟩, ⟨59,118,177⟩, ⟨60,84,144⟩,
      ⟨61,120,181⟩, ⟨62,129,191⟩, ⟨63,102,165⟩, ⟨64,94,158⟩, ⟨65,86,151⟩, ⟨66,123,189⟩,
      ⟨67,85,152⟩, ⟨68,93,161⟩, ⟨69,80,149⟩],[],[⟨145,146⟩]⟩
  | 64 => ⟨[⟨6,90,96⟩, ⟨8,77,85⟩, ⟨9,88,97⟩, ⟨10,71,81⟩, ⟨11,83,94⟩, ⟨12,187,199⟩,
      ⟨13,102,115⟩, ⟨14,174,188⟩, ⟨15,84,99⟩, ⟨16,159,175⟩, ⟨17,176,193⟩, ⟨18,172,190⟩,
      ⟨19,89,108⟩, ⟨20,72,92⟩, ⟨21,136,157⟩, ⟨22,122,144⟩, ⟨23,87,110⟩, ⟨24,153,177⟩,
      ⟨25,117,142⟩, ⟨26,152,178⟩, ⟨27,158,185⟩, ⟨28,169,197⟩, ⟨29,162,191⟩, ⟨30,75,105⟩,
      ⟨31,119,150⟩, ⟨32,74,106⟩, ⟨33,79,112⟩, ⟨34,148,182⟩, ⟨35,120,155⟩, ⟨36,131,167⟩,
      ⟨37,133,170⟩, ⟨38,145,183⟩, ⟨39,104,143⟩, ⟨40,95,135⟩, ⟨41,139,180⟩, ⟨42,86,128⟩,
      ⟨43,73,116⟩, ⟨44,107,151⟩, ⟨45,82,127⟩, ⟨46,146,192⟩, ⟨47,93,140⟩, ⟨48,123,171⟩,
      ⟨49,111,160⟩, ⟨50,113,163⟩, ⟨51,98,149⟩, ⟨52,114,166⟩, ⟨53,147,200⟩, ⟨54,130,184⟩,
      ⟨55,124,179⟩, ⟨56,76,132⟩, ⟨57,141,198⟩, ⟨58,80,138⟩, ⟨59,78,137⟩, ⟨60,121,181⟩,
      ⟨61,103,164⟩, ⟨62,134,196⟩, ⟨63,126,189⟩, ⟨64,109,173⟩, ⟨65,100,165⟩, ⟨66,129,195⟩,
      ⟨67,101,168⟩, ⟨68,118,186⟩, ⟨69,125,194⟩, ⟨70,91,161⟩],[],[⟨154,156⟩]⟩
  | 66 => ⟨[⟨6,169,175⟩, ⟨8,198,206⟩, ⟨9,80,89⟩, ⟨10,193,203⟩, ⟨11,191,202⟩, ⟨12,180,192⟩,
      ⟨13,186,199⟩, ⟨14,111,125⟩, ⟨15,181,196⟩, ⟨16,178,194⟩, ⟨17,167,184⟩, ⟨18,110,128⟩,
      ⟨19,93,112⟩, ⟨20,82,102⟩, ⟨21,109,130⟩, ⟨22,161,183⟩, ⟨23,159,182⟩, ⟨24,150,174⟩,
      ⟨25,143,168⟩, ⟨26,146,172⟩, ⟨27,74,101⟩, ⟨28,96,124⟩, ⟨29,97,126⟩, ⟨30,141,171⟩,
      ⟨31,76,107⟩, ⟨32,156,188⟩, ⟨33,88,121⟩, ⟨34,79,113⟩, ⟨35,87,122⟩, ⟨36,81,117⟩,
      ⟨37,83,120⟩, ⟨38,85,123⟩, ⟨39,75,114⟩, ⟨40,136,176⟩, ⟨41,78,119⟩, ⟨42,135,177⟩,
      ⟨43,104,147⟩, ⟨44,151,195⟩, ⟨45,142,187⟩, ⟨46,127,173⟩, ⟨47,108,155⟩, ⟨48,92,140⟩,
      ⟨49,116,165⟩, ⟨50,154,204⟩, ⟨51,134,185⟩, ⟨52,105,157⟩, ⟨53,152,205⟩, ⟨54,106,160⟩,
      ⟨55,103,158⟩, ⟨56,133,189⟩, ⟨57,144,201⟩, ⟨58,91,149⟩, ⟨59,73,132⟩, ⟨60,77,137⟩,
      ⟨61,84,145⟩, ⟨62,86,148⟩, ⟨63,90,153⟩, ⟨64,115,179⟩, ⟨65,98,163⟩, ⟨66,100,166⟩,
      ⟨67,95,162⟩, ⟨68,129,197⟩, ⟨69,131,200⟩, ⟨70,94,164⟩, ⟨71,99,170⟩, ⟨72,118,190⟩],[],[⟨138,139⟩]⟩
  | 67 => ⟨[⟨6,96,102⟩, ⟨8,136,144⟩, ⟨9,173,182⟩, ⟨10,76,86⟩, ⟨11,180,191⟩, ⟨12,196,208⟩,
      ⟨13,159,172⟩, ⟨14,164,178⟩, ⟨15,192,207⟩, ⟨16,90,106⟩, ⟨17,187,204⟩, ⟨18,177,195⟩,
      ⟨19,157,176⟩, ⟨20,165,185⟩, ⟨21,77,98⟩, ⟨22,92,114⟩, ⟨23,85,108⟩, ⟨24,80,104⟩,
      ⟨25,78,103⟩, ⟨26,153,179⟩, ⟨27,167,194⟩, ⟨28,93,121⟩, ⟨29,91,120⟩, ⟨30,88,118⟩,
      ⟨31,81,112⟩, ⟨32,109,141⟩, ⟨33,95,128⟩, ⟨34,132,166⟩, ⟨35,119,154⟩, ⟨36,74,110⟩,
      ⟨37,137,174⟩, ⟨38,111,149⟩, ⟨39,116,155⟩, ⟨40,158,198⟩, ⟨41,127,168⟩, ⟨42,160,202⟩,
      ⟨43,83,126⟩, ⟨44,99,143⟩, ⟨45,161,206⟩, ⟨46,105,151⟩, ⟨47,101,148⟩, ⟨48,145,193⟩,
      ⟨49,150,199⟩, ⟨50,84,134⟩, ⟨51,89,140⟩, ⟨52,94,146⟩, ⟨53,156,209⟩, ⟨54,129,183⟩,
      ⟨55,107,162⟩, ⟨56,75,131⟩, ⟨57,124,181⟩, ⟨58,139,197⟩, ⟨59,79,138⟩, ⟨60,87,147⟩,
      ⟨61,123,184⟩, ⟨62,113,175⟩, ⟨63,142,205⟩, ⟨64,122,186⟩, ⟨65,125,190⟩, ⟨66,97,163⟩,
      ⟨67,133,200⟩, ⟨68,135,203⟩, ⟨69,100,169⟩, ⟨70,82,152⟩, ⟨71,130,201⟩, ⟨72,117,189⟩,
      ⟨73,115,188⟩],[],[⟨170,171⟩]⟩
  | 68 => ⟨[⟨6,124,130⟩, ⟨8,95,103⟩, ⟨9,83,92⟩, ⟨10,99,109⟩, ⟨11,193,204⟩, ⟨12,81,93⟩,
      ⟨13,189,202⟩, ⟨14,98,112⟩, ⟨15,107,122⟩, ⟨16,153,169⟩, ⟨17,173,190⟩, ⟨18,96,114⟩,
      ⟨19,167,186⟩, ⟨20,175,195⟩, ⟨21,84,105⟩, ⟨22,174,196⟩, ⟨23,88,111⟩, ⟨24,89,113⟩,
      ⟨25,157,182⟩, ⟨26,181,207⟩, ⟨27,184,211⟩, ⟨28,100,128⟩, ⟨29,183,212⟩, ⟨30,158,188⟩,
      ⟨31,178,209⟩, ⟨32,168,200⟩, ⟨33,143,176⟩, ⟨34,172,206⟩, ⟨35,97,132⟩, ⟨36,116,152⟩,
      ⟨37,171,208⟩, ⟨38,149,187⟩, ⟨39,121,160⟩, ⟨40,94,134⟩, ⟨41,86,127⟩, ⟨42,123,165⟩,
      ⟨43,118,161⟩, ⟨44,150,194⟩, ⟨45,154,199⟩, ⟨46,117,163⟩, ⟨47,151,198⟩, ⟨48,91,139⟩,
      ⟨49,115,164⟩, ⟨50,76,126⟩, ⟨51,78,129⟩, ⟨52,110,162⟩, ⟨53,144,197⟩, ⟨54,131,185⟩,
      ⟨55,104,159⟩, ⟨56,145,201⟩, ⟨57,120,177⟩, ⟨58,90,148⟩, ⟨59,77,136⟩, ⟨60,82,142⟩,
      ⟨61,79,140⟩, ⟨62,141,203⟩, ⟨63,75,138⟩, ⟨64,146,210⟩, ⟨65,101,166⟩, ⟨66,125,191⟩,
      ⟨67,80,147⟩, ⟨68,102,170⟩, ⟨69,87,156⟩, ⟨70,85,155⟩, ⟨71,108,179⟩, ⟨72,133,205⟩,
      ⟨73,119,192⟩, ⟨74,106,180⟩],[],[⟨135,137⟩]⟩
  | 70 => ⟨[⟨6,150,156⟩, ⟨8,162,170⟩, ⟨9,169,178⟩, ⟨10,182,192⟩, ⟨11,183,194⟩, ⟨12,81,93⟩,
      ⟨13,87,100⟩, ⟨14,190,204⟩, ⟨15,94,109⟩, ⟨16,117,133⟩, ⟨17,90,107⟩, ⟨18,195,213⟩,
      ⟨19,198,217⟩, ⟨20,83,103⟩, ⟨21,111,132⟩, ⟨22,145,167⟩, ⟨23,152,175⟩, ⟨24,82,106⟩,
      ⟨25,174,199⟩, ⟨26,185,211⟩, ⟨27,77,104⟩, ⟨28,188,216⟩, ⟨29,186,215⟩, ⟨30,78,108⟩,
      ⟨31,79,110⟩, ⟨32,80,112⟩, ⟨33,131,164⟩, ⟨34,125,159⟩, ⟨35,88,123⟩, ⟨36,166,202⟩,
      ⟨37,92,129⟩, ⟨38,153,191⟩, ⟨39,91,130⟩, ⟨40,149,189⟩, ⟨41,124,165⟩, ⟨42,176,218⟩,
      ⟨43,98,141⟩, ⟨44,102,146⟩, ⟨45,163,208⟩, ⟨46,168,214⟩, ⟨47,96,143⟩, ⟨48,99,147⟩,
      ⟨49,161,210⟩, ⟨50,122,172⟩, ⟨51,97,148⟩, ⟨52,154,206⟩, ⟨53,118,171⟩, ⟨54,127,181⟩,
      ⟨55,89,144⟩, ⟨56,95,151⟩, ⟨57,101,158⟩, ⟨58,135,193⟩, ⟨59,128,187⟩, ⟨60,119,179⟩,
      ⟨61,142,203⟩, ⟨62,134,196⟩, ⟨63,114,177⟩, ⟨64,120,184⟩, ⟨65,136,201⟩, ⟨66,139,205⟩,
      ⟨67,113,180⟩, ⟨68,105,173⟩, ⟨69,86,155⟩, ⟨70,137,207⟩, ⟨71,138,209⟩, ⟨72,140,212⟩,
      ⟨73,84,157⟩, ⟨74,126,200⟩, ⟨75,85,160⟩, ⟨76,121,197⟩],[],[⟨115,116⟩]⟩
  | 71 => ⟨[⟨6,104,110⟩, ⟨8,198,206⟩, ⟨9,112,121⟩, ⟨10,209,219⟩, ⟨11,106,117⟩, ⟨12,175,187⟩,
      ⟨13,201,214⟩, ⟨14,199,213⟩, ⟨15,185,200⟩, ⟨16,180,196⟩, ⟨17,190,207⟩, ⟨18,96,114⟩,
      ⟨19,197,216⟩, ⟨20,182,202⟩, ⟨21,194,215⟩, ⟨22,87,109⟩, ⟨23,85,108⟩, ⟨24,91,115⟩,
      ⟨25,195,220⟩, ⟨26,178,204⟩, ⟨27,139,166⟩, ⟨28,136,164⟩, ⟨29,163,192⟩, ⟨30,103,133⟩,
      ⟨31,94,125⟩, ⟨32,161,193⟩, ⟨33,99,132⟩, ⟨34,176,210⟩, ⟨35,127,162⟩, ⟨36,101,137⟩,
      ⟨37,111,148⟩, ⟨38,92,130⟩, ⟨39,138,177⟩, ⟨40,83,123⟩, ⟨41,88,129⟩, ⟨42,149,191⟩,
      ⟨43,124,167⟩, ⟨44,98,142⟩, ⟨45,100,145⟩, ⟨46,172,218⟩, ⟨47,156,203⟩, ⟨48,135,183⟩,
      ⟨49,159,208⟩, ⟨50,131,181⟩, ⟨51,122,173⟩, ⟨52,165,217⟩, ⟨53,102,155⟩, ⟨54,86,140⟩,
      ⟨55,116,171⟩, ⟨56,78,134⟩, ⟨57,93,150⟩, ⟨58,89,147⟩, ⟨59,153,212⟩, ⟨60,119,179⟩,
      ⟨61,107,168⟩, ⟨62,79,141⟩, ⟨63,126,189⟩, ⟨64,157,221⟩, ⟨65,146,211⟩, ⟨66,118,184⟩,
      ⟨67,84,151⟩, ⟨68,120,188⟩, ⟨69,105,174⟩, ⟨70,90,160⟩, ⟨71,81,152⟩, ⟨72,97,169⟩,
      ⟨73,113,186⟩, ⟨74,80,154⟩, ⟨75,95,170⟩, ⟨76,82,158⟩, ⟨77,128,205⟩],[],[⟨143,144⟩]⟩
  | 72 => ⟨[⟨6,108,114⟩, ⟨8,176,184⟩, ⟨9,213,222⟩, ⟨10,211,221⟩, ⟨11,90,101⟩, ⟨12,95,107⟩,
      ⟨13,104,117⟩, ⟨14,206,220⟩, ⟨15,195,210⟩, ⟨16,181,197⟩, ⟨17,201,218⟩, ⟨18,80,98⟩,
      ⟨19,185,204⟩, ⟨20,110,130⟩, ⟨21,154,175⟩, ⟨22,99,121⟩, ⟨23,116,139⟩, ⟨24,164,188⟩,
      ⟨25,169,194⟩, ⟨26,183,209⟩, ⟨27,187,214⟩, ⟨28,112,140⟩, ⟨29,86,115⟩, ⟨30,126,156⟩,
      ⟨31,151,182⟩, ⟨32,135,167⟩, ⟨33,158,191⟩, ⟨34,88,122⟩, ⟨35,189,224⟩, ⟨36,87,123⟩,
      ⟨37,166,203⟩, ⟨38,94,132⟩, ⟨39,81,120⟩, ⟨40,102,142⟩, ⟨41,157,198⟩, ⟨42,96,138⟩,
      ⟨43,93,136⟩, ⟨44,133,177⟩, ⟨45,127,172⟩, ⟨46,146,192⟩, ⟨47,118,165⟩, ⟨48,171,219⟩,
      ⟨49,163,212⟩, ⟨50,103,153⟩, ⟨51,145,196⟩, ⟨52,85,137⟩, ⟨53,170,223⟩, ⟨54,125,179⟩,
      ⟨55,161,216⟩, ⟨56,159,215⟩, ⟨57,148,205⟩, ⟨58,144,202⟩, ⟨59,82,141⟩, ⟨60,89,149⟩,
      ⟨61,129,190⟩, ⟨62,124,186⟩, ⟨63,92,155⟩, ⟨64,109,173⟩, ⟨65,143,208⟩, ⟨66,134,200⟩,
      ⟨67,83,150⟩, ⟨68,100,168⟩, ⟨69,91,160⟩, ⟨70,147,217⟩, ⟨71,128,199⟩, ⟨72,106,178⟩,
      ⟨73,79,152⟩, ⟨74,119,193⟩, ⟨75,105,180⟩, ⟨76,131,207⟩, ⟨77,97,174⟩, ⟨78,84,162⟩],[],[⟨111,113⟩]⟩
  | 74 => ⟨[⟨6,104,110⟩, ⟨8,82,90⟩, ⟨9,206,215⟩, ⟨10,197,207⟩, ⟨11,149,160⟩, ⟨12,192,204⟩,
      ⟨13,217,230⟩, ⟨14,93,107⟩, ⟨15,208,223⟩, ⟨16,152,168⟩, ⟨17,182,199⟩, ⟨18,209,227⟩,
      ⟨19,205,224⟩, ⟨20,106,126⟩, ⟨21,113,134⟩, ⟨22,102,124⟩, ⟨23,150,173⟩, ⟨24,98,122⟩,
      ⟨25,194,219⟩, ⟨26,114,140⟩, ⟨27,92,119⟩, ⟨28,174,202⟩, ⟨29,133,162⟩, ⟨30,170,200⟩,
      ⟨31,94,125⟩, ⟨32,112,144⟩, ⟨33,177,210⟩, ⟨34,191,225⟩, ⟨35,176,211⟩, ⟨36,111,147⟩,
      ⟨37,143,180⟩, ⟨38,188,226⟩, ⟨39,89,128⟩, ⟨40,155,195⟩, ⟨41,171,212⟩, ⟨42,115,157⟩,
      ⟨43,108,151⟩, ⟨44,83,127⟩, ⟨45,145,190⟩, ⟨46,86,132⟩, ⟨47,154,201⟩, ⟨48,88,136⟩,
      ⟨49,81,130⟩, ⟨50,166,216⟩, ⟨51,97,148⟩, ⟨52,87,139⟩, ⟨53,167,220⟩, ⟨54,84,138⟩,
      ⟨55,158,213⟩, ⟨56,103,159⟩, ⟨57,85,142⟩, ⟨58,95,153⟩, ⟨59,120,179⟩, ⟨60,121,181⟩,
      ⟨61,123,184⟩, ⟨62,156,218⟩, ⟨63,100,163⟩, ⟨64,165,229⟩, ⟨65,131,196⟩, ⟨66,137,203⟩,
      ⟨67,161,228⟩, ⟨68,96,164⟩, ⟨69,129,198⟩, ⟨70,105,175⟩, ⟨71,116,187⟩, ⟨72,117,189⟩,
      ⟨73,99,172⟩, ⟨74,109,183⟩, ⟨75,118,193⟩, ⟨76,146,222⟩, ⟨77,101,178⟩, ⟨78,91,169⟩,
      ⟨79,135,214⟩, ⟨80,141,221⟩],[],[⟨185,186⟩]⟩
  | 75 => ⟨[⟨6,89,95⟩, ⟨8,144,152⟩, ⟨9,222,231⟩, ⟨10,108,118⟩, ⟨11,147,158⟩, ⟨12,142,154⟩,
      ⟨13,213,226⟩, ⟨14,211,225⟩, ⟨15,166,181⟩, ⟨16,205,221⟩, ⟨17,202,219⟩, ⟨18,206,224⟩,
      ⟨19,100,119⟩, ⟨20,84,104⟩, ⟨21,191,212⟩, ⟨22,138,160⟩, ⟨23,207,230⟩, ⟨24,98,122⟩,
      ⟨25,190,215⟩, ⟨26,111,137⟩, ⟨27,196,223⟩, ⟨28,143,171⟩, ⟨29,83,112⟩, ⟨30,168,198⟩,
      ⟨31,197,228⟩, ⟨32,163,195⟩, ⟨33,124,157⟩, ⟨34,193,227⟩, ⟨35,88,123⟩, ⟨36,153,189⟩,
      ⟨37,99,136⟩, ⟨38,91,129⟩, ⟨39,94,133⟩, ⟨40,92,132⟩, ⟨41,85,126⟩, ⟨42,97,139⟩,
      ⟨43,173,216⟩, ⟨44,134,178⟩, ⟨45,188,233⟩, ⟨46,102,148⟩, ⟨47,128,175⟩, ⟨48,114,162⟩,
      ⟨49,116,165⟩, ⟨50,106,156⟩, ⟨51,169,220⟩, ⟨52,177,229⟩, ⟨53,164,217⟩, ⟨54,107,161⟩,
      ⟨55,159,214⟩, ⟨56,130,186⟩, ⟨57,93,150⟩, ⟨58,121,179⟩, ⟨59,141,200⟩, ⟨60,172,232⟩,
      ⟨61,90,151⟩, ⟨62,87,149⟩, ⟨63,145,208⟩, ⟨64,146,210⟩, ⟨65,105,170⟩, ⟨66,117,183⟩,
      ⟨67,127,194⟩, ⟨68,131,199⟩, ⟨69,113,182⟩, ⟨70,115,185⟩, ⟨71,103,174⟩, ⟨72,120,192⟩,
      ⟨73,82,155⟩, ⟨74,135,209⟩, ⟨75,109,184⟩, ⟨76,125,201⟩, ⟨77,110,187⟩, ⟨78,140,218⟩,
      ⟨79,101,180⟩, ⟨80,96,176⟩, ⟨81,86,167⟩],[],[⟨203,204⟩]⟩
  | 76 => ⟨[⟨6,84,90⟩, ⟨8,212,220⟩, ⟨9,86,95⟩, ⟨10,211,221⟩, ⟨11,128,139⟩, ⟨12,88,100⟩,
      ⟨13,151,164⟩, ⟨14,121,135⟩, ⟨15,204,219⟩, ⟨16,117,133⟩, ⟨17,200,217⟩, ⟨18,131,149⟩,
      ⟨19,91,110⟩, ⟨20,182,202⟩, ⟨21,93,114⟩, ⟨22,208,230⟩, ⟨23,209,232⟩, ⟨24,192,216⟩,
      ⟨25,210,235⟩, ⟨26,207,233⟩, ⟨27,197,224⟩, ⟨28,106,134⟩, ⟨29,112,141⟩, ⟨30,185,215⟩,
      ⟨31,92,123⟩, ⟨32,199,231⟩, ⟨33,87,120⟩, ⟨34,136,170⟩, ⟨35,102,137⟩, ⟨36,94,130⟩,
      ⟨37,168,205⟩, ⟨38,108,146⟩, ⟨39,144,183⟩, ⟨40,196,236⟩, ⟨41,126,167⟩, ⟨42,152,194⟩,
      ⟨43,132,175⟩, ⟨44,129,173⟩, ⟨45,115,160⟩, ⟨46,138,184⟩, ⟨47,187,234⟩, ⟨48,165,213⟩,
      ⟨49,107,156⟩, ⟨50,124,174⟩, ⟨51,155,206⟩, ⟨52,166,218⟩, ⟨53,97,150⟩, ⟨54,99,153⟩,
      ⟨55,143,198⟩, ⟨56,172,228⟩, ⟨57,83,140⟩, ⟨58,96,154⟩, ⟨59,142,201⟩, ⟨60,109,169⟩,
      ⟨61,125,186⟩, ⟨62,163,225⟩, ⟨63,127,190⟩, ⟨64,113,177⟩, ⟨65,157,222⟩, ⟨66,148,214⟩,
      ⟨67,159,226⟩, ⟨68,111,179⟩, ⟨69,119,188⟩, ⟨70,101,171⟩, ⟨71,158,229⟩, ⟨72,89,161⟩,
      ⟨73,103,176⟩, ⟨74,104,178⟩, ⟨75,118,193⟩, ⟨76,105,181⟩, ⟨77,85,162⟩, ⟨78,145,223⟩,
      ⟨79,116,195⟩, ⟨80,147,227⟩, ⟨81,122,203⟩, ⟨82,98,180⟩],[],[⟨189,191⟩]⟩
  | 78 => ⟨[⟨6,203,209⟩, ⟨8,105,113⟩, ⟨9,88,97⟩, ⟨10,206,216⟩, ⟨11,194,205⟩, ⟨12,125,137⟩,
      ⟨13,210,223⟩, ⟨14,207,221⟩, ⟨15,92,107⟩, ⟨16,168,184⟩, ⟨17,155,172⟩, ⟨18,120,138⟩,
      ⟨19,117,136⟩, ⟨20,212,232⟩, ⟨21,93,114⟩, ⟨22,215,237⟩, ⟨23,86,109⟩, ⟨24,195,219⟩,
      ⟨25,157,182⟩, ⟨26,196,222⟩, ⟨27,132,159⟩, ⟨28,162,190⟩, ⟨29,106,135⟩, ⟨30,101,131⟩,
      ⟨31,169,200⟩, ⟨32,199,231⟩, ⟨33,154,187⟩, ⟨34,208,242⟩, ⟨35,166,201⟩, ⟨36,115,151⟩,
      ⟨37,197,234⟩, ⟨38,110,148⟩, ⟨39,94,133⟩, ⟨40,193,233⟩, ⟨41,108,149⟩, ⟨42,87,129⟩,
      ⟨43,175,218⟩, ⟨44,90,134⟩, ⟨45,98,143⟩, ⟨46,96,142⟩, ⟨47,103,150⟩, ⟨48,99,147⟩,
      ⟨49,116,165⟩, ⟨50,167,217⟩, ⟨51,178,229⟩, ⟨52,186,238⟩, ⟨53,91,144⟩, ⟨54,102,156⟩,
      ⟨55,124,179⟩, ⟨56,183,239⟩, ⟨57,173,230⟩, ⟨58,95,153⟩, ⟨59,139,198⟩, ⟨60,176,236⟩,
      ⟨61,128,189⟩, ⟨62,126,188⟩, ⟨63,164,227⟩, ⟨64,177,241⟩, ⟨65,170,235⟩, ⟨66,160,226⟩,
      ⟨67,158,225⟩, ⟨68,146,214⟩, ⟨69,112,181⟩, ⟨70,104,174⟩, ⟨71,121,192⟩, ⟨72,119,191⟩,
      ⟨73,140,213⟩, ⟨74,111,185⟩, ⟨75,145,220⟩, ⟨76,152,228⟩, ⟨77,127,204⟩, ⟨78,85,163⟩,
      ⟨79,161,240⟩, ⟨80,100,180⟩, ⟨81,130,211⟩, ⟨82,89,171⟩, ⟨83,141,224⟩, ⟨84,118,202⟩],[],[⟨122,123⟩]⟩
  | 79 => ⟨[⟨6,118,124⟩, ⟨8,117,125⟩, ⟨9,146,155⟩, ⟨10,196,206⟩, ⟨11,222,233⟩, ⟨12,119,131⟩,
      ⟨13,228,241⟩, ⟨14,201,215⟩, ⟨15,127,142⟩, ⟨16,200,216⟩, ⟨17,219,236⟩, ⟨18,186,204⟩,
      ⟨19,188,207⟩, ⟨20,218,238⟩, ⟨21,113,134⟩, ⟨22,129,151⟩, ⟨23,144,167⟩, ⟨24,220,244⟩,
      ⟨25,128,153⟩, ⟨26,214,240⟩, ⟨27,202,229⟩, ⟨28,87,115⟩, ⟨29,195,224⟩, ⟨30,213,243⟩,
      ⟨31,163,194⟩, ⟨32,176,208⟩, ⟨33,97,130⟩, ⟨34,192,226⟩, ⟨35,154,189⟩, ⟨36,181,217⟩,
      ⟨37,161,198⟩, ⟨38,94,132⟩, ⟨39,184,223⟩, ⟨40,108,148⟩, ⟨41,111,152⟩, ⟨42,122,164⟩,
      ⟨43,95,138⟩, ⟨44,116,160⟩, ⟨45,91,136⟩, ⟨46,103,149⟩, ⟨47,96,143⟩, ⟨48,179,227⟩,
      ⟨49,109,158⟩, ⟨50,187,237⟩, ⟨51,191,242⟩, ⟨52,110,162⟩, ⟨53,177,230⟩, ⟨54,86,140⟩,
      ⟨55,92,147⟩, ⟨56,175,231⟩, ⟨57,178,235⟩, ⟨58,174,232⟩, ⟨59,126,185⟩, ⟨60,123,183⟩,
      ⟨61,150,211⟩, ⟨62,104,166⟩, ⟨63,107,170⟩, ⟨64,93,157⟩, ⟨65,100,165⟩, ⟨66,173,239⟩,
      ⟨67,101,168⟩, ⟨68,88,156⟩, ⟨69,141,210⟩, ⟨70,135,205⟩, ⟨71,98,169⟩, ⟨72,137,209⟩,
      ⟨73,99,172⟩, ⟨74,171,245⟩, ⟨75,159,234⟩, ⟨76,121,197⟩, ⟨77,105,182⟩, ⟨78,102,180⟩,
      ⟨79,133,212⟩, ⟨80,145,225⟩, ⟨81,112,193⟩, ⟨82,139,221⟩, ⟨83,120,203⟩, ⟨84,106,190⟩,
      ⟨85,114,199⟩],[],[⟨89,90⟩]⟩
  | 82 => ⟨[⟨6,245,251⟩, ⟨8,106,114⟩, ⟨9,237,246⟩, ⟨10,90,100⟩, ⟨11,105,116⟩, ⟨12,241,253⟩,
      ⟨13,235,248⟩, ⟨14,94,108⟩, ⟨15,150,165⟩, ⟨16,227,243⟩, ⟨17,225,242⟩, ⟨18,220,238⟩,
      ⟨19,202,221⟩, ⟨20,232,252⟩, ⟨21,119,140⟩, ⟨22,209,231⟩, ⟨23,102,125⟩, ⟨24,204,228⟩,
      ⟨25,95,120⟩, ⟨26,208,234⟩, ⟨27,121,148⟩, ⟨28,194,222⟩, ⟨29,118,147⟩, ⟨30,189,219⟩,
      ⟨31,153,184⟩, ⟨32,192,224⟩, ⟨33,124,157⟩, ⟨34,216,250⟩, ⟨35,143,178⟩, ⟨36,176,212⟩,
      ⟨37,169,206⟩, ⟨38,99,137⟩, ⟨39,113,152⟩, ⟨40,163,203⟩, ⟨41,103,144⟩, ⟨42,158,200⟩,
      ⟨43,155,198⟩, ⟨44,91,135⟩, ⟨45,93,138⟩, ⟨46,187,233⟩, ⟨47,132,179⟩, ⟨48,181,229⟩,
      ⟨49,166,215⟩, ⟨50,164,214⟩, ⟨51,196,247⟩, ⟨52,141,193⟩, ⟨53,146,199⟩, ⟨54,97,151⟩,
      ⟨55,142,197⟩, ⟨56,111,167⟩, ⟨57,123,180⟩, ⟨58,149,207⟩, ⟨59,171,230⟩, ⟨60,126,186⟩,
      ⟨61,183,244⟩, ⟨62,110,172⟩, ⟨63,107,170⟩, ⟨64,109,173⟩, ⟨65,130,195⟩, ⟨66,188,254⟩,
      ⟨67,101,168⟩, ⟨68,92,160⟩, ⟨69,122,191⟩, ⟨70,156,226⟩, ⟨71,104,175⟩, ⟨72,139,211⟩,
      ⟨73,112,185⟩, ⟨74,131,205⟩, ⟨75,115,190⟩, ⟨76,98,174⟩, ⟨77,159,236⟩, ⟨78,145,223⟩,
      ⟨79,161,240⟩, ⟨80,133,213⟩, ⟨81,129,210⟩, ⟨82,136,218⟩, ⟨83,134,217⟩, ⟨84,117,201⟩,
      ⟨85,154,239⟩, ⟨86,96,182⟩, ⟨87,162,249⟩, ⟨88,89,177⟩],[],[⟨127,128⟩]⟩
  | 83 => ⟨[⟨6,105,111⟩, ⟨8,227,235⟩, ⟨9,144,153⟩, ⟨10,222,232⟩, ⟨11,198,209⟩, ⟨12,117,129⟩,
      ⟨13,133,146⟩, ⟨14,123,137⟩, ⟨15,238,253⟩, ⟨16,110,126⟩, ⟨17,118,135⟩, ⟨18,239,257⟩,
      ⟨19,230,249⟩, ⟨20,99,119⟩, ⟨21,195,216⟩, ⟨22,116,138⟩, ⟨23,233,256⟩, ⟨24,107,131⟩,
      ⟨25,181,206⟩, ⟨26,122,148⟩, ⟨27,201,228⟩, ⟨28,93,121⟩, ⟨29,208,237⟩, ⟨30,128,158⟩,
      ⟨31,214,245⟩, ⟨32,127,159⟩, ⟨33,221,254⟩, ⟨34,191,225⟩, ⟨35,97,132⟩, ⟨36,179,215⟩,
      ⟨37,163,200⟩, ⟨38,210,248⟩, ⟨39,197,236⟩, ⟨40,212,252⟩, ⟨41,166,207⟩, ⟨42,142,184⟩,
      ⟨43,143,186⟩, ⟨44,199,243⟩, ⟨45,109,154⟩, ⟨46,130,176⟩, ⟨47,203,250⟩, ⟨48,114,162⟩,
      ⟨49,202,251⟩, ⟨50,155,205⟩, ⟨51,139,190⟩, ⟨52,115,167⟩, ⟨53,165,218⟩, ⟨54,175,229⟩,
      ⟨55,192,247⟩, ⟨56,101,157⟩, ⟨57,104,161⟩, ⟨58,183,241⟩, ⟨59,92,151⟩, ⟨60,182,242⟩,
      ⟨61,108,169⟩, ⟨62,98,160⟩, ⟨63,150,213⟩, ⟨64,140,204⟩, ⟨65,120,185⟩, ⟨66,112,178⟩,
      ⟨67,188,255⟩, ⟨68,100,168⟩, ⟨69,125,194⟩, ⟨70,141,211⟩, ⟨71,102,173⟩, ⟨72,124,196⟩,
      ⟨73,147,220⟩, ⟨74,113,187⟩, ⟨75,171,246⟩, ⟨76,164,240⟩, ⟨77,149,226⟩, ⟨78,94,172⟩,
      ⟨79,152,231⟩, ⟨80,90,170⟩, ⟨81,136,217⟩, ⟨82,95,177⟩, ⟨83,91,174⟩, ⟨84,96,180⟩,
      ⟨85,134,219⟩, ⟨86,103,189⟩, ⟨87,106,193⟩, ⟨88,156,244⟩, ⟨89,145,234⟩],[],[⟨223,224⟩]⟩
  | 86 => ⟨[⟨6,150,156⟩, ⟨8,240,248⟩, ⟨9,241,250⟩, ⟨10,141,151⟩, ⟨11,143,154⟩, ⟨12,137,149⟩,
      ⟨13,139,152⟩, ⟨14,132,146⟩, ⟨15,129,144⟩, ⟨16,201,217⟩, ⟨17,114,131⟩, ⟨18,192,210⟩,
      ⟨19,239,258⟩, ⟨20,102,122⟩, ⟨21,99,120⟩, ⟨22,95,117⟩, ⟨23,221,244⟩, ⟨24,124,148⟩,
      ⟨25,237,262⟩, ⟨26,108,134⟩, ⟨27,209,236⟩, ⟨28,100,128⟩, ⟨29,232,261⟩, ⟨30,203,233⟩,
      ⟨31,199,230⟩, ⟨32,196,228⟩, ⟨33,198,231⟩, ⟨34,226,260⟩, ⟨35,188,223⟩, ⟨36,186,222⟩,
      ⟨37,227,264⟩, ⟨38,162,200⟩, ⟨39,224,263⟩, ⟨40,216,256⟩, ⟨41,211,252⟩, ⟨42,93,135⟩,
      ⟨43,204,247⟩, ⟨44,121,165⟩, ⟨45,170,215⟩, ⟨46,220,266⟩, ⟨47,112,159⟩, ⟨48,160,208⟩,
      ⟨49,193,242⟩, ⟨50,118,168⟩, ⟨51,214,265⟩, ⟨52,167,219⟩, ⟨53,190,243⟩, ⟨54,109,163⟩,
      ⟨55,127,182⟩, ⟨56,123,179⟩, ⟨57,101,158⟩, ⟨58,180,238⟩, ⟨59,96,155⟩, ⟨60,125,185⟩,
      ⟨61,133,194⟩, ⟨62,104,166⟩, ⟨63,94,157⟩, ⟨64,161,225⟩, ⟨65,126,191⟩, ⟨66,111,177⟩,
      ⟨67,140,207⟩, ⟨68,178,246⟩, ⟨69,136,205⟩, ⟨70,142,212⟩, ⟨71,116,187⟩, ⟨72,173,245⟩,
      ⟨73,103,176⟩, ⟨74,107,181⟩, ⟨75,138,213⟩, ⟨76,119,195⟩, ⟨77,106,183⟩, ⟨78,97,175⟩,
      ⟨79,110,189⟩, ⟨80,171,251⟩, ⟨81,172,253⟩, ⟨82,153,235⟩, ⟨83,174,257⟩, ⟨84,145,229⟩,
      ⟨85,164,249⟩, ⟨86,98,184⟩, ⟨87,147,234⟩, ⟨88,130,218⟩, ⟨89,113,202⟩, ⟨90,169,259⟩,
      ⟨91,115,206⟩, ⟨92,105,197⟩],[],[⟨254,255⟩]⟩
  | 90 => ⟨[⟨6,239,245⟩, ⟨8,135,143⟩, ⟨9,244,253⟩, ⟨10,268,278⟩, ⟨11,130,141⟩, ⟨12,137,149⟩,
      ⟨13,139,152⟩, ⟨14,250,264⟩, ⟨15,148,163⟩, ⟨16,254,270⟩, ⟨17,259,276⟩, ⟨18,97,115⟩,
      ⟨19,182,201⟩, ⟨20,238,258⟩, ⟨21,235,256⟩, ⟨22,233,255⟩, ⟨23,144,167⟩, ⟨24,183,207⟩,
      ⟨25,117,142⟩, ⟨26,236,262⟩, ⟨27,240,267⟩, ⟨28,218,246⟩, ⟨29,213,242⟩, ⟨30,150,180⟩,
      ⟨31,131,162⟩, ⟨32,106,138⟩, ⟨33,123,156⟩, ⟨34,209,243⟩, ⟨35,133,168⟩, ⟨36,237,273⟩,
      ⟨37,234,271⟩, ⟨38,227,265⟩, ⟨39,160,199⟩, ⟨40,229,269⟩, ⟨41,225,266⟩, ⟨42,221,263⟩,
      ⟨43,147,190⟩, ⟨44,158,202⟩, ⟨45,109,154⟩, ⟨46,164,210⟩, ⟨47,228,275⟩, ⟨48,136,184⟩,
      ⟨49,200,249⟩, ⟨50,125,175⟩, ⟨51,196,247⟩, ⟨52,189,241⟩, ⟨53,195,248⟩, ⟨54,165,219⟩,
      ⟨55,222,277⟩, ⟨56,205,261⟩, ⟨57,146,203⟩, ⟨58,173,231⟩, ⟨59,161,220⟩, ⟨60,116,176⟩,
      ⟨61,110,171⟩, ⟨62,108,170⟩, ⟨63,211,274⟩, ⟨64,113,177⟩, ⟨65,120,185⟩, ⟨66,151,217⟩,
      ⟨67,107,174⟩, ⟨68,118,186⟩, ⟨69,112,181⟩, ⟨70,102,172⟩, ⟨71,153,224⟩, ⟨72,121,193⟩,
      ⟨73,159,232⟩, ⟨74,105,179⟩, ⟨75,197,272⟩, ⟨76,111,187⟩, ⟨77,101,178⟩, ⟨78,128,206⟩,
      ⟨79,119,198⟩, ⟨80,114,194⟩, ⟨81,134,215⟩, ⟨82,122,204⟩, ⟨83,129,212⟩, ⟨84,124,208⟩,
      ⟨85,145,230⟩, ⟨86,140,226⟩, ⟨87,127,214⟩, ⟨88,169,257⟩, ⟨89,99,188⟩, ⟨90,126,216⟩,
      ⟨91,132,223⟩, ⟨92,100,192⟩, ⟨93,98,191⟩, ⟨94,166,260⟩, ⟨95,157,252⟩, ⟨96,155,251⟩],[],[⟨103,104⟩]⟩
  | _ => ⟨[],[],[]⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem bounded6 (t : ℕ) (enough : t=0 ∨ 2*6-4<t) (small : ¬ grows 6 t) : Base 6 t := by
  have list : t=0 ∨ t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=15 ∨ t=16 ∨ t=18 ∨ t=19 ∨ t=20 ∨ t=22 ∨ t=23 ∨ t=24 ∨ t=26 ∨ t=27 ∨ t=28 ∨ t=30 ∨ t=31 ∨ t=32 ∨ t=34 ∨ t=35 ∨ t=36 ∨ t=38 ∨ t=39 ∨ t=40 ∨ t=42 ∨ t=43 ∨ t=44 ∨ t=46 ∨ t=47 ∨ t=48 ∨ t=50 ∨ t=51 ∨ t=52 ∨ t=54 ∨ t=55 ∨ t=56 ∨ t=58 ∨ t=59 ∨ t=60 ∨ t=62 ∨ t=63 ∨ t=64 ∨ t=66 ∨ t=67 ∨ t=68 ∨ t=70 ∨ t=71 ∨ t=72 ∨ t=74 ∨ t=75 ∨ t=76 ∨ t=78 ∨ t=79 ∨ t=82 ∨ t=83 ∨ t=86 ∨ t=90 := by
    simp only [grows,seed] at small
    split_ifs at small <;> omega
  refine ⟨prefix6 t,MixedPlan.valid_of_check ?_⟩
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end TwoHams.MixedTable
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H2_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H2_R1.H2]
  intro n odd hn inst pairs w t q h lo hi hh total exc extra
  by_cases big : t=0 ∨ 2*w-4<t
  · have base : MixedTable.Base w t := by
      apply MixedTable.extend_to_all _ (by omega) (by omega) big
      intro s _ _ enough small
      interval_cases w
      · exact MixedTable.bounded6 s enough small
    obtain ⟨P,ok⟩ := base
    exact P.complete odd pairs (.inl rfl) ok (Nat.zero_le _) hh total (by omega)
  · exact MixedSmall.realizes odd pairs w t q h lo hi (by omega) (by omega) hh total exc extra
