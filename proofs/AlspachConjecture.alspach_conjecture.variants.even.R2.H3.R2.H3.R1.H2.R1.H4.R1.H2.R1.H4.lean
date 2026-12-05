import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1
import Mathlib

/-! The complement of the width-seven circulant on an even number of vertices.

Partition the jumps above seven into difference triples, balanced quadruples, and
Hamiltonian blocks. A Langford partition supplies the extra triples for large
triangle counts. At the top of the interval, a perfect matching absorbs the
diameter and can leave one additional Hamilton cycle.

The difference-row constructions, even Hamilton decompositions and Langford extension
are from `AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2`. -/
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
instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by
  unfold TriangleRow.valid
  infer_instance

instance SquareRow.decidableValid (R : SquareRow) : Decidable R.valid := by
  unfold SquareRow.valid
  infer_instance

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
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧
    P.labels.Nodup ∧ P.labels.toFinset = Finset.Icc 1 (w+3*t+4*q+h) \ jumps w

private theorem sum_const {α : Type} (L : List α) (n : ℕ) :
    (L.map fun _ => n).sum = L.length*n := by induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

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

/- Langford pairs -/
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
    (∀ x ∈ P.triangles, x.valid N) ∧ (∀ x ∈ P.squares, x.valid) ∧
    sameLabels P.labels (availableLabels w (w+3*t+4*q+h))

instance MixedPlan.decidableCheck (P : MixedPlan) (N w t q h : ℕ) : Decidable (P.check N w t q h) := by unfold MixedPlan.check; infer_instance

theorem MixedPlan.valid_of_check {P : MixedPlan} {N w t q h : ℕ} (test : P.check N w t q h) :
    P.Valid N w t q h := by
  obtain ⟨nt,nq,nh,tv,qv,sorted⟩ := test
  obtain ⟨nd,eq⟩ := verified_labels sorted
  exact ⟨nt,nq,nh,tv,qv,nd,eq⟩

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
  obtain ⟨nt,nq,nh,tv,qv,nd,cov⟩ := ok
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

def seed (w t : ℕ) : ℕ :=
  let a := 2*w-4
  let v := (2*w+1-t%4)%4
  if v=0 then (if w=6 then 12 else 0) else a+1+(v+3-a%4)%4

def bounded (w t : ℕ) := t < seed w t ∨ t-seed w t < 2*(w+3*seed w t+3)-1

theorem with_block {w s m : ℕ} {P : MixedPlan} (old : P.Valid 0 w s 0 2) (good : ∀ R∈P.hams, R.EvenValid 0)
    (block : TriangleBlock (w+3*s+2) m) : Certificate 0 w (s+m) 0 2 := by
  obtain ⟨nt,nq,nh,tv,qv,nd,cov⟩ := old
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
  refine ⟨Q,⟨?_,nq,nh,?_,qv,?_,?_⟩,good⟩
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

namespace TwoHams.EvenMixed.WidthSeven

private instance (w t : ℕ) : Decidable (bounded w t) := by
  unfold bounded
  infer_instance

private def Checked (P : MixedPlan) (N t q h : ℕ) : Prop :=
  P.check N 7 t q h ∧ ∀ row ∈ P.hams, row.EvenValid N

private instance (P : MixedPlan) (N t q h : ℕ) : Decidable (Checked P N t q h) := by
  unfold Checked
  infer_instance

private theorem certificate {P : MixedPlan} {N t q h : ℕ} (ok : Checked P N t q h) :
    Certificate N 7 t q h :=
  ⟨P, MixedPlan.valid_of_check ok.1, ok.2⟩

/-- Each pair `(a,b)` gives the additive difference triple `{a,b,a+b}`. -/
private def additivePlan (pairs : List (ℕ × ℕ)) (a b : ℕ) : MixedPlan :=
  ⟨pairs.map (fun (x,y) => ⟨x,y,x+y⟩), [], [⟨a,b⟩]⟩

/- The balanced partitions for odd order from
`AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H1.R1.H2.R1.H3`
supply the starting triples. When the two remaining jumps are even and differ
by two, repartition those jumps with a subset of the triples to leave an odd
pair at distance two. -/
private def longPlan : ℕ → MixedPlan
  | 0 => additivePlan [] 8 9
  | 11 => additivePlan 
      [(8,24), (9,26), (10,28), (11,29), (12,27), (13,20), (14,22),
       (15,19), (16,21), (17,25), (18,23)] 30 31
  | 12 => additivePlan 
      [(8,27), (9,22), (10,26), (11,34), (12,25), (13,30), (14,28),
       (15,29), (16,23), (17,24), (18,20), (19,21)] 32 33
  | 13 => additivePlan 
      [(8,33), (9,26), (10,28), (11,20), (12,34), (13,32), (14,29),
       (15,27), (16,24), (17,19), (18,30), (21,23), (22,25)] 37 39
  | 14 => additivePlan 
      [(8,42), (9,38), (10,24), (11,28), (12,31), (13,33), (14,27),
       (15,30), (16,20), (17,32), (18,26), (19,21), (22,29), (23,25)] 35 37
  | 15 => additivePlan 
      [(8,40), (9,16), (10,36), (11,33), (12,35), (13,37), (14,29),
       (15,27), (17,34), (18,31), (19,26), (20,21), (22,32), (23,30),
       (24,28)] 38 39
  | 16 => additivePlan 
      [(8,24), (9,30), (10,42), (11,43), (12,44), (13,25), (14,31),
       (15,35), (16,37), (17,34), (18,29), (19,27), (20,28), (21,36),
       (22,33), (23,26)] 40 41
  | 17 => additivePlan 
      [(8,28), (9,48), (10,35), (11,40), (12,46), (13,42), (14,29),
       (15,44), (16,34), (17,21), (18,31), (19,41), (20,33), (22,32),
       (23,24), (25,27), (26,30)] 37 39
  | 18 => additivePlan 
      [(8,42), (9,40), (10,33), (11,37), (12,44), (13,45), (14,24),
       (15,47), (16,25), (17,35), (18,28), (19,36), (20,39), (21,32),
       (22,29), (23,31), (26,34), (27,30)] 61 63
  | 20 => additivePlan 
      [(8,60), (9,40), (10,59), (11,35), (12,53), (13,42), (14,36),
       (15,52), (16,31), (17,34), (18,45), (19,29), (20,41), (21,43),
       (22,44), (23,39), (24,32), (25,33), (26,28), (27,30)] 37 38
  | 21 => additivePlan 
      [(8,41), (9,36), (10,38), (11,42), (12,56), (13,54), (14,52),
       (15,32), (16,30), (17,55), (18,40), (19,51), (20,44), (21,29),
       (22,43), (23,37), (24,39), (25,34), (26,31), (27,35), (28,33)] 69 71
  | 22 => additivePlan 
      [(8,44), (9,38), (10,63), (11,54), (12,37), (13,57), (14,55),
       (15,36), (16,32), (17,58), (18,24), (19,53), (20,30), (21,43),
       (22,46), (23,33), (25,41), (26,34), (27,35), (28,39), (29,45),
       (31,40)] 59 61
  | 24 => additivePlan 
      [(8,32), (9,38), (10,44), (11,64), (12,55), (13,66), (14,59),
       (15,46), (16,65), (17,63), (18,53), (19,39), (20,52), (21,36),
       (22,34), (23,51), (24,45), (25,35), (26,50), (27,43), (28,49),
       (29,33), (30,48), (31,37)] 41 42
  | 25 => additivePlan 
      [(8,76), (9,74), (10,72), (11,50), (12,44), (13,42), (14,48),
       (15,38), (16,59), (17,52), (18,33), (19,58), (20,60), (21,45),
       (22,46), (23,41), (24,57), (25,54), (26,47), (27,36), (28,43),
       (29,49), (30,40), (31,34), (32,35)] 37 39
  | 26 => additivePlan 
      [(8,79), (9,50), (10,71), (11,75), (12,44), (13,36), (14,62),
       (15,54), (16,57), (17,67), (18,35), (19,61), (20,46), (21,47),
       (22,38), (23,40), (24,58), (25,45), (26,51), (27,37), (28,55),
       (29,43), (30,48), (31,34), (32,42), (33,52)] 39 41
  | 28 => additivePlan 
      [(8,37), (9,76), (10,54), (11,79), (12,41), (13,43), (14,73),
       (15,55), (16,59), (17,65), (18,39), (19,67), (20,58), (21,48),
       (22,49), (23,38), (24,44), (25,66), (26,62), (27,36), (28,46),
       (29,60), (30,50), (31,52), (32,40), (33,51), (34,47), (35,42)] 92 93
  | 29 => additivePlan 
      [(8,87), (9,53), (10,84), (11,82), (12,80), (13,52), (14,50),
       (15,51), (16,54), (17,68), (18,39), (19,48), (20,38), (21,55),
       (22,56), (23,37), (24,72), (25,61), (26,43), (27,63), (28,46),
       (29,59), (30,47), (31,40), (32,41), (33,42), (34,49), (35,44),
       (36,45)] 89 91
  | 30 => additivePlan 
      [(8,53), (9,89), (10,87), (11,85), (12,83), (13,81), (14,79),
       (15,52), (16,74), (17,71), (18,46), (19,44), (20,49), (21,55),
       (22,38), (23,42), (24,54), (25,48), (26,51), (27,43), (28,40),
       (29,62), (30,56), (31,41), (32,50), (33,66), (34,58), (35,45),
       (36,39), (37,47)] 57 59
  | 32 => additivePlan 
      [(8,41), (9,87), (10,47), (11,88), (12,67), (13,90), (14,40),
       (15,89), (16,62), (17,46), (18,83), (19,66), (20,75), (21,56),
       (22,51), (23,42), (24,81), (25,45), (26,74), (27,64), (28,44),
       (29,53), (30,50), (31,71), (32,61), (33,43), (34,52), (35,59),
       (36,48), (37,55), (38,60), (39,58)] 68 69
  | 33 => additivePlan 
      [(8,59), (9,55), (10,43), (11,94), (12,92), (13,90), (14,88),
       (15,86), (16,61), (17,51), (18,82), (19,50), (20,58), (21,66),
       (22,41), (23,73), (24,65), (25,49), (26,44), (27,54), (28,80),
       (29,42), (30,46), (31,48), (32,75), (33,52), (34,72), (35,56),
       (36,47), (37,62), (38,60), (39,45), (40,57)] 93 95
  | 34 => additivePlan 
      [(8,101), (9,99), (10,61), (11,57), (12,95), (13,93), (14,91),
       (15,89), (16,58), (17,66), (18,55), (19,50), (20,90), (21,56),
       (22,53), (23,88), (24,46), (25,72), (26,60), (27,76), (28,52),
       (29,65), (30,62), (31,67), (32,64), (33,54), (34,44), (35,47),
       (36,48), (37,42), (38,43), (39,63), (40,45), (41,59)] 49 51
  | 36 => additivePlan 
      [(8,66), (9,56), (10,73), (11,105), (12,51), (13,49), (14,97),
       (15,95), (16,92), (17,96), (18,91), (19,60), (20,94), (21,85),
       (22,55), (23,44), (24,54), (25,57), (26,50), (27,45), (28,59),
       (29,61), (30,69), (31,81), (32,68), (33,71), (34,64), (35,80),
       (36,53), (37,70), (38,46), (39,47), (40,48), (41,52), (42,75),
       (43,58)] 102 103
  | 37 => additivePlan 
      [(8,96), (9,101), (10,52), (11,102), (12,86), (13,48), (14,92),
       (15,57), (16,95), (17,100), (18,89), (19,44), (20,47), (21,91),
       (22,54), (23,58), (24,84), (25,55), (26,93), (27,51), (28,45),
       (29,70), (30,60), (31,46), (32,65), (33,49), (34,53), (35,59),
       (36,69), (37,66), (38,50), (39,79), (40,75), (41,68), (42,74),
       (43,71), (56,64)] 83 85
  | 38 => additivePlan 
      [(8,57), (9,96), (10,50), (11,103), (12,110), (13,79), (14,48),
       (15,108), (16,88), (17,54), (18,64), (19,101), (20,80), (21,52),
       (22,94), (23,89), (24,67), (25,68), (26,58), (27,51), (28,85),
       (29,61), (30,56), (31,75), (32,77), (33,66), (34,87), (35,46),
       (36,83), (37,70), (38,59), (39,63), (40,55), (41,76), (42,69),
       (43,72), (44,74), (45,53)] 47 49
  | 40 => additivePlan 
      [(8,121), (9,76), (10,64), (11,115), (12,72), (13,111), (14,109),
       (15,113), (16,104), (17,63), (18,98), (19,95), (20,62), (21,73),
       (22,100), (23,70), (24,54), (25,50), (26,51), (27,91), (28,79),
       (29,59), (30,67), (31,56), (32,57), (33,92), (34,83), (35,55),
       (36,65), (37,68), (38,81), (39,71), (40,66), (41,86), (42,60),
       (43,69), (44,52), (45,58), (46,53), (47,61)] 48 49
  | 41 => additivePlan 
      [(8,124), (9,122), (10,110), (11,74), (12,65), (13,73), (14,90),
       (15,63), (16,107), (17,97), (18,53), (19,98), (20,105), (21,109),
       (22,96), (23,56), (24,60), (25,58), (26,50), (27,67), (28,93),
       (29,72), (30,99), (31,51), (32,87), (33,95), (34,66), (35,80),
       (36,70), (37,54), (38,89), (39,49), (40,52), (41,75), (42,61),
       (43,68), (44,69), (45,81), (46,62), (47,55), (48,64)] 57 59
  | 42 => additivePlan 
      [(8,68), (9,125), (10,108), (11,71), (12,52), (13,117), (14,72),
       (15,113), (16,110), (17,107), (18,104), (19,66), (20,89), (21,112),
       (22,92), (23,57), (24,60), (25,63), (26,67), (27,94), (28,78),
       (29,61), (30,69), (31,50), (32,51), (33,62), (34,98), (35,100),
       (36,55), (37,79), (38,73), (39,58), (40,65), (41,74), (42,59),
       (43,53), (44,87), (45,75), (46,77), (47,56), (48,54), (49,70)] 127 129
  | 44 => additivePlan 
      [(8,74), (9,58), (10,71), (11,59), (12,118), (13,120), (14,117),
       (15,64), (16,53), (17,55), (18,104), (19,76), (20,66), (21,54),
       (22,106), (23,93), (24,113), (25,114), (26,101), (27,62), (28,107),
       (29,112), (30,91), (31,105), (32,92), (33,63), (34,60), (35,90),
       (36,83), (37,73), (38,77), (39,84), (40,57), (41,99), (42,56),
       (43,68), (44,65), (45,87), (46,80), (47,61), (48,52), (49,85),
       (50,88), (51,78)] 102 103
  | 45 => additivePlan 
      [(8,129), (9,127), (10,131), (11,128), (12,58), (13,111), (14,96),
       (15,62), (16,117), (17,98), (18,85), (19,64), (20,72), (21,57),
       (22,65), (23,56), (24,51), (25,81), (26,71), (27,53), (28,88),
       (29,109), (30,91), (31,68), (32,82), (33,107), (34,61), (35,100),
       (36,86), (37,89), (38,104), (39,54), (40,90), (41,102), (42,63),
       (43,69), (44,76), (45,73), (46,55), (47,66), (48,84), (49,59),
       (50,94), (52,67), (60,74)] 123 125
  | 46 => additivePlan 
      [(8,115), (9,68), (10,135), (11,72), (12,57), (13,108), (14,61),
       (15,125), (16,122), (17,119), (18,67), (19,113), (20,64), (21,107),
       (22,74), (23,101), (24,55), (25,93), (26,66), (27,116), (28,98),
       (29,70), (30,82), (31,60), (32,54), (33,114), (34,97), (35,106),
       (36,110), (37,100), (38,95), (39,78), (40,65), (41,62), (42,87),
       (43,59), (44,76), (45,89), (46,63), (47,80), (48,56), (49,81),
       (50,94), (51,88), (52,90), (53,58)] 71 73
  | 48 => additivePlan 
      [(8,64), (9,114), (10,140), (11,128), (12,135), (13,77), (14,73),
       (15,133), (16,59), (17,125), (18,62), (19,119), (20,98), (21,78),
       (22,110), (23,63), (24,57), (25,66), (26,104), (27,102), (28,65),
       (29,112), (30,92), (31,76), (32,89), (33,101), (34,61), (35,74),
       (36,113), (37,100), (38,58), (39,106), (40,84), (41,105), (42,69),
       (43,60), (44,71), (45,82), (46,70), (47,79), (48,83), (49,68),
       (50,94), (51,85), (52,56), (53,67), (54,97), (55,88)] 152 153
  | 49 => additivePlan 
      [(8,148), (9,59), (10,134), (11,62), (12,60), (13,127), (14,94),
       (15,77), (16,67), (17,132), (18,61), (19,114), (20,125), (21,110),
       (22,66), (23,75), (24,112), (25,130), (26,63), (27,93), (28,122),
       (29,118), (30,96), (31,64), (32,84), (33,70), (34,57), (35,76),
       (36,87), (37,117), (38,104), (39,100), (40,69), (41,65), (42,99),
       (43,78), (44,80), (45,101), (46,82), (47,105), (48,71), (49,58),
       (50,85), (51,102), (52,86), (53,90), (54,97), (55,74), (56,81)] 113 115
  | 50 => additivePlan 
      [(8,60), (9,70), (10,108), (11,137), (12,64), (13,59), (14,93),
       (15,84), (16,78), (17,75), (18,67), (19,86), (20,122), (21,61),
       (22,116), (23,113), (24,111), (25,65), (26,128), (27,131), (28,81),
       (29,126), (30,66), (31,115), (32,124), (33,58), (34,125), (35,104),
       (36,114), (37,103), (38,95), (39,71), (40,112), (41,89), (42,87),
       (43,102), (44,97), (45,98), (46,77), (47,100), (48,73), (49,83),
       (50,69), (51,106), (52,101), (53,74), (54,80), (55,62), (56,88),
       (57,63)] 149 151
  | 52 => additivePlan 
      [(8,80), (9,94), (10,151), (11,97), (12,72), (13,147), (14,145),
       (15,143), (16,140), (17,137), (18,134), (19,131), (20,128), (21,125),
       (22,122), (23,119), (24,117), (25,61), (26,69), (27,74), (28,87),
       (29,75), (30,77), (31,118), (32,130), (33,93), (34,64), (35,70),
       (36,60), (37,92), (38,127), (39,63), (40,66), (41,112), (42,78),
       (43,73), (44,67), (45,76), (46,89), (47,62), (48,85), (49,65),
       (50,113), (51,81), (52,71), (53,83), (54,110), (55,100), (56,68),
       (57,82), (58,99), (59,79)] 90 91
  | 53 => additivePlan 
      [(8,64), (9,133), (10,150), (11,66), (12,69), (13,87), (14,149),
       (15,84), (16,130), (17,138), (18,134), (19,132), (20,82), (21,71),
       (22,131), (23,62), (24,80), (25,86), (26,89), (27,61), (28,68),
       (29,119), (30,110), (31,136), (32,63), (33,114), (34,122), (35,91),
       (36,103), (37,107), (38,90), (39,118), (40,105), (41,83), (42,93),
       (43,78), (44,76), (45,98), (46,116), (47,94), (48,75), (49,117),
       (50,108), (51,74), (52,113), (53,106), (54,73), (55,109), (56,112),
       (57,97), (58,79), (59,70), (60,101)] 65 67
  | 54 => additivePlan 
      [(8,73), (9,156), (10,154), (11,66), (12,106), (13,140), (14,68),
       (15,135), (16,130), (17,104), (18,141), (19,72), (20,151), (21,64),
       (22,125), (23,71), (24,120), (25,75), (26,70), (27,111), (28,74),
       (29,110), (30,67), (31,124), (32,126), (33,116), (34,78), (35,127),
       (36,83), (37,62), (38,105), (39,69), (40,89), (41,87), (42,80),
       (43,90), (44,101), (45,86), (46,123), (47,95), (48,88), (49,117),
       (50,84), (51,109), (52,115), (53,79), (54,114), (55,93), (56,107),
       (57,113), (58,103), (59,98), (60,92), (61,76)] 63 65
  | 56 => additivePlan 
      [(8,78), (9,167), (10,80), (11,92), (12,81), (13,82), (14,129),
       (15,157), (16,152), (17,149), (18,146), (19,83), (20,140), (21,150),
       (22,155), (23,139), (24,67), (25,64), (26,84), (27,132), (28,119),
       (29,87), (30,105), (31,106), (32,99), (33,142), (34,96), (35,126),
       (36,73), (37,75), (38,98), (39,76), (40,101), (41,97), (42,111),
       (43,113), (44,114), (45,79), (46,117), (47,104), (48,122), (49,71),
       (50,94), (51,70), (52,66), (53,72), (54,100), (55,68), (56,77),
       (57,88), (58,107), (59,69), (60,74), (61,108), (62,65), (63,85)] 173 174
  | 57 => additivePlan 
      [(8,129), (9,155), (10,168), (11,93), (12,70), (13,162), (14,160),
       (15,158), (16,115), (17,74), (18,112), (19,135), (20,106), (21,159),
       (22,141), (23,147), (24,68), (25,142), (26,139), (27,83), (28,144),
       (29,76), (30,72), (31,78), (32,114), (33,124), (34,79), (35,66),
       (36,80), (37,85), (38,95), (39,88), (40,71), (41,67), (42,96),
       (43,128), (44,107), (45,121), (46,99), (47,103), (48,84), (49,69),
       (50,90), (51,125), (52,117), (53,81), (54,98), (55,94), (56,87),
       (57,120), (58,65), (59,97), (60,119), (61,100), (62,86), (63,73),
       (64,89)] 75 77
  | 58 => additivePlan 
      [(8,175), (9,170), (10,168), (11,147), (12,169), (13,161), (14,109),
       (15,110), (16,72), (17,155), (18,153), (19,96), (20,70), (21,143),
       (22,140), (23,137), (24,97), (25,132), (26,130), (27,66), (28,73),
       (29,71), (30,75), (31,142), (32,74), (33,118), (34,86), (35,68),
       (36,76), (37,117), (38,84), (39,87), (40,108), (41,124), (42,69),
       (43,116), (44,94), (45,104), (46,95), (47,98), (48,80), (49,133),
       (50,127), (51,99), (52,77), (53,113), (54,81), (55,79), (56,107),
       (57,82), (58,78), (59,85), (60,92), (61,119), (62,114), (63,83),
       (64,67), (65,102)] 89 91
  | 60 => additivePlan 
      [(8,178), (9,179), (10,166), (11,72), (12,173), (13,71), (14,175),
       (15,73), (16,171), (17,167), (18,81), (19,158), (20,82), (21,77),
       (22,133), (23,113), (24,132), (25,139), (26,143), (27,154), (28,78),
       (29,89), (30,86), (31,100), (32,96), (33,112), (34,149), (35,111),
       (36,138), (37,135), (38,114), (39,90), (40,80), (41,109), (42,92),
       (43,105), (44,75), (45,117), (46,107), (47,95), (48,76), (49,110),
       (50,87), (51,70), (52,108), (53,127), (54,93), (55,115), (56,85),
       (57,125), (58,68), (59,104), (60,91), (61,69), (62,103), (63,94),
       (64,97), (65,79), (66,74), (67,101)] 122 123
  | 61 => additivePlan 
      [(8,152), (9,172), (10,141), (11,74), (12,179), (13,170), (14,174),
       (15,165), (16,99), (17,87), (18,98), (19,91), (20,81), (21,161),
       (22,164), (23,90), (24,94), (25,123), (26,82), (27,105), (28,93),
       (29,139), (30,146), (31,88), (32,70), (33,156), (34,72), (35,124),
       (36,89), (37,75), (38,133), (39,97), (40,138), (41,117), (42,111),
       (43,71), (44,140), (45,142), (46,131), (47,145), (48,127), (49,79),
       (50,107), (51,122), (52,103), (53,73), (54,76), (55,92), (56,78),
       (57,109), (58,77), (59,95), (60,83), (61,129), (62,100), (63,86),
       (64,80), (65,120), (66,84), (67,96), (68,69)] 167 169
  | 62 => additivePlan 
      [(8,167), (9,185), (10,172), (11,166), (12,102), (13,165), (14,176),
       (15,109), (16,92), (17,111), (18,85), (19,161), (20,163), (21,168),
       (22,100), (23,148), (24,149), (25,144), (26,93), (27,83), (28,98),
       (29,76), (30,162), (31,155), (32,72), (33,112), (34,81), (35,95),
       (36,117), (37,106), (38,78), (39,152), (40,101), (41,146), (42,132),
       (43,99), (44,74), (45,94), (46,77), (47,90), (48,136), (49,80),
       (50,120), (51,113), (52,79), (53,107), (54,125), (55,133), (56,84),
       (57,70), (58,135), (59,97), (60,121), (61,134), (62,88), (63,96),
       (64,87), (65,82), (66,91), (67,71), (68,86), (69,89)] 73 75
  | 64 => additivePlan 
      [(8,109), (9,165), (10,86), (11,82), (12,79), (13,172), (14,84),
       (15,162), (16,159), (17,156), (18,77), (19,75), (20,158), (21,80),
       (22,85), (23,140), (24,87), (25,161), (26,92), (27,73), (28,78),
       (29,137), (30,149), (31,81), (32,83), (33,90), (34,136), (35,141),
       (36,72), (37,150), (38,110), (39,142), (40,114), (41,119), (42,104),
       (43,157), (44,124), (45,151), (46,74), (47,152), (48,116), (49,145),
       (50,105), (51,88), (52,132), (53,138), (54,89), (55,133), (56,97),
       (57,144), (58,122), (59,130), (60,135), (61,129), (62,121), (63,134),
       (64,128), (65,102), (66,127), (67,131), (68,103), (69,113), (70,99),
       (71,76)] 125 126
  | 65 => additivePlan 
      [(8,92), (9,171), (10,130), (11,173), (12,76), (13,85), (14,95),
       (15,134), (16,170), (17,185), (18,179), (19,158), (20,99), (21,169),
       (22,83), (23,108), (24,87), (25,174), (26,78), (27,154), (28,82),
       (29,165), (30,84), (31,136), (32,91), (33,139), (34,79), (35,133),
       (36,96), (37,159), (38,97), (39,89), (40,164), (41,152), (42,121),
       (43,81), (44,101), (45,147), (46,120), (47,115), (48,112), (49,107),
       (50,103), (51,127), (52,146), (53,102), (54,141), (55,148), (56,94),
       (57,118), (58,80), (59,142), (60,122), (61,126), (62,129), (63,137),
       (64,125), (65,86), (66,117), (67,90), (68,93), (69,74), (70,106),
       (71,73), (72,116)] 75 77
  | 66 => additivePlan 
      [(8,78), (9,85), (10,194), (11,188), (12,89), (13,182), (14,83),
       (15,90), (16,144), (17,139), (18,141), (19,147), (20,177), (21,98),
       (22,185), (23,175), (24,93), (25,99), (26,179), (27,165), (28,123),
       (29,106), (30,153), (31,172), (32,164), (33,74), (34,108), (35,87),
       (36,91), (37,163), (38,96), (39,154), (40,150), (41,120), (42,88),
       (43,148), (44,114), (45,80), (46,75), (47,131), (48,128), (49,157),
       (50,136), (51,116), (52,129), (53,118), (54,84), (55,132), (56,112),
       (57,92), (58,82), (59,143), (60,95), (61,76), (62,100), (63,126),
       (64,109), (65,104), (66,79), (67,103), (68,133), (69,77), (70,110),
       (71,81), (72,102), (73,111)] 113 115
  | 68 => additivePlan 
      [(8,112), (9,170), (10,78), (11,198), (12,83), (13,177), (14,96),
       (15,192), (16,106), (17,108), (18,182), (19,115), (20,184), (21,92),
       (22,117), (23,176), (24,165), (25,80), (26,148), (27,159), (28,103),
       (29,85), (30,150), (31,90), (32,155), (33,111), (34,163), (35,107),
       (36,172), (37,100), (38,98), (39,102), (40,162), (41,169), (42,143),
       (43,84), (44,152), (45,160), (46,82), (47,147), (48,76), (49,132),
       (50,161), (51,87), (52,123), (53,104), (54,149), (55,118), (56,135),
       (57,109), (58,130), (59,119), (60,86), (61,93), (62,133), (63,101),
       (64,129), (65,91), (66,140), (67,116), (68,77), (69,89), (70,81),
       (71,97), (72,99), (73,94), (74,79), (75,126)] 212 213
  | 69 => additivePlan 
      [(8,177), (9,96), (10,168), (11,170), (12,114), (13,128), (14,106),
       (15,183), (16,102), (18,186), (20,93), (21,188), (22,112), (23,184),
       (24,191), (25,189), (26,137), (27,179), (28,130), (29,187), (30,173),
       (31,91), (32,180), (33,78), (34,104), (35,88), (36,89), (37,94),
       (38,86), (39,97), (40,99), (41,92), (42,153), (43,103), (44,155),
       (45,160), (46,148), (47,143), (48,145), (49,159), (50,151), (51,116),
       (52,150), (53,79), (54,142), (55,117), (56,109), (57,119), (58,108),
       (59,115), (60,87), (61,121), (62,107), (63,101), (64,149), (65,135),
       (66,95), (67,77), (68,129), (69,85), (70,140), (71,81), (72,90),
       (73,98), (74,83), (75,100), (76,80), (82,110), (84,127)] 17 19
  | 70 => additivePlan 
      [(8,205), (9,80), (10,207), (11,110), (12,122), (13,81), (14,116),
       (15,112), (16,203), (17,199), (18,188), (19,196), (20,152), (21,82),
       (22,176), (23,83), (24,171), (25,90), (26,166), (27,191), (28,156),
       (29,157), (30,93), (31,78), (32,107), (33,104), (34,146), (35,179),
       (36,141), (37,138), (38,136), (39,169), (40,114), (41,120), (42,168),
       (43,92), (44,88), (45,149), (46,105), (47,142), (48,163), (49,153),
       (50,95), (51,131), (52,98), (53,147), (54,113), (55,118), (56,84),
       (57,155), (58,85), (59,119), (60,125), (61,97), (62,128), (63,102),
       (64,133), (65,144), (66,117), (67,126), (68,96), (69,79), (70,100),
       (71,91), (72,87), (73,108), (74,86), (75,129), (76,111), (77,124)] 99 101
  | 72 => additivePlan 
      [(8,148), (9,89), (10,207), (11,202), (12,112), (13,113), (14,83),
       (15,80), (16,209), (17,94), (18,81), (19,84), (20,198), (21,195),
       (22,100), (23,86), (24,157), (25,174), (26,129), (27,178), (28,141),
       (29,116), (30,105), (31,159), (32,106), (33,154), (34,152), (35,162),
       (36,149), (37,164), (38,182), (39,104), (40,118), (41,110), (42,180),
       (43,171), (44,87), (45,165), (46,82), (47,161), (48,163), (49,85),
       (50,173), (51,117), (52,127), (53,147), (54,88), (55,133), (56,90),
       (57,119), (58,136), (59,132), (60,123), (61,160), (62,153), (63,114),
       (64,125), (65,139), (66,101), (67,108), (68,102), (69,137), (70,96),
       (71,121), (72,140), (73,130), (74,150), (75,144), (76,120), (77,107),
       (78,115), (79,93)] 91 92
  | 73 => additivePlan 
      [(8,194), (9,117), (10,157), (11,95), (12,82), (13,131), (14,122),
       (15,208), (16,162), (17,197), (18,207), (19,111), (20,191), (21,188),
       (22,102), (23,118), (24,114), (25,171), (26,175), (27,172), (28,170),
       (29,193), (30,89), (31,85), (32,160), (33,183), (34,108), (35,186),
       (36,177), (37,121), (38,90), (39,180), (40,109), (41,107), (42,87),
       (43,185), (44,182), (45,92), (46,99), (47,112), (48,179), (49,155),
       (50,84), (51,113), (52,104), (53,97), (54,146), (55,169), (56,91),
       (57,133), (58,115), (59,161), (60,103), (61,123), (62,127), (63,132),
       (64,151), (65,88), (66,152), (67,98), (68,86), (69,143), (70,140),
       (71,135), (72,96), (73,93), (74,100), (75,101), (76,105), (77,110),
       (78,139), (80,125), (83,120)] 79 81
  | 74 => additivePlan 
      [(8,91), (9,115), (10,213), (11,114), (12,135), (13,217), (14,212),
       (15,92), (16,211), (17,203), (18,187), (19,136), (20,202), (21,148),
       (22,194), (23,196), (24,207), (25,204), (26,188), (27,174), (28,143),
       (29,103), (30,168), (31,197), (32,85), (33,160), (34,156), (35,173),
       (36,116), (37,144), (38,111), (39,95), (40,113), (41,150), (42,179),
       (43,163), (44,84), (45,122), (46,83), (47,178), (48,82), (49,88),
       (50,165), (51,90), (52,87), (53,146), (54,118), (55,104), (56,106),
       (57,120), (58,93), (59,127), (60,94), (61,131), (62,133), (63,126),
       (64,102), (65,96), (66,98), (67,142), (68,89), (69,101), (70,140),
       (71,112), (72,86), (73,109), (74,110), (75,105), (76,100), (77,108),
       (78,97), (79,145), (80,138), (81,119)] 121 123
  | 76 => additivePlan 
      [(8,101), (9,146), (10,225), (11,200), (12,140), (13,91), (14,217),
       (15,105), (16,212), (17,110), (18,94), (19,203), (20,123), (21,103),
       (22,194), (23,191), (24,196), (25,198), (26,184), (27,188), (28,179),
       (29,172), (30,174), (31,134), (32,89), (33,180), (34,148), (35,192),
       (36,159), (37,95), (38,93), (39,193), (40,86), (41,189), (42,108),
       (43,119), (44,107), (45,85), (46,178), (47,113), (48,99), (49,141),
       (50,176), (51,157), (52,135), (53,114), (54,90), (55,142), (56,115),
       (57,129), (58,98), (59,175), (60,145), (61,92), (62,87), (63,122),
       (64,106), (65,96), (66,102), (67,116), (68,169), (69,133), (70,111),
       (71,158), (72,164), (73,136), (74,125), (75,88), (76,97), (77,100),
       (78,128), (79,154), (80,139), (81,137), (82,84), (83,138)] 117 118
  | 77 => additivePlan 
      [(8,117), (9,179), (10,218), (11,216), (12,122), (13,90), (14,220),
       (15,211), (16,116), (17,221), (18,87), (19,119), (20,205), (21,208),
       (22,106), (23,201), (24,212), (25,189), (26,187), (27,114), (28,118),
       (29,113), (30,177), (31,161), (32,178), (33,112), (34,185), (35,164),
       (36,100), (37,186), (38,101), (39,123), (40,86), (41,127), (42,193),
       (43,196), (44,140), (45,150), (46,137), (47,120), (48,152), (49,191),
       (50,148), (51,181), (52,95), (53,98), (54,102), (55,94), (56,88),
       (57,160), (58,157), (59,121), (60,143), (61,110), (62,111), (63,159),
       (64,89), (65,129), (66,124), (67,163), (68,108), (69,96), (70,104),
       (71,133), (72,130), (73,97), (74,135), (75,131), (76,93), (77,154),
       (78,155), (79,158), (80,92), (81,85), (82,115), (83,99), (84,91)] 107 109
  | 78 => additivePlan 
      [(8,194), (9,233), (10,231), (11,88), (12,129), (13,225), (14,114),
       (15,221), (16,145), (17,215), (18,212), (19,209), (20,206), (21,203),
       (22,86), (23,107), (24,93), (25,192), (26,190), (27,155), (28,106),
       (29,103), (30,124), (31,204), (32,173), (33,187), (34,152), (35,112),
       (36,89), (37,163), (38,136), (39,140), (40,91), (41,97), (42,95),
       (43,92), (44,195), (45,94), (46,183), (47,164), (48,127), (49,148),
       (50,143), (51,162), (52,120), (53,146), (54,102), (55,168), (56,110),
       (57,144), (58,118), (59,122), (60,167), (61,90), (62,157), (63,121),
       (64,150), (65,153), (66,105), (67,170), (68,142), (69,165), (70,126),
       (71,98), (72,87), (73,149), (74,133), (75,116), (76,101), (77,111),
       (78,100), (79,119), (80,109), (81,104), (82,158), (83,160), (84,96),
       (85,123)] 113 115
  | 80 => additivePlan 
      [(8,206), (9,198), (10,174), (11,209), (12,224), (13,218), (14,229),
       (15,172), (16,232), (17,152), (18,132), (19,128), (20,225), (21,127),
       (22,104), (23,178), (24,96), (25,213), (26,105), (27,94), (28,109),
       (29,89), (30,113), (31,88), (32,103), (33,91), (34,129), (35,212),
       (36,210), (37,122), (38,101), (39,177), (40,145), (41,208), (42,202),
       (43,110), (44,92), (45,155), (46,196), (47,111), (48,191), (49,144),
       (50,99), (51,183), (52,151), (53,107), (54,181), (55,168), (56,115),
       (57,173), (58,179), (59,95), (60,162), (61,165), (62,102), (63,125),
       (64,93), (65,134), (66,175), (67,100), (68,114), (69,146), (70,170),
       (71,156), (72,161), (73,138), (74,130), (75,117), (76,90), (77,142),
       (78,98), (79,116), (80,106), (81,140), (82,123), (83,97), (84,133),
       (85,112), (86,108), (87,141)] 189 190
  | 81 => additivePlan 
      [(8,114), (9,241), (10,118), (11,105), (12,103), (13,180), (14,202),
       (15,181), (16,215), (17,235), (18,106), (19,192), (20,140), (21,222),
       (22,195), (23,104), (24,220), (25,112), (26,173), (27,93), (28,197),
       (29,92), (30,179), (31,190), (32,94), (33,171), (34,98), (35,90),
       (36,200), (37,101), (38,113), (39,102), (40,206), (41,134), (42,136),
       (43,100), (44,182), (45,117), (46,142), (47,139), (48,203), (49,135),
       (50,177), (51,183), (52,156), (53,108), (54,133), (55,174), (56,99),
       (57,144), (58,89), (59,110), (60,185), (61,157), (62,150), (63,91),
       (64,159), (65,149), (66,176), (67,96), (68,164), (69,129), (70,167),
       (71,148), (72,158), (73,165), (74,166), (75,153), (76,172), (77,170),
       (78,146), (79,131), (80,111), (81,168), (82,107), (83,130), (84,123),
       (85,109), (86,119), (87,152), (88,145)] 95 97
  | 82 => additivePlan 
      [(8,122), (9,241), (10,228), (11,121), (12,123), (13,234), (14,237),
       (15,227), (16,230), (17,199), (18,221), (19,127), (20,206), (21,224),
       (22,201), (23,111), (24,195), (25,204), (26,126), (27,225), (28,133),
       (29,145), (30,164), (31,218), (32,212), (33,124), (34,128), (35,120),
       (36,177), (37,198), (38,98), (39,214), (40,91), (41,207), (42,160),
       (43,141), (44,171), (45,102), (46,150), (47,170), (48,106), (49,142),
       (50,158), (51,159), (52,188), (53,100), (54,109), (55,138), (56,95),
       (57,108), (58,110), (59,90), (60,96), (61,125), (62,116), (63,140),
       (64,103), (65,115), (66,189), (67,187), (68,117), (69,107), (70,173),
       (71,104), (72,139), (73,93), (74,105), (75,97), (76,144), (77,92),
       (78,112), (79,113), (80,129), (81,101), (82,118), (83,114), (84,99),
       (85,137), (86,119), (87,94), (88,148), (89,143)] 231 233
  | 84 => additivePlan 
      [(8,230), (9,161), (10,239), (11,123), (12,245), (13,109), (14,241),
       (15,120), (16,141), (17,233), (18,94), (19,227), (20,163), (21,146),
       (22,220), (23,125), (24,213), (25,210), (26,226), (27,116), (28,203),
       (29,108), (30,150), (31,166), (32,224), (33,106), (34,188), (35,193),
       (36,223), (37,95), (38,117), (39,195), (40,104), (41,118), (42,100),
       (43,168), (44,200), (45,208), (46,171), (47,178), (48,154), (49,96),
       (50,110), (51,196), (52,113), (53,179), (54,186), (55,199), (56,97),
       (57,201), (58,93), (59,105), (60,102), (61,111), (62,130), (63,124),
       (64,121), (65,129), (66,115), (67,149), (68,107), (69,152), (70,128),
       (71,147), (72,189), (73,101), (74,103), (75,173), (76,133), (77,114),
       (78,158), (79,136), (80,126), (81,138), (82,169), (83,131), (84,176),
       (85,127), (86,98), (87,156), (88,119), (89,140), (90,92), (91,99)] 204 205
  | 85 => additivePlan 
      [(8,141), (9,138), (10,183), (11,250), (12,110), (13,143), (14,230),
       (15,196), (16,126), (17,103), (18,229), (19,224), (20,225), (21,220),
       (22,237), (23,228), (24,105), (25,235), (26,182), (27,219), (28,234),
       (29,125), (30,222), (31,209), (32,206), (33,194), (34,223), (35,117),
       (36,97), (37,195), (38,98), (39,145), (40,131), (41,151), (42,132),
       (43,107), (44,95), (45,186), (46,119), (47,108), (48,159), (49,104),
       (50,160), (51,213), (52,111), (53,109), (54,164), (55,144), (56,124),
       (57,198), (58,88), (59,113), (60,157), (61,115), (62,201), (63,170),
       (64,94), (65,96), (66,173), (67,175), (68,168), (69,128), (70,188),
       (71,185), (72,106), (73,93), (74,140), (75,112), (76,177), (77,102),
       (78,137), (79,169), (80,123), (81,135), (82,99), (83,121), (84,118),
       (85,127), (86,114), (87,167), (89,116), (90,100), (91,130), (92,134),
       (101,148)] 189 191
  | 86 => additivePlan 
      [(8,108), (9,258), (10,120), (11,159), (12,124), (13,132), (14,211),
       (15,241), (16,249), (17,220), (18,103), (19,199), (20,230), (21,227),
       (22,224), (23,94), (24,219), (25,112), (26,105), (27,236), (28,125),
       (29,232), (30,141), (31,190), (32,68), (33,196), (34,194), (35,104),
       (36,204), (37,186), (38,147), (39,208), (40,111), (41,113), (42,119),
       (43,134), (44,209), (45,97), (46,188), (47,133), (48,127), (49,138),
       (50,155), (51,115), (52,148), (53,114), (54,128), (55,126), (56,183),
       (57,178), (58,158), (59,201), (60,143), (61,184), (62,95), (63,99),
       (64,96), (65,152), (66,156), (67,146), (69,197), (70,144), (71,135),
       (72,140), (73,189), (74,164), (75,169), (76,179), (77,149), (78,98),
       (79,163), (80,118), (81,129), (82,109), (83,168), (84,123), (85,172),
       (86,173), (87,106), (88,107), (89,165), (90,174), (91,101), (92,110),
       (93,122), (102,150)] 231 233
  | 88 => additivePlan 
      [(8,104), (9,99), (10,111), (11,103), (12,190), (13,255), (14,195),
       (15,110), (16,253), (17,245), (18,242), (19,239), (20,236), (21,251),
       (22,230), (23,227), (24,122), (25,222), (26,220), (27,217), (28,151),
       (29,119), (30,210), (31,130), (32,211), (33,107), (34,200), (35,197),
       (36,218), (37,192), (38,233), (39,187), (40,156), (41,96), (42,135),
       (43,117), (44,113), (45,120), (46,118), (47,168), (48,102), (49,132),
       (50,126), (51,101), (52,141), (53,155), (54,149), (55,182), (56,214),
       (57,147), (58,183), (59,139), (60,128), (61,167), (62,123), (63,100),
       (64,159), (65,97), (66,158), (67,124), (68,145), (69,138), (70,131),
       (71,178), (72,127), (73,143), (74,98), (75,173), (76,136), (77,129),
       (78,153), (79,115), (80,109), (81,154), (82,184), (83,142), (84,180),
       (85,134), (86,171), (87,186), (88,133), (89,116), (90,169), (91,174),
       (92,175), (93,170), (94,144), (95,166)] 105 106
  | 89 => additivePlan 
      [(8,253), (9,217), (10,214), (11,265), (12,256), (13,238), (14,110),
       (15,186), (16,102), (17,97), (18,239), (19,132), (20,240), (21,237),
       (22,135), (23,119), (24,101), (25,242), (26,221), (27,139), (28,127),
       (29,105), (30,213), (31,241), (32,203), (33,98), (34,215), (35,141),
       (36,210), (37,108), (38,225), (39,120), (40,140), (41,230), (42,122),
       (43,126), (44,152), (45,99), (46,153), (47,212), (48,174), (49,113),
       (50,220), (51,137), (52,130), (53,149), (54,133), (55,178), (56,192),
       (57,147), (58,171), (59,193), (60,172), (61,205), (62,156), (63,100),
       (64,170), (65,190), (66,107), (67,197), (68,206), (69,129), (70,158),
       (71,106), (72,136), (73,138), (74,111), (75,109), (76,160), (77,104),
       (78,117), (79,128), (80,143), (81,146), (82,112), (83,148), (84,189),
       (85,115), (86,168), (87,175), (88,103), (89,161), (90,179), (91,154),
       (92,183), (93,116), (94,150), (95,121), (96,123)] 165 167
  | 90 => additivePlan 
      [(8,251), (9,234), (10,256), (11,262), (12,107), (13,134), (14,254),
       (15,141), (16,143), (17,258), (18,228), (19,136), (20,158), (21,123),
       (22,250), (23,253), (24,106), (25,227), (26,241), (27,142), (28,161),
       (29,157), (30,207), (31,102), (32,233), (33,99), (34,103), (35,100),
       (36,138), (37,111), (38,139), (39,160), (40,230), (41,149), (42,194),
       (43,108), (44,182), (45,71), (46,218), (47,184), (48,176), (49,162),
       (50,205), (51,206), (52,222), (53,101), (54,225), (55,185), (56,164),
       (57,212), (58,140), (59,180), (60,131), (61,183), (62,167), (63,110),
       (64,124), (65,170), (66,153), (67,165), (68,203), (69,145), (70,105),
       (72,115), (73,120), (74,171), (75,122), (76,166), (77,125), (78,200),
       (79,168), (80,181), (81,98), (82,195), (83,109), (84,126), (85,163),
       (86,127), (87,117), (88,150), (89,112), (90,118), (91,172), (92,104),
       (93,128), (94,129), (95,121), (96,113), (97,152), (114,146)] 215 217
  | 92 => additivePlan 
      [(8,265), (9,177), (10,103), (11,149), (12,173), (13,248), (14,237),
       (15,244), (16,250), (17,222), (18,238), (19,106), (20,226), (21,214),
       (22,252), (23,127), (24,225), (25,110), (26,116), (27,121), (28,255),
       (29,234), (30,193), (31,247), (32,192), (33,132), (34,104), (35,112),
       (36,107), (37,174), (38,145), (39,229), (40,119), (41,154), (42,243),
       (43,188), (44,198), (45,111), (46,233), (47,114), (48,182), (49,115),
       (50,120), (51,101), (52,139), (53,200), (54,155), (55,126), (56,146),
       (57,122), (58,118), (59,109), (60,204), (61,201), (62,215), (63,157),
       (64,108), (65,102), (66,216), (67,178), (68,212), (69,206), (70,140),
       (71,137), (72,169), (73,197), (74,166), (75,144), (76,151), (77,199),
       (78,189), (79,153), (80,133), (81,124), (82,136), (83,134), (84,123),
       (85,184), (86,117), (87,171), (88,196), (89,105), (90,100), (91,163),
       (92,180), (93,128), (94,187), (95,141), (96,175), (97,131), (98,162),
       (99,158)] 129 130
  | 93 => additivePlan 
      [(8,229), (9,115), (10,147), (11,234), (12,111), (13,131), (14,241),
       (15,272), (16,129), (17,240), (18,128), (19,198), (20,130), (21,263),
       (22,264), (23,113), (24,223), (25,236), (26,250), (27,256), (28,114),
       (29,210), (30,249), (31,222), (32,132), (33,105), (34,118), (35,242),
       (36,103), (37,158), (38,141), (39,143), (40,185), (41,134), (42,107),
       (43,126), (44,140), (45,110), (46,135), (47,119), (48,214), (49,197),
       (50,171), (51,227), (52,121), (53,167), (54,148), (55,108), (56,174),
       (57,104), (58,180), (59,216), (60,211), (61,183), (62,206), (63,102),
       (64,194), (65,153), (66,208), (67,159), (68,199), (69,219), (70,215),
       (71,172), (72,176), (73,162), (74,177), (75,117), (76,156), (77,151),
       (78,125), (79,186), (80,189), (81,201), (82,178), (83,187), (84,196),
       (85,188), (86,168), (87,106), (88,112), (89,101), (90,191), (91,122),
       (92,120), (93,116), (94,137), (95,109), (96,170), (97,127), (98,154),
       (99,160), (100,133)] 205 207
  | 94 => additivePlan 
      [(8,118), (9,264), (10,103), (11,111), (12,271), (14,249), (16,272),
       (17,211), (18,266), (19,104), (20,232), (21,169), (22,102), (23,116),
       (24,107), (25,137), (26,117), (27,178), (28,105), (29,164), (30,135),
       (31,256), (32,233), (33,108), (34,208), (35,210), (36,168), (37,220),
       (38,202), (39,250), (40,120), (41,148), (42,185), (43,215), (44,115),
       (45,151), (46,229), (47,130), (48,127), (49,125), (50,166), (51,226),
       (52,128), (53,114), (54,197), (55,236), (56,182), (57,191), (58,154),
       (59,188), (60,199), (61,183), (62,161), (63,218), (64,170), (65,217),
       (66,158), (67,109), (68,145), (69,110), (70,206), (71,150), (72,142),
       (73,194), (74,156), (75,203), (76,192), (77,132), (78,153), (79,181),
       (80,200), (81,106), (82,173), (83,186), (84,195), (85,201), (86,149),
       (87,152), (88,134), (89,157), (90,163), (91,171), (92,198), (93,144),
       (94,147), (95,112), (96,129), (97,146), (98,172), (99,155), (100,119),
       (101,184), (121,140), (136,138)] 13 15
  | 97 => additivePlan 
      [(8,152), (9,258), (10,145), (11,289), (12,261), (13,165), (14,269),
       (15,116), (16,271), (17,263), (18,141), (20,127), (22,246), (23,222),
       (24,111), (25,143), (26,270), (27,207), (28,109), (29,133), (30,227),
       (31,140), (32,110), (33,146), (34,230), (35,149), (36,120), (37,214),
       (38,202), (39,144), (40,130), (41,150), (42,173), (43,181), (44,241),
       (45,232), (46,118), (47,209), (48,238), (49,186), (50,243), (51,223),
       (52,151), (53,239), (54,212), (55,244), (56,129), (57,219), (58,163),
       (59,236), (60,189), (61,229), (62,105), (63,216), (64,195), (65,182),
       (66,138), (67,123), (68,174), (69,225), (70,122), (71,217), (72,108),
       (73,187), (74,208), (75,113), (76,124), (77,154), (78,177), (79,193),
       (80,218), (81,169), (82,119), (83,198), (84,115), (85,121), (86,125),
       (87,175), (88,132), (89,107), (90,194), (91,114), (92,161), (93,172),
       (94,197), (95,157), (96,117), (97,136), (98,128), (99,176), (100,148),
       (101,153), (102,126), (103,134), (104,106), (112,166), (139,158)] 19 21
  | 98 => additivePlan 
      [(8,272), (9,175), (10,188), (11,289), (12,287), (13,174), (14,262),
       (15,118), (16,250), (17,275), (18,277), (19,269), (20,248), (21,263),
       (22,129), (23,186), (24,132), (25,130), (26,134), (27,247), (28,110),
       (29,147), (30,182), (31,123), (32,235), (33,191), (34,259), (35,106),
       (36,225), (37,121), (38,240), (39,193), (40,145), (41,181), (42,229),
       (43,124), (44,109), (45,245), (46,125), (47,251), (48,246), (49,116),
       (50,149), (51,204), (52,159), (53,233), (54,219), (55,115), (56,172),
       (57,169), (58,195), (59,107), (60,192), (61,117), (62,128), (63,114),
       (64,119), (65,237), (66,194), (67,143), (68,197), (69,120), (70,173),
       (71,230), (72,135), (73,218), (74,196), (75,161), (76,206), (77,136),
       (78,179), (79,144), (80,137), (81,146), (82,221), (83,131), (84,201),
       (85,164), (86,148), (87,113), (88,127), (89,150), (90,152), (91,111),
       (92,205), (93,203), (94,162), (95,163), (96,168), (97,157), (98,122),
       (99,139), (100,108), (101,140), (102,142), (103,180), (104,112), (105,126)] 279 281
  | 101 => additivePlan 
      [(8,110), (9,176), (10,298), (11,140), (12,277), (13,253), (14,280),
       (15,175), (16,234), (17,113), (18,274), (19,123), (20,270), (21,150),
       (22,145), (23,281), (24,134), (25,144), (26,121), (27,126), (28,219),
       (29,282), (30,116), (31,212), (32,252), (33,122), (34,165), (35,156),
       (36,125), (37,246), (38,224), (39,254), (40,259), (41,127), (42,255),
       (43,114), (44,256), (45,137), (46,223), (47,162), (48,227), (49,216),
       (50,179), (51,160), (52,249), (53,177), (54,237), (55,193), (56,215),
       (57,231), (58,203), (59,174), (60,112), (61,225), (62,166), (63,129),
       (64,109), (65,244), (66,239), (67,120), (68,133), (69,141), (70,240),
       (71,143), (72,213), (73,115), (74,189), (75,232), (76,200), (77,128),
       (78,218), (79,117), (80,178), (81,186), (82,154), (83,119), (84,136),
       (85,194), (86,217), (87,181), (88,138), (89,132), (90,148), (91,204),
       (92,149), (93,180), (94,163), (95,183), (96,206), (97,111), (98,124),
       (99,152), (100,164), (101,159), (102,170), (103,184), (104,131), (105,207),
       (106,139), (107,135), (108,198)] 195 197
  | 102 => additivePlan 
      [(8,191), (9,284), (10,272), (11,267), (12,196), (13,166), (14,245),
       (15,243), (16,157), (17,287), (18,193), (19,135), (20,271), (21,280),
       (22,123), (23,121), (24,189), (25,277), (26,142), (27,131), (28,134),
       (29,122), (30,152), (31,265), (32,263), (33,128), (34,260), (35,216),
       (36,147), (37,192), (38,125), (39,261), (40,209), (41,133), (42,113),
       (43,240), (44,126), (45,140), (46,114), (47,139), (48,214), (49,256),
       (50,219), (51,222), (52,218), (53,239), (54,110), (55,255), (56,119),
       (57,112), (58,221), (59,244), (60,111), (61,250), (62,252), (63,203),
       (64,184), (65,132), (66,180), (67,207), (68,217), (69,237), (70,120),
       (71,167), (72,226), (73,235), (74,225), (75,201), (76,165), (77,159),
       (78,124), (79,228), (80,150), (81,153), (82,227), (83,137), (84,116),
       (85,172), (86,178), (87,146), (88,127), (89,115), (90,198), (91,177),
       (92,118), (93,188), (94,129), (95,194), (96,136), (97,156), (98,149),
       (99,176), (100,212), (101,130), (102,195), (103,187), (104,138), (105,181),
       (106,148), (107,117), (108,205), (109,206)] 141 143
  | 105 => additivePlan 
      [(8,149), (9,246), (10,308), (11,274), (12,124), (13,304), (14,306),
       (15,148), (16,138), (17,134), (18,156), (19,290), (20,199), (21,284),
       (22,158), (23,278), (24,276), (25,298), (26,120), (27,268), (28,213),
       (29,263), (30,261), (31,258), (32,143), (33,253), (34,121), (35,129),
       (36,140), (37,159), (38,139), (39,238), (40,235), (41,273), (42,230),
       (43,227), (44,162), (45,150), (46,122), (47,217), (48,245), (49,211),
       (50,165), (51,152), (52,267), (53,116), (54,249), (55,181), (56,209),
       (57,187), (58,225), (59,200), (60,250), (61,128), (62,171), (63,131),
       (64,183), (65,114), (66,186), (67,221), (68,142), (69,123), (70,135),
       (71,185), (72,125), (73,242), (74,237), (75,126), (76,115), (77,137),
       (78,144), (79,119), (80,232), (81,188), (82,220), (83,204), (84,240),
       (85,231), (86,208), (87,212), (88,160), (89,127), (90,161), (91,166),
       (92,170), (93,141), (94,172), (95,226), (96,132), (97,182), (98,184),
       (99,223), (100,118), (101,153), (102,178), (103,193), (104,167), (105,202),
       (106,207), (107,190), (108,173), (109,130), (110,133), (111,113), (112,117)] 145 147
  | 106 => additivePlan 
      [(8,257), (9,144), (10,172), (11,302), (12,303), (13,299), (14,238),
       (15,217), (16,282), (17,278), (18,195), (19,286), (20,260), (21,186),
       (22,247), (23,151), (24,292), (25,294), (26,149), (27,283), (28,276),
       (29,296), (30,148), (31,171), (32,249), (33,244), (34,134), (35,157),
       (36,164), (37,272), (38,285), (39,169), (40,251), (41,279), (42,266),
       (43,116), (44,274), (45,161), (46,268), (47,250), (48,263), (49,235),
       (50,127), (51,271), (52,131), (53,120), (54,194), (55,121), (56,114),
       (57,243), (58,145), (59,160), (60,246), (61,123), (62,135), (63,138),
       (64,126), (65,147), (66,241), (67,158), (68,119), (69,167), (70,140),
       (71,222), (72,218), (73,180), (74,142), (75,214), (76,245), (77,128),
       (78,152), (79,141), (80,129), (81,117), (82,188), (83,156), (84,189),
       (85,136), (86,240), (87,139), (88,179), (89,122), (90,185), (91,196),
       (92,162), (93,163), (94,143), (95,132), (96,231), (97,165), (98,166),
       (99,130), (100,133), (101,154), (102,199), (103,125), (104,155), (105,137),
       (106,118), (107,181), (108,115), (109,215), (110,124), (111,150), (112,146),
       (113,204)] 191 193
  | 109 => additivePlan 
      [(8,326), (9,213), (10,300), (11,259), (12,317), (13,260), (14,304),
       (15,290), (16,319), (17,296), (18,293), (19,283), (20,288), (21,315),
       (22,292), (23,133), (24,188), (25,193), (26,132), (27,123), (28,149),
       (29,203), (30,198), (31,138), (32,275), (33,202), (34,192), (35,295),
       (36,276), (37,215), (38,294), (39,238), (40,291), (41,153), (42,207),
       (43,278), (44,257), (45,151), (46,145), (47,143), (48,206), (49,146),
       (50,256), (51,120), (52,264), (53,122), (54,269), (55,125), (56,127),
       (57,267), (58,251), (59,230), (60,262), (61,121), (62,266), (63,208),
       (64,179), (65,181), (66,163), (67,119), (68,173), (69,142), (70,144),
       (71,139), (72,168), (73,136), (74,174), (75,130), (76,124), (77,154),
       (78,126), (79,219), (80,199), (81,216), (82,152), (83,201), (84,197),
       (85,140), (86,131), (87,233), (88,165), (89,148), (90,155), (91,159),
       (92,147), (93,162), (94,129), (95,166), (96,184), (97,236), (98,160),
       (99,164), (100,185), (101,167), (102,172), (103,141), (104,161), (105,220),
       (106,221), (107,117), (108,178), (109,118), (110,189), (111,176), (112,170),
       (113,134), (114,128), (115,157), (116,187)] 135 137
  | 113 => additivePlan 
      [(8,183), (9,152), (10,334), (11,325), (12,136), (13,292), (14,321),
       (15,300), (16,291), (17,314), (18,320), (19,328), (20,160), (21,319),
       (22,175), (23,293), (24,273), (25,299), (26,270), (27,162), (28,276),
       (29,147), (30,164), (31,165), (32,254), (33,154), (34,167), (35,155),
       (36,146), (37,252), (38,131), (39,272), (40,168), (41,130), (42,259),
       (43,245), (44,122), (45,235), (46,139), (47,127), (48,278), (49,121),
       (50,263), (51,156), (52,232), (53,124), (54,229), (55,240), (56,267),
       (57,157), (58,236), (59,231), (60,128), (61,226), (62,163), (63,181),
       (64,282), (65,220), (66,215), (67,179), (68,132), (69,195), (70,248),
       (71,277), (72,126), (73,202), (74,265), (75,193), (76,203), (77,172),
       (78,224), (79,266), (80,153), (81,227), (82,192), (83,186), (84,178),
       (85,173), (86,151), (87,184), (88,129), (89,209), (90,140), (91,143),
       (92,158), (93,210), (94,239), (95,133), (96,221), (97,159), (98,125),
       (99,123), (100,141), (101,211), (102,145), (103,206), (104,238), (105,137),
       (106,204), (107,199), (108,219), (109,134), (110,150), (111,144), (112,149),
       (113,138), (114,216), (115,142), (116,213), (117,205), (118,135), (119,218),
       (120,212)] 341 343
  | _ => ⟨[], [], []⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem longChecked :
    ∀ t : Fin 114, 10 < t.val → bounded 7 t.val → Checked (longPlan t.val) 0 t.val 0 2 := by
  decide +kernel

private theorem longCertificate (t : ℕ) (large : 10 < t) (within : bounded 7 t) :
    Certificate 0 7 t 0 2 := by
  have cap : t < 114 := by
    simp only [bounded, seed] at within
    split_ifs at within <;> omega
  exact certificate (longChecked ⟨t, cap⟩ large within)

private def maxBaseSquares (t : ℕ) : ℕ :=
  if t = 0 then 0 else if t ≤ 2 then 2 else 1

private def baseHams (t q : ℕ) : ℕ :=
  if t = 0 then 2
  else if q = 0 then
    if t ≤ 2 then 8 else if t ≤ 6 then 6 else 4
  else if q = 1 ∧ t ≤ 2 then 4 else 2

/-- Difference partitions valid for every even order with the displayed jumps below the diameter. -/
private def uniformPlan : ℕ → ℕ → MixedPlan
  | 0, 0 => ⟨[], [], [⟨8,9⟩]⟩
  | 1, 0 => ⟨[⟨8,10,18⟩], [], [⟨12,13⟩, ⟨14,15⟩, ⟨16,17⟩, ⟨9,11⟩]⟩
  | 1, 1 => ⟨[⟨8,9,17⟩], [⟨12,18,14,16⟩], [⟨10,11⟩, ⟨13,15⟩]⟩
  | 1, 2 => ⟨[⟨8,9,17⟩], [⟨10,20,12,18⟩, ⟨11,19,14,16⟩], [⟨13,15⟩]⟩
  | 2, 0 => ⟨[⟨8,10,18⟩, ⟨9,11,20⟩], [], [⟨14,15⟩, ⟨16,17⟩, ⟨12,13⟩, ⟨19,21⟩]⟩
  | 2, 1 => ⟨[⟨10,11,21⟩, ⟨8,12,20⟩], [⟨9,18,13,14⟩], [⟨17,19⟩, ⟨15,16⟩]⟩
  | 2, 2 => ⟨[⟨9,13,22⟩, ⟨8,12,20⟩], [⟨16,23,18,21⟩, ⟨10,15,11,14⟩], [⟨17,19⟩]⟩
  | 3, 0 => ⟨[⟨8,13,21⟩, ⟨9,11,20⟩, ⟨10,12,22⟩], [], [⟨16,17⟩, ⟨14,15⟩, ⟨18,19⟩]⟩
  | 3, 1 => ⟨[⟨9,13,22⟩, ⟨8,12,20⟩, ⟨10,11,21⟩], [⟨16,19,17,18⟩], [⟨14,15⟩]⟩
  | 4, 0 =>
      ⟨[⟨9,11,20⟩, ⟨12,13,25⟩, ⟨10,14,24⟩, ⟨8,15,23⟩],
       [], [⟨18,19⟩, ⟨16,17⟩, ⟨21,22⟩]⟩
  | 4, 1 => ⟨[⟨8,17,25⟩, ⟨10,14,24⟩, ⟨9,13,22⟩, ⟨11,12,23⟩], [⟨15,19,16,18⟩], [⟨20,21⟩]⟩
  | 5, 0 =>
      ⟨[⟨9,11,20⟩, ⟨8,16,24⟩, ⟨10,17,27⟩, ⟨12,14,26⟩, ⟨13,15,28⟩],
       [], [⟨18,19⟩, ⟨21,22⟩, ⟨23,25⟩]⟩
  | 5, 1 =>
      ⟨[⟨12,16,28⟩, ⟨8,11,19⟩, ⟨9,17,26⟩, ⟨10,15,25⟩, ⟨13,14,27⟩],
       [⟨18,24,20,22⟩], [⟨21,23⟩]⟩
  | 6, 0 =>
      ⟨[⟨11,13,24⟩, ⟨8,20,28⟩, ⟨12,18,30⟩, ⟨10,21,31⟩, ⟨9,16,25⟩, ⟨14,15,29⟩],
       [], [⟨22,23⟩, ⟨17,19⟩, ⟨26,27⟩]⟩
  | 6, 1 =>
      ⟨[⟨15,16,31⟩, ⟨11,19,30⟩, ⟨8,13,21⟩, ⟨9,14,23⟩, ⟨10,18,28⟩, ⟨12,17,29⟩],
       [⟨20,26,22,24⟩], [⟨25,27⟩]⟩
  | 7, 0 =>
      ⟨[⟨12,14,26⟩, ⟨11,16,27⟩, ⟨15,17,32⟩, ⟨13,18,31⟩, ⟨8,21,29⟩, ⟨10,20,30⟩, ⟨9,19,28⟩],
       [], [⟨24,25⟩, ⟨22,23⟩]⟩
  | 7, 1 =>
      ⟨[⟨9,17,26⟩, ⟨8,20,28⟩, ⟨13,14,27⟩, ⟨15,16,31⟩, ⟨11,19,30⟩, ⟨12,21,33⟩, ⟨10,22,32⟩],
       [⟨18,34,23,29⟩], [⟨24,25⟩]⟩
  | 8, 0 =>
      ⟨[⟨8,20,28⟩, ⟨12,14,26⟩, ⟨13,17,30⟩, ⟨15,18,33⟩, ⟨16,19,35⟩, ⟨10,24,34⟩, ⟨9,22,31⟩, ⟨11,21,32⟩],
       [], [⟨27,29⟩, ⟨23,25⟩]⟩
  | 8, 1 =>
      ⟨[⟨14,18,32⟩, ⟨13,17,30⟩, ⟨9,22,31⟩, ⟨12,16,28⟩, ⟨10,19,29⟩, ⟨15,21,36⟩, ⟨11,23,34⟩, ⟨8,27,35⟩],
       [⟨20,37,24,33⟩], [⟨25,26⟩]⟩
  | 9, 0 =>
      ⟨[⟨9,28,37⟩, ⟨16,22,38⟩, ⟨8,26,34⟩, ⟨10,17,27⟩, ⟨15,18,33⟩, ⟨14,21,35⟩, ⟨13,19,32⟩, ⟨11,20,31⟩, ⟨12,24,36⟩],
       [], [⟨29,30⟩, ⟨23,25⟩]⟩
  | 9, 1 =>
      ⟨[⟨10,22,32⟩, ⟨14,19,33⟩, ⟨9,18,27⟩, ⟨15,20,35⟩, ⟨8,17,25⟩, ⟨16,21,37⟩, ⟨11,28,39⟩, ⟨12,26,38⟩, ⟨13,23,36⟩],
       [⟨24,40,30,34⟩], [⟨29,31⟩]⟩
  | 10, 0 =>
      ⟨[⟨10,24,34⟩, ⟨9,23,32⟩, ⟨15,22,37⟩, ⟨12,16,28⟩, ⟨13,26,39⟩, ⟨19,21,40⟩, ⟨18,20,38⟩, ⟨11,30,41⟩, ⟨14,17,31⟩, ⟨8,25,33⟩],
       [], [⟨35,36⟩, ⟨27,29⟩]⟩
  | 10, 1 =>
      ⟨[⟨11,23,34⟩, ⟨9,27,36⟩, ⟨14,26,40⟩, ⟨13,28,41⟩, ⟨20,22,42⟩, ⟨15,17,32⟩, ⟨12,25,37⟩, ⟨10,19,29⟩, ⟨8,30,38⟩, ⟨18,21,39⟩],
       [⟨16,43,24,35⟩], [⟨31,33⟩]⟩
  | _, _ => ⟨[], [], []⟩

/-- Difference partitions using the order in a triangle sum or a coprimality test. -/
private def fixedPlan : ℕ → ℕ → ℕ → MixedPlan
  | 1, 0, 4 => ⟨[⟨8,10,12⟩], [], [⟨13,14⟩, ⟨9,11⟩]⟩
  | 1, 0, 5 => ⟨[⟨8,10,14⟩], [], [⟨12,13⟩, ⟨9,15⟩, ⟨11,0⟩]⟩
  | 1, 0, 6 => ⟨[⟨8,10,16⟩], [], [⟨12,13⟩, ⟨14,15⟩, ⟨9,0⟩, ⟨11,0⟩]⟩
  | 1, 0, 7 => ⟨[⟨8,12,16⟩], [], [⟨13,14⟩, ⟨15,17⟩, ⟨9,10⟩, ⟨11,0⟩]⟩
  | 1, 1, 2 => ⟨[⟨8,12,14⟩], [⟨10,16,11,15⟩], [⟨9,13⟩]⟩
  | 1, 1, 3 => ⟨[⟨10,12,14⟩], [⟨8,16,9,15⟩], [⟨11,0⟩, ⟨13,0⟩, ⟨17,0⟩]⟩
  | 2, 0, 2 => ⟨[⟨9,11,12⟩, ⟨8,10,14⟩], [], [⟨13,0⟩, ⟨15,0⟩]⟩
  | 2, 0, 3 => ⟨[⟨8,10,16⟩, ⟨9,11,14⟩], [], [⟨12,13⟩, ⟨15,0⟩]⟩
  | 2, 0, 4 => ⟨[⟨10,12,14⟩, ⟨8,13,15⟩], [], [⟨16,17⟩, ⟨9,11⟩]⟩
  | 2, 0, 5 => ⟨[⟨11,13,14⟩, ⟨10,12,16⟩], [], [⟨17,18⟩, ⟨8,9⟩, ⟨15,0⟩]⟩
  | 2, 0, 6 => ⟨[⟨9,15,16⟩, ⟨8,14,18⟩], [], [⟨10,11⟩, ⟨12,13⟩, ⟨17,19⟩]⟩
  | 2, 0, 7 => ⟨[⟨11,14,17⟩, ⟨10,12,20⟩], [], [⟨15,16⟩, ⟨18,19⟩, ⟨8,9⟩, ⟨13,0⟩]⟩
  | 2, 1, 2 => ⟨[⟨8,9,17⟩, ⟨10,14,16⟩], [⟨11,19,12,18⟩], [⟨13,15⟩]⟩
  | 2, 1, 3 => ⟨[⟨11,12,19⟩, ⟨8,10,18⟩], [⟨9,20,13,16⟩], [⟨14,15⟩, ⟨17,0⟩]⟩
  | 3, 0, 2 => ⟨[⟨9,11,18⟩, ⟨8,13,17⟩, ⟨10,12,16⟩], [], [⟨14,15⟩]⟩
  | 3, 0, 3 => ⟨[⟨10,14,16⟩, ⟨9,13,18⟩, ⟨8,15,17⟩], [], [⟨11,12⟩, ⟨19,0⟩]⟩
  | 3, 0, 4 => ⟨[⟨12,14,16⟩, ⟨9,13,20⟩, ⟨8,15,19⟩], [], [⟨10,11⟩, ⟨17,18⟩]⟩
  | 3, 0, 5 => ⟨[⟨11,14,19⟩, ⟨10,13,21⟩, ⟨8,12,20⟩], [], [⟨17,18⟩, ⟨15,16⟩, ⟨9,0⟩]⟩
  | 4, 0, 2 => ⟨[⟨11,14,19⟩, ⟨10,13,21⟩, ⟨8,12,20⟩, ⟨9,17,18⟩], [], [⟨15,16⟩]⟩
  | 4, 0, 3 => ⟨[⟨8,14,22⟩, ⟨12,16,18⟩, ⟨11,15,20⟩, ⟨9,10,19⟩], [], [⟨13,0⟩, ⟨17,21⟩]⟩
  | 4, 0, 4 => ⟨[⟨11,14,23⟩, ⟨12,15,21⟩, ⟨9,13,22⟩, ⟨8,10,18⟩], [], [⟨16,17⟩, ⟨19,20⟩]⟩
  | 4, 0, 5 =>
      ⟨[⟨10,16,24⟩, ⟨14,17,19⟩, ⟨12,18,20⟩, ⟨8,15,23⟩],
       [], [⟨21,22⟩, ⟨9,13⟩, ⟨11,0⟩]⟩
  | 5, 0, 2 => ⟨[⟨12,16,22⟩, ⟨13,17,20⟩, ⟨10,14,24⟩, ⟨8,15,23⟩, ⟨11,18,21⟩], [], [⟨9,19⟩]⟩
  | 5, 0, 3 =>
      ⟨[⟨12,16,24⟩, ⟨13,18,21⟩, ⟨8,14,22⟩, ⟨15,17,20⟩, ⟨9,10,19⟩],
       [], [⟨11,0⟩, ⟨23,25⟩]⟩
  | 5, 0, 4 =>
      ⟨[⟨16,18,20⟩, ⟨9,19,26⟩, ⟨8,22,24⟩, ⟨10,11,21⟩, ⟨14,15,25⟩],
       [], [⟨12,13⟩, ⟨17,23⟩]⟩
  | 5, 0, 5 =>
      ⟨[⟨11,16,27⟩, ⟨12,14,26⟩, ⟨8,23,25⟩, ⟨10,22,24⟩, ⟨15,20,21⟩],
       [], [⟨17,18⟩, ⟨9,0⟩, ⟨13,19⟩]⟩
  | 6, 0, 2 =>
      ⟨[⟨16,17,23⟩, ⟨11,18,27⟩, ⟨8,22,26⟩, ⟨10,14,24⟩, ⟨15,20,21⟩, ⟨12,19,25⟩],
       [], [⟨9,0⟩, ⟨13,0⟩]⟩
  | 6, 0, 3 =>
      ⟨[⟨9,16,25⟩, ⟨14,20,24⟩, ⟨8,18,26⟩, ⟨17,19,22⟩, ⟨13,15,28⟩, ⟨10,21,27⟩],
       [], [⟨11,12⟩, ⟨23,0⟩]⟩
  | 6, 0, 4 =>
      ⟨[⟨13,16,29⟩, ⟨9,12,21⟩, ⟨15,20,25⟩, ⟨8,10,18⟩, ⟨14,22,24⟩, ⟨11,17,28⟩],
       [], [⟨26,27⟩, ⟨19,0⟩, ⟨23,0⟩]⟩
  | 6, 0, 5 =>
      ⟨[⟨14,16,30⟩, ⟨12,22,28⟩, ⟨18,20,24⟩, ⟨8,19,27⟩, ⟨10,23,29⟩, ⟨11,15,26⟩],
       [], [⟨9,21⟩, ⟨13,25⟩, ⟨17,0⟩]⟩
  | 7, 0, 2 =>
      ⟨[⟨16,18,28⟩, ⟨9,20,29⟩, ⟨8,24,30⟩, ⟨10,11,21⟩, ⟨12,23,27⟩, ⟨15,22,25⟩, ⟨17,19,26⟩],
       [], [⟨13,14⟩]⟩
  | 7, 0, 3 =>
      ⟨[⟨13,18,31⟩, ⟨14,22,28⟩, ⟨8,12,20⟩, ⟨11,23,30⟩, ⟨16,21,27⟩, ⟨9,17,26⟩, ⟨10,19,29⟩],
       [], [⟨24,25⟩, ⟨15,0⟩]⟩
  | 8, 0, 2 =>
      ⟨[⟨16,24,28⟩, ⟨14,25,29⟩, ⟨9,26,33⟩, ⟨10,22,32⟩, ⟨8,15,23⟩, ⟨18,19,31⟩, ⟨13,17,30⟩, ⟨20,21,27⟩],
       [], [⟨11,12⟩]⟩
  | 8, 0, 3 =>
      ⟨[⟨16,17,33⟩, ⟨11,13,24⟩, ⟨22,23,25⟩, ⟨12,14,26⟩, ⟨15,21,34⟩, ⟨8,30,32⟩, ⟨10,18,28⟩, ⟨19,20,31⟩],
       [], [⟨9,27⟩, ⟨29,0⟩]⟩
  | 9, 0, 2 =>
      ⟨[⟨12,16,28⟩, ⟨19,20,35⟩, ⟨22,25,27⟩, ⟨8,30,36⟩, ⟨14,26,34⟩, ⟨18,23,33⟩, ⟨9,15,24⟩, ⟨10,21,31⟩, ⟨13,29,32⟩],
       [], [⟨11,17⟩]⟩
  | 9, 0, 3 =>
      ⟨[⟨8,16,24⟩, ⟨14,18,32⟩, ⟨23,26,27⟩, ⟨13,28,35⟩, ⟨11,31,34⟩, ⟨12,25,37⟩, ⟨21,22,33⟩, ⟨10,30,36⟩, ⟨9,20,29⟩],
       [], [⟨17,19⟩, ⟨15,0⟩]⟩
  | 10, 0, 2 =>
      ⟨[⟨11,16,27⟩, ⟨10,28,38⟩, ⟨8,18,26⟩, ⟨21,29,30⟩, ⟨20,25,35⟩, ⟨12,22,34⟩, ⟨17,19,36⟩, ⟨9,14,23⟩, ⟨13,24,37⟩, ⟨15,32,33⟩],
       [], [⟨31,39⟩]⟩
  | 10, 0, 3 =>
      ⟨[⟨16,28,38⟩, ⟨12,18,30⟩, ⟨9,20,29⟩, ⟨15,25,40⟩, ⟨8,13,21⟩, ⟨11,34,37⟩, ⟨24,26,32⟩, ⟨10,33,39⟩, ⟨14,17,31⟩, ⟨19,27,36⟩],
       [], [⟨22,23⟩, ⟨35,0⟩]⟩
  | _, _, _ => ⟨[], [], []⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniformChecked :
    ∀ (t : Fin 11) (q : Fin 3), q.val ≤ maxBaseSquares t.val →
      Checked (uniformPlan t.val q.val) 0 t.val q.val (baseHams t.val q.val) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem fixedChecked :
    ∀ (t : Fin 11) (q : Fin 2) (h : Fin 8), 2 ≤ h.val → h.val < baseHams t.val q.val →
      (t.val = 1 ∧ q.val = 0 → 4 ≤ h.val) →
      Checked (fixedPlan t.val q.val h.val) (2 * (7+3*t.val+4*q.val+h.val+1))
        t.val q.val h.val := by
  decide +kernel

open SimpleGraph

private theorem small {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (t q h : ℕ)
    (ht : t ≤ 10) (hh : 2 ≤ h) (total : 7+3*t+4*q+h=n/2-1)
    (exception : t = 1 ∧ q = 0 → 4 ≤ h) :
    ExtendsCirculant n 7 (bulk n t q 0 h) := by
  let a := min q (maxBaseSquares t)
  have ale : a ≤ maxBaseSquares t := min_le_right ..
  have aq : a ≤ q := min_le_left ..
  have acap : a < 3 := by
    unfold maxBaseSquares at ale
    split_ifs at ale <;> omega
  by_cases enough : baseHams t a ≤ h
  · have base : Certificate 0 7 t a (baseHams t a) :=
      certificate (uniformChecked ⟨t, by omega⟩ ⟨a, acap⟩ ale)
    have hpos : 2 ≤ baseHams t a := by
      unfold baseHams
      split_ifs <;> omega
    exact Certificate.complete even hn (Or.inl rfl) base aq enough total (by omega)
  have full : baseHams t (maxBaseSquares t) = 2 := by
    by_cases zero : t = 0
    · simp [baseHams, zero]
    by_cases few : t ≤ 2 <;> simp [baseHams, maxBaseSquares, zero, few]
  have eq : a = q := by
    by_cases qsmall : q ≤ maxBaseSquares t
    · exact min_eq_left qsmall
    · have cap : a = maxBaseSquares t := min_eq_right (by omega)
      rw [cap, full] at enough
      omega
  rw [eq] at enough
  have qcap : q < 2 := by
    unfold baseHams at enough
    split_ifs at enough <;> omega
  have hcap : h < 8 := by
    unfold baseHams at enough
    split_ifs at enough <;> omega
  have order : 2*(7+3*t+4*q+h+1) = n := by
    obtain ⟨m, hm⟩ := even
    omega
  have strict : h < baseHams t q := Nat.lt_of_not_ge enough
  have base : Certificate (2 * (7+3*t+4*q+h+1)) 7 t q h :=
    certificate (fixedChecked ⟨t, by omega⟩ ⟨q, qcap⟩ ⟨h, hcap⟩ hh strict exception)
  exact Certificate.complete even hn (Or.inr order) base le_rfl le_rfl total (by omega)

theorem solve {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (t q h : ℕ)
    (hh : 2 ≤ h) (total : 7+3*t+4*q+h=n/2-1)
    (exception : t = 1 ∧ q = 0 → 4 ≤ h) :
    ExtendsCirculant n 7 (bulk n t q 0 h) := by
  by_cases large : 10 < t
  · exact Certificate.complete even hn (Or.inl rfl)
      (large_certificate (w := 7) (by decide) (by decide) longCertificate (by omega))
      (Nat.zero_le q) hh total (by omega)
  · exact small even hn t q h (by omega) hh total exception

end TwoHams.EvenMixed.WidthSeven

open SimpleGraph AlspachConjecture
open scoped Classical

theorem OMA.solution :
    OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1.H4]
  intro n even hn inst w t q h width hh total exc hard
  subst w
  apply TwoHams.EvenMixed.WidthSeven.solve even hn t q h hh total
  rintro ⟨rfl, rfl⟩
  have h2 : h ≠ 2 := by
    intro eq
    obtain ⟨m, hm⟩ := even
    exact exc ⟨by omega, rfl, rfl, eq⟩
  have h3 : h ≠ 3 := fun eq => hard.2.1 ⟨rfl, rfl, rfl, eq⟩
  omega
