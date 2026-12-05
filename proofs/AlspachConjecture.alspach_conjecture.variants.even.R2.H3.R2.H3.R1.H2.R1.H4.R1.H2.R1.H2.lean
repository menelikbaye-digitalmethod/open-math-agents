import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1

-- The same cycle decomposition is proved in the sibling reduction step
-- AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1.H2.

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

end TwoHams.MixedTable
end

/- EvenMixedReuse -/
section
namespace TwoHams.MixedTable
abbrev originalPrefix (_w t : ℕ) := prefix5 t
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

/- EvenMixedWidth5 -/
section
namespace TwoHams.EvenMixed.Width5

private def boundedPlan (t : ℕ) : MixedPlan := match t with
  | 7 => trade (MixedTable.originalPrefix 5 7) [0,1,2,3] [⟨5,18,23⟩,⟨9,15,24⟩,⟨8,14,22⟩,⟨7,20,27⟩] [⟨19,21⟩]
  | 8 => trade (MixedTable.originalPrefix 5 8) [0,1,2,3,5] [⟨5,19,24⟩,⟨11,15,26⟩,⟨7,20,27⟩,⟨8,22,30⟩,⟨9,12,21⟩] [⟨23,25⟩]
  | 16 => trade (MixedTable.originalPrefix 5 16) [2,8,12] [⟨14,18,32⟩,⟨24,29,53⟩,⟨8,30,38⟩] [⟨45,47⟩]
  | 20 => trade (MixedTable.originalPrefix 5 20) [4,14] [⟨28,37,65⟩,⟨10,20,30⟩] [⟨55,57⟩]
  | 32 => trade (MixedTable.originalPrefix 5 32) [2,15,23] [⟨46,54,100⟩,⟨8,21,29⟩,⟨38,64,102⟩] [⟨83,85⟩]
  | 44 => trade (MixedTable.originalPrefix 5 44) [1,31,36] [⟨7,80,87⟩,⟨37,68,105⟩,⟨42,82,124⟩] [⟨61,63⟩]
  | 48 => trade (MixedTable.originalPrefix 5 48) [16,23,43] [⟨29,84,113⟩,⟨49,78,127⟩,⟨22,64,86⟩] [⟨105,107⟩]
  | 52 => trade (MixedTable.originalPrefix 5 52) [30,33] [⟨36,104,140⟩,⟨39,63,102⟩] [⟨99,101⟩]
  | 60 => trade (MixedTable.originalPrefix 5 60) [19,25,52] [⟨31,102,133⟩,⟨25,106,131⟩,⟨58,100,158⟩] [⟨73,75⟩]
  | _ => MixedTable.originalPrefix 5 t

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem big (t : ℕ) (lo : 2*5-4<t) (bound : bounded 5 t) :
    Certificate 0 5 t 0 2 := by
  by_cases edit : t=7 ∨ t=8 ∨ t=16 ∨ t=20 ∨ t=32 ∨ t=44 ∨ t=48 ∨ t=52 ∨ t=60
  · refine ⟨boundedPlan t,MixedPlan.valid_of_check ?_,?_⟩ <;> rcases edit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have left : t=9 ∨ t=10 ∨ t=11 ∨ t=12 ∨ t=13 ∨ t=14 ∨ t=17 ∨ t=18 ∨ t=21 ∨ t=22 ∨ t=24 ∨ t=25 ∨ t=26 ∨ t=28 ∨ t=29 ∨ t=30 ∨ t=33 ∨ t=34 ∨ t=36 ∨ t=37 ∨ t=38 ∨ t=40 ∨ t=41 ∨ t=42 ∨ t=45 ∨ t=46 ∨ t=49 ∨ t=50 ∨ t=53 ∨ t=54 ∨ t=56 ∨ t=57 ∨ t=58 ∨ t=61 ∨ t=62 ∨ t=65 ∨ t=66 ∨ t=69 ∨ t=70 ∨ t=73 ∨ t=74 ∨ t=77 ∨ t=81 := by
      simp only [bounded,seed] at bound
      split_ifs at bound <;> omega
    refine ⟨MixedTable.originalPrefix 5 t,MixedPlan.valid_of_check ?_,?_⟩ <;> rcases left with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem c0_0_2_0 : Certificate 0 5 0 0 2 := by
  refine ⟨⟨[],[],[⟨5,7⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_4_0 : Certificate 0 5 1 0 4 := by
  refine ⟨⟨[⟨5,7,12⟩],[],[⟨8,9⟩,⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_1_2_0 : Certificate 0 5 1 1 2 := by
  refine ⟨⟨[⟨5,9,14⟩],[⟨7,13,8,12⟩],[⟨10,11⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_4_0 : Certificate 0 5 2 0 4 := by
  refine ⟨⟨[⟨5,9,14⟩,⟨7,8,15⟩],[],[⟨10,11⟩,⟨12,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_1_2_0 : Certificate 0 5 2 1 2 := by
  refine ⟨⟨[⟨5,12,17⟩,⟨7,8,15⟩],[⟨11,16,13,14⟩],[⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_4_0 : Certificate 0 5 3 0 4 := by
  refine ⟨⟨[⟨7,9,16⟩,⟨8,10,18⟩,⟨5,12,17⟩],[],[⟨14,15⟩,⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_1_2_0 : Certificate 0 5 3 1 2 := by
  refine ⟨⟨[⟨5,9,14⟩,⟨7,10,17⟩,⟨8,12,20⟩],[⟨15,19,16,18⟩],[⟨11,13⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_4_0 : Certificate 0 5 4 0 4 := by
  refine ⟨⟨[⟨7,9,16⟩,⟨5,13,18⟩,⟨8,12,20⟩,⟨10,11,21⟩],[],[⟨14,15⟩,⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_1_2_0 : Certificate 0 5 4 1 2 := by
  refine ⟨⟨[⟨5,17,22⟩,⟨9,14,23⟩,⟨7,13,20⟩,⟨8,10,18⟩],[⟨11,16,12,15⟩],[⟨19,21⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_4_0 : Certificate 0 5 5 0 4 := by
  refine ⟨⟨[⟨8,10,18⟩,⟨7,17,24⟩,⟨5,16,21⟩,⟨9,13,22⟩,⟨11,12,23⟩],[],[⟨19,20⟩,⟨14,15⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_1_2_0 : Certificate 0 5 5 1 2 := by
  refine ⟨⟨[⟨5,8,13⟩,⟨7,17,24⟩,⟨11,15,26⟩,⟨9,14,23⟩,⟨10,12,22⟩],[⟨16,25,20,21⟩],[⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_4_0 : Certificate 0 5 6 0 4 := by
  refine ⟨⟨[⟨8,12,20⟩,⟨7,15,22⟩,⟨10,17,27⟩,⟨5,16,21⟩,⟨9,14,23⟩,⟨11,13,24⟩],[],[⟨25,26⟩,⟨18,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_1_2_0 : Certificate 0 5 6 1 2 := by
  refine ⟨⟨[⟨5,10,15⟩,⟨7,19,26⟩,⟨8,9,17⟩,⟨12,16,28⟩,⟨11,18,29⟩,⟨13,14,27⟩],[⟨22,25,23,24⟩],[⟨20,21⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_2_22 : Certificate 22 5 1 0 2 := by
  refine ⟨⟨[⟨5,7,10⟩],[],[⟨8,9⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c1_0_3_24 : Certificate 24 5 1 0 3 := by
  refine ⟨⟨[⟨5,9,10⟩],[],[⟨7,8⟩,⟨11,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_2_28 : Certificate 28 5 2 0 2 := by
  refine ⟨⟨[⟨5,11,12⟩,⟨7,8,13⟩],[],[⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c2_0_3_30 : Certificate 30 5 2 0 3 := by
  refine ⟨⟨[⟨5,11,14⟩,⟨8,10,12⟩],[],[⟨7,9⟩,⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_2_34 : Certificate 34 5 3 0 2 := by
  refine ⟨⟨[⟨9,10,15⟩,⟨8,12,14⟩,⟨5,13,16⟩],[],[⟨7,0⟩,⟨11,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c3_0_3_36 : Certificate 36 5 3 0 3 := by
  refine ⟨⟨[⟨10,11,15⟩,⟨5,9,14⟩,⟨8,12,16⟩],[],[⟨7,17⟩,⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_2_40 : Certificate 40 5 4 0 2 := by
  refine ⟨⟨[⟨10,12,18⟩,⟨5,8,13⟩,⟨11,14,15⟩,⟨7,9,16⟩],[],[⟨17,19⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c4_0_3_42 : Certificate 42 5 4 0 3 := by
  refine ⟨⟨[⟨7,16,19⟩,⟨8,14,20⟩,⟨9,15,18⟩,⟨5,12,17⟩],[],[⟨10,11⟩,⟨13,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_2_46 : Certificate 46 5 5 0 2 := by
  refine ⟨⟨[⟨8,14,22⟩,⟨11,17,18⟩,⟨5,16,21⟩,⟨7,13,20⟩,⟨12,15,19⟩],[],[⟨9,10⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c5_0_3_48 : Certificate 48 5 5 0 3 := by
  refine ⟨⟨[⟨5,9,14⟩,⟨10,16,22⟩,⟨7,8,15⟩,⟨11,18,19⟩,⟨12,13,23⟩],[],[⟨20,21⟩,⟨17,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_2_52 : Certificate 52 5 6 0 2 := by
  refine ⟨⟨[⟨14,18,20⟩,⟨5,10,15⟩,⟨13,17,22⟩,⟨8,11,19⟩,⟨9,12,21⟩,⟨7,16,23⟩],[],[⟨24,25⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem c6_0_3_54 : Certificate 54 5 6 0 3 := by
  refine ⟨⟨[⟨14,15,25⟩,⟨7,9,16⟩,⟨8,20,26⟩,⟨10,13,23⟩,⟨12,18,24⟩,⟨5,17,22⟩],[],[⟨19,21⟩,⟨11,0⟩]⟩,MixedPlan.valid_of_check ?_,?_⟩ <;> decide +kernel

private theorem short0 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 5+3*0+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 5=7 ∧ 0=1 ∧ h=2))
    (_hard : ¬(5=4 ∧ 0=1 ∧ q=0 ∧ h=3) ∧ ¬(5=7 ∧ 0=1 ∧ q=0 ∧ h=3) ∧ ¬(5=6 ∧ 0=0 ∧ q=0)) :
    ExtendsCirculant n 5 (bulk n 0 q 0 h) := by
  by_cases e0_2 : 0 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c0_0_2_0 e0_2.1 e0_2.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  omega

private theorem short1 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 5+3*1+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 5=7 ∧ 1=1 ∧ h=2))
    (_hard : ¬(5=4 ∧ 1=1 ∧ q=0 ∧ h=3) ∧ ¬(5=7 ∧ 1=1 ∧ q=0 ∧ h=3) ∧ ¬(5=6 ∧ 1=0 ∧ q=0)) :
    ExtendsCirculant n 5 (bulk n 1 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c1_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c1_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_2_22 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c1_0_3_24 (by decide) (by decide) total (by decide)

private theorem short2 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 5+3*2+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 5=7 ∧ 2=1 ∧ h=2))
    (_hard : ¬(5=4 ∧ 2=1 ∧ q=0 ∧ h=3) ∧ ¬(5=7 ∧ 2=1 ∧ q=0 ∧ h=3) ∧ ¬(5=6 ∧ 2=0 ∧ q=0)) :
    ExtendsCirculant n 5 (bulk n 2 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c2_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c2_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_2_28 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c2_0_3_30 (by decide) (by decide) total (by decide)

private theorem short3 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 5+3*3+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 5=7 ∧ 3=1 ∧ h=2))
    (_hard : ¬(5=4 ∧ 3=1 ∧ q=0 ∧ h=3) ∧ ¬(5=7 ∧ 3=1 ∧ q=0 ∧ h=3) ∧ ¬(5=6 ∧ 3=0 ∧ q=0)) :
    ExtendsCirculant n 5 (bulk n 3 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c3_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c3_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_2_34 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c3_0_3_36 (by decide) (by decide) total (by decide)

private theorem short4 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 5+3*4+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 5=7 ∧ 4=1 ∧ h=2))
    (_hard : ¬(5=4 ∧ 4=1 ∧ q=0 ∧ h=3) ∧ ¬(5=7 ∧ 4=1 ∧ q=0 ∧ h=3) ∧ ¬(5=6 ∧ 4=0 ∧ q=0)) :
    ExtendsCirculant n 5 (bulk n 4 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c4_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c4_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_2_40 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c4_0_3_42 (by decide) (by decide) total (by decide)

private theorem short5 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 5+3*5+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 5=7 ∧ 5=1 ∧ h=2))
    (_hard : ¬(5=4 ∧ 5=1 ∧ q=0 ∧ h=3) ∧ ¬(5=7 ∧ 5=1 ∧ q=0 ∧ h=3) ∧ ¬(5=6 ∧ 5=0 ∧ q=0)) :
    ExtendsCirculant n 5 (bulk n 5 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c5_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c5_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c5_0_2_46 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c5_0_3_48 (by decide) (by decide) total (by decide)

private theorem short6 {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (q h : ℕ)
    (hh : 2 ≤ h) (total : 5+3*6+4*q+h=n/2-1) (_exc : ¬(n=26 ∧ 5=7 ∧ 6=1 ∧ h=2))
    (_hard : ¬(5=4 ∧ 6=1 ∧ q=0 ∧ h=3) ∧ ¬(5=7 ∧ 6=1 ∧ q=0 ∧ h=3) ∧ ¬(5=6 ∧ 6=0 ∧ q=0)) :
    ExtendsCirculant n 5 (bulk n 6 q 0 h) := by
  by_cases e1_2 : 1 ≤ q ∧ 2 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c6_1_2_0 e1_2.1 e1_2.2 total (by decide)
  by_cases e0_4 : 0 ≤ q ∧ 4 ≤ h
  · exact Certificate.complete even hn (Or.inl rfl) c6_0_4_0 e0_4.1 e0_4.2 total (by decide)
  obtain ⟨m,hm⟩ := even
  have left : (q=0 ∧ h=2) ∨ (q=0 ∧ h=3) := by omega
  rcases left with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_0_2_52 (by decide) (by decide) total (by decide)
  · exact Certificate.complete ⟨m,hm⟩ hn (Or.inr (by omega)) c6_0_3_54 (by decide) (by decide) total (by decide)

theorem small {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n) (t q h : ℕ)
    (ht : t ≤ 2*5-4) (hh : 2 ≤ h) (total : 5+3*t+4*q+h=n/2-1)
    (exc : ¬(n=26 ∧ 5=7 ∧ t=1 ∧ h=2))
    (hard : ¬(5=4 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(5=7 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(5=6 ∧ t=0 ∧ q=0)) :
    ExtendsCirculant n 5 (bulk n t q 0 h) := by
  interval_cases t
  · exact short0 even hn q h hh total exc hard
  · exact short1 even hn q h hh total exc hard
  · exact short2 even hn q h hh total exc hard
  · exact short3 even hn q h hh total exc hard
  · exact short4 even hn q h hh total exc hard
  · exact short5 even hn q h hh total exc hard
  · exact short6 even hn q h hh total exc hard

end TwoHams.EvenMixed.Width5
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

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H2_R1.H2]
  intro n ev hn inst w t q h eq hh total exc hard
  subst w
  by_cases span : 2*5-4<t
  · exact EvenMixed.Certificate.complete ev hn (Or.inl rfl) (EvenMixed.large_certificate (by decide) (by decide) EvenMixed.Width5.big span) (Nat.zero_le _) hh total (by omega)
  exact EvenMixed.Width5.small ev hn t q h (by omega) hh total exc hard
