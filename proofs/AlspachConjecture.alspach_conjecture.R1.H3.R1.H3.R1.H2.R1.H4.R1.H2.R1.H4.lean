import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

-- Step AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1.H4: hypothesis H4 of reduction AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H2.R1
-- Credit: @abjiang22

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

end TwoHams
end

/- EvenOddGap2 -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams.Cayley

private theorem extraction_pair {n d e : ℕ} [NeZero n] (pos : 0 < d) (lt : d < e) (room : 2 * e < n)
    (C : Coloring (move (n:=n) e) (move d)) :
    Realizes (Circulant n {d, e}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := (e : Fin n)
  have noOpp (a b : ℕ) (positive : 0 < a + b) (bound : a + b < n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have h0 : ((a + b : ℕ) : Fin n) = 0 := by push_cast; rw [eq, neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp h0
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p ≠ q := by
    intro eq
    have ev := congrArg Fin.val eq
    simp only [p, q, Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show e < n by omega)] at ev
    omega
  have unique (x : Fin n) : [x + q, x - q, x + p, x - p].Nodup := by
    have qq := noOpp e e (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d e (by omega) (by omega)
    have oq := noOpp e d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg, qq, pp, oq, pq.symm, op.symm]
  have cover (x y : Fin n) : (Circulant n {d, e}).Adj x y ↔ y ∈ [x + q, x - q, x + p, x - p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v < n) : (z - w).val = v ↔ z = w + (v : Fin n) := by
      rw [← show ((v : Fin n)).val = v from Nat.mod_eq_of_lt h, ← Fin.ext_iff,
        sub_eq_iff_eq_add, add_comm, Fin.cast_val_eq_self]
    change (x ≠ y ∧ ((x - y).val ∈ ({d, e} : Finset ℕ) ∨ (y - x).val ∈ ({d, e} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton, jump _ _ d (by omega), jump _ _ e (by omega),
      List.mem_cons, List.not_mem_nil, or_false, eq_sub_iff_add_eq]
    change (x ≠ y ∧ ((x = y + p ∨ x = y + q) ∨ (y = x + p ∨ y = x + q))) ↔ _
    have np : p ≠ 0 := by intro eq; have := Fin.natCast_eq_zero.mp eq; have := Nat.le_of_dvd pos this; omega
    have nq : q ≠ 0 := by intro eq; have := Fin.natCast_eq_zero.mp eq; have := Nat.le_of_dvd (by omega : 0 < e) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d, e}) unique cover

private def seed2_same : Coloring (move (n:=2) 1) (move (n:=2) 1) where
  ca x := decide (x = 0)
  cb x := decide (x = 1)
  degree x := by fin_cases x <;> decide
  spans k P h v x y := by
    cases k
    · have h0 : P 1 ↔ P 0 := by simpa [move] using h 1 rfl
      fin_cases x <;> fin_cases y <;> tauto
    · have h0 : P 0 ↔ P 1 := by simpa [move] using h 0 rfl
      fin_cases x <;> fin_cases y <;> tauto

private theorem core_base_even {m a b : ℕ} [NeZero m] (me : Even m) (ua : a.Coprime m) (ub : b.Coprime m) :
    ∃ C : Coloring (move (n:=m) b) (move (n:=m) a),
      (∀ k, ∃ p, C.ca p = k) ∧ (∀ k, ∃ p, C.cb p = k) := by
  have hm := NeZero.pos m
  by_cases two : m = 2
  · rw [small_move (Or.inr two) ua, small_move (Or.inr two) ub]
    subst m
    refine ⟨seed2_same, ?_, ?_⟩
    · intro k; cases k
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · intro k; cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have large : 3 ≤ m := by obtain ⟨k, hk⟩ := me; omega
  let u : Equiv.Perm (Fin m) := move b
  let v : Equiv.Perm (Fin m) := move a
  have hu : u 0 ≠ 0 := by
    simp only [u, move, Equiv.coe_fn_mk, zero_add, ne_eq, Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have hv : v 0 ≠ 0 := by
    simp only [v, move, Equiv.coe_fn_mk, zero_add, ne_eq, Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ua.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have comm : ∀ y : Fin m, u (v y) = v (u y) := by
    intro y; simp [u, v, move, add_right_comm]
  have comm0 : u (v 0) = v (u 0) := comm 0
  let C : Coloring u v := {
    ca := fun y => decide (y = 0 ∨ y = v 0)
    cb := fun y => !decide (y = 0 ∨ y = u 0)
    degree := fun y => by
      have hu' : ∀ z, u.symm y = z ↔ y = u z := fun z => Equiv.symm_apply_eq u
      have hv' : ∀ z, v.symm y = z ↔ y = v z := fun z => Equiv.symm_apply_eq v
      have hne1 : v 0 ≠ 0 := hv
      have hne2 : u 0 ≠ 0 := hu
      have hne3 : u (v 0) ≠ u 0 := fun h => hv (u.injective h)
      have hne4 : u (v 0) ≠ v 0 := fun h => hu (v.injective (comm0.symm.trans h))
      simp only [hu', hv', comm0]
      by_cases h1 : y = 0 <;> by_cases h2 : y = v 0 <;> by_cases h3 : y = u 0 <;> by_cases h4 : y = v (u 0)
      all_goals simp_all [bit]
    spans := fun k P hor ver x y => by
      cases k
      · apply switch_connected u v (move_oneOrbit ub) 0 P
        · intro z hz1 hz2
          exact hor z (by simp [hz1, hz2])
        · exact ver 0 (by simp)
      · apply switch_connected v u (move_oneOrbit ua) 0 P
        · intro z hz1 hz2
          exact ver z (by simp [hz1, hz2])
        · exact hor 0 (by simp)
  }
  refine ⟨C, ?_, ?_⟩
  · intro k; cases k
    · let S : Finset (Fin m) := {0, v 0}
      have size : S.card < (Finset.univ : Finset (Fin m)).card := by
        have := Finset.card_insert_le (0 : Fin m) {v 0}
        simpa [S] using (show (insert (0 : Fin m) {v 0} : Finset (Fin m)).card < m by simp at this; omega)
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
      exact ⟨z, by simp [C, S] at hz ⊢; exact hz⟩
    · exact ⟨0, by simp [C]⟩
  · intro k; cases k
    · exact ⟨0, by simp [C]⟩
    · let S : Finset (Fin m) := {0, u 0}
      have size : S.card < (Finset.univ : Finset (Fin m)).card := by
        have := Finset.card_insert_le (0 : Fin m) {u 0}
        simpa [S] using (show (insert (0 : Fin m) {u 0} : Finset (Fin m)).card < m by simp at this; omega)
      obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
      exact ⟨z, by simp [C, S] at hz ⊢; exact hz⟩

private theorem core_odd_both {m r s a b : ℕ} [NeZero m] (me : Even m) (ro : Odd r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  obtain ⟨C0, seam_a, seam_b⟩ := core_base_even me ub ua
  obtain ⟨i, hi⟩ := ro
  obtain ⟨j, hj⟩ := so
  obtain ⟨T, old⟩ := (C0.single seam_a).more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C1 := T.coloring hr
  have seam1 (k) : ∃ p, C1.swap.ca p = k := by
    obtain ⟨z, hz⟩ := seam_b k
    exact ⟨(⟨0, hr⟩, z), (old 0 (by decide) z).trans hz⟩
  obtain ⟨U, _⟩ := (C1.swap.single seam1).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

private theorem coordinate_equiv_gap2 {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0 < r) (hs : 0 < s)
    (odd_d : Odd d) (order : r * s * m = n) (da : s * a = d) (db : r * b = d + 2) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p) = move (d + 2) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p) = move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r * s * z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z + (v : Fin m)) = scale z + ((r * s * v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val + v [MOD m] := by simp [move, Fin.val_add, Nat.ModEq]
    have cong := mod.mul_left' (r * s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add, ← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u * v : ℕ) : Fin n) = (u : Fin n) * (v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n) * ↑(d + 2) +
    (p.2.1.val : Fin n) * ↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p) = move (d + 2) (F p) := by
    rcases p with ⟨⟨j, hj⟩, i, z⟩
    by_cases h : j + 1 < s
    · simp [F, layer, move, h]; simp only [add_mul, one_mul]; abel
    · have eq : r * s * b = (j + 1) * (d + 2) := by rw [← db, show j + 1 = s by omega]; ring
      simp [F, layer, along, h, move]
      rw [scale_add, eq]
      rw [cm]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_mul, one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p) = move d (F p) := by
    rcases p with ⟨j, ⟨i, hi⟩, z⟩
    by_cases h : i + 1 < r
    · simp [F, layer, along, move, h]; simp only [add_mul, one_mul]; abel
    · have eq : r * s * a = (i + 1) * d := by rw [← da, show i + 1 = r by omega]; ring
      simp [F, layer, along, h, move]
      rw [scale_add, eq]
      rw [cm]
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p = x
    let A := along s (layer r hr (move (n:=m) a))
    let B := layer s hs (along r (move (n:=m) b))
    have stepA (x : Fin n) (mem : O x) : O (x + (d : Fin n)) := by
      obtain ⟨p, rfl⟩ := mem
      exact ⟨A p, u p⟩
    have stepB_symm (x : Fin n) (mem : O x) : O (x - ((d + 2 : ℕ) : Fin n)) := by
      obtain ⟨p, rfl⟩ := mem
      refine ⟨B.symm p, ?_⟩
      have eq := v (B.symm p)
      change F (B (B.symm p)) = F (B.symm p) + ((d + 2 : ℕ) : Fin n) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [eq]
      abel
    have step_sub2 (x : Fin n) (mem : O x) : O (x - (2 : Fin n)) := by
      have h1 := stepB_symm _ (stepA x mem)
      convert h1 using 1
      rw [Nat.cast_add, Nat.cast_ofNat]
      abel
    have step_sub2k (k : ℕ) (x : Fin n) (mem : O x) : O (x - ((2 * k : ℕ) : Fin n)) := by
      induction k with
      | zero => simpa using mem
      | succ k ih =>
        have h1 := step_sub2 _ ih
        convert h1 using 1
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, Nat.cast_add, Nat.cast_ofNat]
        abel
    obtain ⟨k, hk⟩ := odd_d
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      have h1 := step_sub2k k _ (stepA x mem)
      convert h1 using 1
      change x + ((1 : ℕ) : Fin n) = x + (d : Fin n) - ((2 * k : ℕ) : Fin n)
      simp only [hk, Nat.cast_add, Nat.cast_one]
      abel
    let p : Fin s × Fin r × Fin m := (⟨0, hs⟩, ⟨0, hr⟩, 0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p, rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj, by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij, v, u⟩

theorem odd_gap2_hamilton_even {n : ℕ} [NeZero n] (even : Even n)
    (d : ℕ) (pos : 0 < d) (odd_d : Odd d) (room : 2 * (d + 2) < n) :
    Realizes (Circulant n {d, d + 2}) (Multiset.replicate 2 n) := by
  let r := (d + 2).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d + 2 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have cop_d : d.Coprime (d + 2) := by
    rw [Nat.coprime_self_add_right]
    obtain ⟨k, hk⟩ := odd_d
    rw [Nat.coprime_two_right]
    exact ⟨k, hk⟩
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa cop_d.symm
  obtain ⟨m, order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m = 0 := by omega
    rw [zero, Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  have ro : Odd r := (show Odd (d + 2) by obtain ⟨k, hk⟩ := odd_d; exact ⟨k + 1, by omega⟩).of_dvd_nat rb
  have so : Odd s := odd_d.of_dvd_nat sa
  have me : Even m := by
    have h2 : 2 ∣ r * s * m := by rw [← order]; exact even_iff_two_dvd.mp even
    have hcop : Nat.Coprime 2 (r * s) := by
      have hr2 : Nat.Coprime 2 r := Nat.coprime_two_left.mpr ro
      have hs2 : Nat.Coprime 2 s := Nat.coprime_two_left.mpr so
      exact hr2.mul_right hs2
    exact even_iff_two_dvd.mpr (hcop.dvd_of_dvd_mul_left h2)
  let a := d / s
  let b := (d + 2) / r
  have da : s * a = d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r * b = d + 2 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n / s
    rw [order, show r * s * m = r * m * s by ring, Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n / r
    rw [order, show r * s * m = s * m * r by ring, Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  obtain ⟨C⟩ := core_odd_both me ro so hr hs ua ub
  obtain ⟨f, v, u⟩ := coordinate_equiv_gap2 hr hs odd_d order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x) = w (f x)) (y) : f.symm (w y) = g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction_pair pos (by omega) room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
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


/- MixedRows -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5
def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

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
  if R.b=0 then R.a.Coprime N
  else R.b=R.a+1 ∨ (R.b=R.a+2 ∧ R.a%2=1) ∨ (R.a.Coprime N ∧ R.b.Coprime N)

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


theorem HamiltonRow.realizes_even {N : ℕ} (order : N=0 ∨ N=n) (even : Even n) (pairs : ConsecutivePairs n)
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
    rcases ok with eq|⟨eq,hodd⟩|⟨ha,hb⟩
    · subst b
      exact pairs a (sh a (by simp)).1 (sh (a+1) (by simp)).2
    · subst b
      exact Cayley.odd_gap2_hamilton_even even a (sh a (by simp)).1 (Nat.odd_iff.mpr hodd) (sh (a+2) (by simp)).2
    · have both := coprime_hams {a,b} sh (fun x hx => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact unit _ ha
        · exact unit _ hb)
      rwa [Finset.card_pair nd] at both

end TwoHams
end

/- LangfordBands -/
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


theorem MixedPlan.prefix_graph_even {n : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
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
    (fun a ha => a.realizes_even order even pairs (hv a ha)) nd.2.1.2.1
    (fun d hd => sbc _ (Finset.mem_union_right _ hd))
  have all := join_jumps sh da tri (join_jumps sbc db sq ham)
  rw [un,nh,sum_const,sum_const,nt,nq] at all
  simpa [bulk,parts,rep,add_assoc] using all

private theorem squares_interval_even {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q)<n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q))) (rep (q*n) 4) := by
  induction q generalizing b with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := by ext x; simp
    rw [empty]
    simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | succ q ih =>
    let R : SquareRow := ⟨b+1, b+4, b+2, b+3⟩
    have lab : R.labels.toFinset = Finset.Icc (b+1) (b+4) := by
      ext x
      simp only [R, SquareRow.labels, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_Icc]
      omega
    have sh1 : Short n R.labels.toFinset := by
      rw [lab]; intro d hd; have := Finset.mem_Icc.mp hd; omega
    have one : Realizes (Circulant n (Finset.Icc (b+1) (b+4))) (rep n 4) := by
      rw [← lab]
      exact R.realizes (by simp [R, SquareRow.valid]; omega) (by simp [R, SquareRow.labels]) sh1
    have rest := ih (b+4) (by omega)
    have un : Finset.Icc (b+1) (b+4) ∪ Finset.Icc (b+4+1) (b+4+4*q) = Finset.Icc (b+1) (b+4*(q+1)) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have sh : Short n (Finset.Icc (b+1) (b+4) ∪ Finset.Icc (b+4+1) (b+4+4*q)) := by
      rw [un]; intro d hd; have := Finset.mem_Icc.mp hd; omega
    have dis : Disjoint (Finset.Icc (b+1) (b+4)) (Finset.Icc (b+4+1) (b+4+4*q)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
    have joined := join_jumps sh dis one rest
    rw [un] at joined
    simpa [rep, Nat.succ_mul, Nat.add_comm, Multiset.replicate_add] using joined

private theorem squares_then_hams_even {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b q k : ℕ) (room : 2*(b+4*q+2*k)<n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q+2*k))) (rep (q*n) 4 + rep (2*k) n) := by
  have sq := squares_interval_even (n:=n) b q (by omega)
  have hm := even_interval_hams pairs (b+4*q) k (by omega)
  have un : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc (b+4*q+1) (b+4*q+2*k) = Finset.Icc (b+1) (b+4*q+2*k) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have sh : Short n (Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc (b+4*q+1) (b+4*q+2*k)) := by
    rw [un]; intro d hd; have := Finset.mem_Icc.mp hd; omega
  have dis : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc (b+4*q+1) (b+4*q+2*k)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega
  have joined := join_jumps sh dis sq hm
  rwa [un] at joined

theorem MixedPlan.complete_even {n : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    {N w t q h q₀ h₀ M : ℕ} (order : N=0 ∨ N=n) (P : MixedPlan) (ok : P.Valid N w t q₀ h₀)
    (dq : q₀ ≤ q) (dh : h₀ ≤ h) (eh : Even (h - h₀)) (total : w+3*t+4*q+h = M) (hM : 2*M < n)
    (room : w+1 ≤ w+3*t+4*q₀+h₀) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps w)) (bulk n t q 0 h) := by
  let b := w+3*t+4*q₀+h₀
  obtain ⟨k, hk⟩ := eh
  have base := P.prefix_graph_even even pairs order ok (by omega)
  have rest := squares_then_hams_even pairs b (q-q₀) k (by dsimp [b]; omega)
  have rest' : Realizes (Circulant n (Finset.Icc (b+1) M)) (rep ((q-q₀)*n) 4 + rep (h-h₀) n) := by
    rw [show M = b + 4*(q-q₀) + 2*k by dsimp [b]; omega, show h - h₀ = 2*k by omega]
    exact rest
  let A := Finset.Icc 1 b \ jumps w
  let H := Finset.Icc (b+1) M
  let U := Finset.Icc 1 M
  have bound (d) (hd : d ∈ jumps w) : 1 ≤ d ∧ d ≤ b := by
    unfold jumps at hd; dsimp [b]; split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd <;> omega
  have un : A ∪ H = U \ jumps w := by
    ext d
    simp only [A,H,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    by_cases hd : d ∈ jumps w
    · have := bound d hd; simp [hd]; omega
    · dsimp [b]; simp [hd]; omega
  have sh : Short n (U \ jumps w) := by intro d hd; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1; omega
  have dis : Disjoint A H := by
    rw [Finset.disjoint_left]; intro j ja jh
    have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ja).1).2
    have := (Finset.mem_Icc.mp jh).1
    omega
  have full := join_jumps (un.symm ▸ sh) dis base rest'
  rw [un] at full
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

/- MixedSmallCases -/
section
open SimpleGraph
namespace TwoHams.MixedSmall

private theorem from_cert_even {n N w t q h a b M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (cert : ∃ P : MixedPlan, P.Valid N w t a b) (order : N=0 ∨ N=n)
    (qa : a ≤ q) (hb : b ≤ h) (eh : Even (h - b)) (total : w+3*t+4*q+h=M) (hM : 2*M < n)
    (room : w+1 ≤ w+3*t+4*a+b) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps w)) (bulk n t q 0 h) := by
  obtain ⟨P,ok⟩ := cert
  exact P.complete_even even pairs order ok qa hb eh total hM room

private theorem c7_1_2_2_0 : ∃ P : MixedPlan, P.Valid 0 7 1 2 2 := by
  refine ⟨⟨[⟨8,9,17⟩], [⟨14,20,15,19⟩, ⟨10,18,12,16⟩], [⟨11,13⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_4_0 : ∃ P : MixedPlan, P.Valid 0 7 1 1 4 := by
  refine ⟨⟨[⟨8,9,17⟩], [⟨12,18,14,16⟩], [⟨10,11⟩, ⟨13,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_2_34 : ∃ P : MixedPlan, P.Valid 34 7 1 1 2 := by
  refine ⟨⟨[⟨8,10,16⟩], [⟨12,15,13,14⟩], [⟨9,11⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_1_2_36 : ∃ P : MixedPlan, P.Valid 36 7 1 1 2 := by
  refine ⟨⟨[⟨8,12,16⟩], [⟨9,15,10,14⟩], [⟨11,13⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_8_0 : ∃ P : MixedPlan, P.Valid 0 7 1 0 8 := by
  refine ⟨⟨[⟨8,10,18⟩], [], [⟨9,11⟩, ⟨12,13⟩, ⟨14,15⟩, ⟨16,17⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_4_30 : ∃ P : MixedPlan, P.Valid 30 7 1 0 4 := by
  refine ⟨⟨[⟨8,10,12⟩], [], [⟨9,11⟩, ⟨13,14⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_4_32 : ∃ P : MixedPlan, P.Valid 32 7 1 0 4 := by
  refine ⟨⟨[⟨8,10,14⟩], [], [⟨9,11⟩, ⟨12,13⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_6_34 : ∃ P : MixedPlan, P.Valid 34 7 1 0 6 := by
  refine ⟨⟨[⟨8,10,16⟩], [], [⟨9,11⟩, ⟨12,13⟩, ⟨14,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_1_0_6_36 : ∃ P : MixedPlan, P.Valid 36 7 1 0 6 := by
  refine ⟨⟨[⟨8,12,16⟩], [], [⟨9,10⟩, ⟨11,13⟩, ⟨14,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_2_2_0 : ∃ P : MixedPlan, P.Valid 0 7 2 2 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩], [⟨19,23,20,22⟩, ⟨12,18,14,16⟩], [⟨13,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_4_0 : ∃ P : MixedPlan, P.Valid 0 7 2 1 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩], [⟨12,18,14,16⟩], [⟨13,15⟩, ⟨19,20⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_2_40 : ∃ P : MixedPlan, P.Valid 40 7 2 1 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,19⟩], [⟨12,18,14,16⟩], [⟨13,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_1_2_42 : ∃ P : MixedPlan, P.Valid 42 7 2 1 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,14,18⟩], [⟨12,16,13,15⟩], [⟨11,19⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_8_0 : ∃ P : MixedPlan, P.Valid 0 7 2 0 8 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,11,20⟩], [], [⟨12,13⟩, ⟨14,15⟩, ⟨16,17⟩, ⟨19,21⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_2_32 : ∃ P : MixedPlan, P.Valid 32 7 2 0 2 := by
  refine ⟨⟨[⟨8,10,14⟩, ⟨9,11,12⟩], [], [⟨13,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_2_34 : ∃ P : MixedPlan, P.Valid 34 7 2 0 2 := by
  refine ⟨⟨[⟨8,12,14⟩, ⟨9,10,15⟩], [], [⟨11,13⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_4_36 : ∃ P : MixedPlan, P.Valid 36 7 2 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,12,14⟩], [], [⟨11,13⟩, ⟨15,16⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_4_38 : ∃ P : MixedPlan, P.Valid 38 7 2 0 4 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,12,16⟩], [], [⟨11,13⟩, ⟨14,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_6_40 : ∃ P : MixedPlan, P.Valid 40 7 2 0 6 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,12,18⟩], [], [⟨11,19⟩, ⟨13,14⟩, ⟨15,16⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_2_0_6_42 : ∃ P : MixedPlan, P.Valid 42 7 2 0 6 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,14,18⟩], [], [⟨11,12⟩, ⟨13,19⟩, ⟨15,16⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 3 1 2 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩], [⟨16,19,17,18⟩], [⟨14,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 3 0 6 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,13,22⟩, ⟨10,11,21⟩], [], [⟨14,15⟩, ⟨16,17⟩, ⟨18,19⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_2_38 : ∃ P : MixedPlan, P.Valid 38 7 3 0 2 := by
  refine ⟨⟨[⟨8,12,18⟩, ⟨9,13,16⟩, ⟨10,11,17⟩], [], [⟨14,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_2_40 : ∃ P : MixedPlan, P.Valid 40 7 3 0 2 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,15,16⟩, ⟨11,12,17⟩], [], [⟨13,14⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_4_42 : ∃ P : MixedPlan, P.Valid 42 7 3 0 4 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,13,20⟩, ⟨11,12,19⟩], [], [⟨14,15⟩, ⟨16,17⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_3_0_4_44 : ∃ P : MixedPlan, P.Valid 44 7 3 0 4 := by
  refine ⟨⟨[⟨8,17,19⟩, ⟨9,11,20⟩, ⟨10,16,18⟩], [], [⟨14,15⟩, ⟨12,13⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 4 1 2 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,14,23⟩, ⟨10,15,25⟩, ⟨11,13,24⟩], [⟨18,22,19,21⟩], [⟨16,17⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 4 0 6 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,14,23⟩, ⟨10,15,25⟩, ⟨11,13,24⟩], [], [⟨16,17⟩, ⟨18,19⟩, ⟨21,22⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_2_44 : ∃ P : MixedPlan, P.Valid 44 7 4 0 2 := by
  refine ⟨⟨[⟨8,16,20⟩, ⟨9,17,18⟩, ⟨10,11,21⟩, ⟨12,13,19⟩], [], [⟨14,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_2_46 : ∃ P : MixedPlan, P.Valid 46 7 4 0 2 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,17,20⟩, ⟨11,16,19⟩, ⟨12,13,21⟩], [], [⟨14,15⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_4_48 : ∃ P : MixedPlan, P.Valid 48 7 4 0 4 := by
  refine ⟨⟨[⟨8,18,22⟩, ⟨9,19,20⟩, ⟨10,17,21⟩, ⟨11,12,23⟩], [], [⟨15,16⟩, ⟨13,14⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_4_0_4_50 : ∃ P : MixedPlan, P.Valid 50 7 4 0 4 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,18,23⟩, ⟨10,19,21⟩, ⟨11,17,22⟩], [], [⟨15,16⟩, ⟨13,14⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 5 1 2 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,16,25⟩, ⟨10,18,28⟩, ⟨11,15,26⟩, ⟨13,14,27⟩], [⟨21,24,22,23⟩], [⟨17,19⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 5 0 6 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,15,24⟩, ⟨10,16,26⟩, ⟨11,17,28⟩, ⟨13,14,27⟩], [], [⟨18,19⟩, ⟨21,22⟩, ⟨23,25⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_2_50 : ∃ P : MixedPlan, P.Valid 50 7 5 0 2 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,19,22⟩, ⟨10,16,24⟩, ⟨11,18,21⟩, ⟨13,14,23⟩], [], [⟨15,17⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_2_52 : ∃ P : MixedPlan, P.Valid 52 7 5 0 2 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,20,23⟩, ⟨11,13,24⟩, ⟨12,19,21⟩, ⟨14,16,22⟩], [], [⟨15,17⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_4_54 : ∃ P : MixedPlan, P.Valid 54 7 5 0 4 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,22,23⟩, ⟨10,14,24⟩, ⟨11,15,26⟩, ⟨13,16,25⟩], [], [⟨17,18⟩, ⟨19,21⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_5_0_4_56 : ∃ P : MixedPlan, P.Valid 56 7 5 0 4 := by
  refine ⟨⟨[⟨8,14,22⟩, ⟨9,16,25⟩, ⟨10,13,23⟩, ⟨11,15,26⟩, ⟨12,20,24⟩], [], [⟨17,18⟩, ⟨19,21⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 6 1 2 := by
  refine ⟨⟨[⟨8,14,22⟩, ⟨9,20,29⟩, ⟨10,13,23⟩, ⟨11,17,28⟩, ⟨12,18,30⟩, ⟨15,16,31⟩], [⟨24,27,25,26⟩], [⟨19,21⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_6_0 : ∃ P : MixedPlan, P.Valid 0 7 6 0 6 := by
  refine ⟨⟨[⟨8,16,24⟩, ⟨9,17,26⟩, ⟨10,21,31⟩, ⟨11,14,25⟩, ⟨12,18,30⟩, ⟨13,15,28⟩], [], [⟨19,20⟩, ⟨22,23⟩, ⟨27,29⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_2_56 : ∃ P : MixedPlan, P.Valid 56 7 6 0 2 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,21,26⟩, ⟨11,22,23⟩, ⟨12,20,24⟩, ⟨13,14,27⟩, ⟨15,16,25⟩], [], [⟨17,19⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_2_58 : ∃ P : MixedPlan, P.Valid 58 7 6 0 2 := by
  refine ⟨⟨[⟨8,10,18⟩, ⟨9,14,23⟩, ⟨11,21,26⟩, ⟨12,22,24⟩, ⟨13,20,25⟩, ⟨15,16,27⟩], [], [⟨17,19⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_4_60 : ∃ P : MixedPlan, P.Valid 60 7 6 0 4 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,23,28⟩, ⟨10,24,26⟩, ⟨11,22,27⟩, ⟨13,16,29⟩, ⟨14,21,25⟩], [], [⟨18,19⟩, ⟨15,17⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_6_0_4_62 : ∃ P : MixedPlan, P.Valid 62 7 6 0 4 := by
  refine ⟨⟨[⟨8,12,20⟩, ⟨9,16,25⟩, ⟨10,23,29⟩, ⟨11,24,27⟩, ⟨13,21,28⟩, ⟨14,22,26⟩], [], [⟨18,19⟩, ⟨15,17⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 7 1 2 := by
  refine ⟨⟨[⟨8,16,24⟩, ⟨9,17,26⟩, ⟨10,15,25⟩, ⟨11,23,34⟩, ⟨12,19,31⟩, ⟨13,20,33⟩, ⟨14,18,32⟩], [⟨27,30,28,29⟩], [⟨21,22⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 7 0 4 := by
  refine ⟨⟨[⟨8,18,26⟩, ⟨9,19,28⟩, ⟨10,20,30⟩, ⟨11,21,32⟩, ⟨12,15,27⟩, ⟨13,16,29⟩, ⟨14,17,31⟩], [], [⟨22,23⟩, ⟨24,25⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_2_62 : ∃ P : MixedPlan, P.Valid 62 7 7 0 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,18,28⟩, ⟨11,22,29⟩, ⟨12,23,27⟩, ⟨13,24,25⟩, ⟨14,16,30⟩, ⟨15,21,26⟩], [], [⟨19,20⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_7_0_2_64 : ∃ P : MixedPlan, P.Valid 64 7 7 0 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,12,22⟩, ⟨11,24,29⟩, ⟨13,25,26⟩, ⟨14,23,27⟩, ⟨15,21,28⟩, ⟨16,18,30⟩], [], [⟨19,20⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 8 1 2 := by
  refine ⟨⟨[⟨8,18,26⟩, ⟨9,19,28⟩, ⟨10,17,27⟩, ⟨11,24,35⟩, ⟨12,25,37⟩, ⟨13,16,29⟩, ⟨14,20,34⟩, ⟨15,21,36⟩], [⟨30,33,31,32⟩], [⟨22,23⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 8 0 4 := by
  refine ⟨⟨[⟨8,20,28⟩, ⟨9,24,33⟩, ⟨10,25,35⟩, ⟨11,18,29⟩, ⟨12,19,31⟩, ⟨13,21,34⟩, ⟨14,16,30⟩, ⟨15,17,32⟩], [], [⟨22,23⟩, ⟨26,27⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_2_68 : ∃ P : MixedPlan, P.Valid 68 7 8 0 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,15,25⟩, ⟨11,24,33⟩, ⟨12,26,30⟩, ⟨13,27,28⟩, ⟨14,22,32⟩, ⟨16,23,29⟩, ⟨18,19,31⟩], [], [⟨20,21⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_8_0_2_70 : ∃ P : MixedPlan, P.Valid 70 7 8 0 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,12,22⟩, ⟨11,26,33⟩, ⟨13,19,32⟩, ⟨14,25,31⟩, ⟨15,27,28⟩, ⟨16,24,30⟩, ⟨18,23,29⟩], [], [⟨20,21⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 9 1 2 := by
  refine ⟨⟨[⟨8,19,27⟩, ⟨9,20,29⟩, ⟨10,21,31⟩, ⟨11,26,37⟩, ⟨12,28,40⟩, ⟨13,17,30⟩, ⟨14,18,32⟩, ⟨15,24,39⟩, ⟨16,22,38⟩], [⟨33,36,34,35⟩], [⟨23,25⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 9 0 4 := by
  refine ⟨⟨[⟨8,20,28⟩, ⟨9,21,30⟩, ⟨10,26,36⟩, ⟨11,27,38⟩, ⟨12,25,37⟩, ⟨13,22,35⟩, ⟨14,18,32⟩, ⟨15,19,34⟩, ⟨16,17,33⟩], [], [⟨23,24⟩, ⟨29,31⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_2_74 : ∃ P : MixedPlan, P.Valid 74 7 9 0 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,12,22⟩, ⟨11,25,36⟩, ⟨13,27,34⟩, ⟨14,29,31⟩, ⟨15,26,33⟩, ⟨16,28,30⟩, ⟨18,24,32⟩, ⟨19,20,35⟩], [], [⟨21,23⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_9_0_2_76 : ∃ P : MixedPlan, P.Valid 76 7 9 0 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,12,22⟩, ⟨11,19,30⟩, ⟨13,27,36⟩, ⟨14,28,34⟩, ⟨15,26,35⟩, ⟨16,29,31⟩, ⟨18,25,33⟩, ⟨20,24,32⟩], [], [⟨21,23⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_1_2_0 : ∃ P : MixedPlan, P.Valid 0 7 10 1 2 := by
  refine ⟨⟨[⟨8,11,19⟩, ⟨9,22,31⟩, ⟨10,26,36⟩, ⟨12,29,41⟩, ⟨13,30,43⟩, ⟨14,28,42⟩, ⟨15,23,38⟩, ⟨16,24,40⟩, ⟨17,20,37⟩, ⟨18,21,39⟩], [⟨32,35,33,34⟩], [⟨25,27⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_4_0 : ∃ P : MixedPlan, P.Valid 0 7 10 0 4 := by
  refine ⟨⟨[⟨8,33,41⟩, ⟨9,31,40⟩, ⟨10,26,36⟩, ⟨11,21,32⟩, ⟨12,23,35⟩, ⟨13,24,37⟩, ⟨14,16,30⟩, ⟨15,19,34⟩, ⟨17,22,39⟩, ⟨18,20,38⟩], [], [⟨25,27⟩, ⟨28,29⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_2_80 : ∃ P : MixedPlan, P.Valid 80 7 10 0 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,22,34⟩, ⟨13,28,39⟩, ⟨14,29,37⟩, ⟨15,27,38⟩, ⟨16,31,33⟩, ⟨18,30,32⟩, ⟨19,26,35⟩, ⟨20,24,36⟩], [], [⟨23,25⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem c7_10_0_2_82 : ∃ P : MixedPlan, P.Valid 82 7 10 0 2 := by
  refine ⟨⟨[⟨8,9,17⟩, ⟨10,11,21⟩, ⟨12,15,27⟩, ⟨13,30,39⟩, ⟨14,31,37⟩, ⟨16,32,34⟩, ⟨18,26,38⟩, ⟨19,28,35⟩, ⟨20,29,33⟩, ⟨22,24,36⟩], [], [⟨23,25⟩]⟩, MixedPlan.valid_of_check ?_⟩
  decide +kernel

private theorem short7_1 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*1+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) (exc : ¬(q = 0 ∧ h = 2)) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 1 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 2 ≤ q
  · exact from_cert_even even pairs c7_1_2_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
  · by_cases tails : 8 ≤ h
    · exact from_cert_even even pairs c7_1_0_8_0 (Or.inl rfl) (by omega) (by omega) ⟨k-4, by omega⟩ total hM (by decide)
    rcases (show h=2 ∨ h=4 ∨ h=6 by omega) with rfl|rfl|rfl
    · exact (exc ⟨rfl, rfl⟩).elim
    · rcases hn with rfl|rfl
      · exact from_cert_even even pairs c7_1_0_4_30 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
      · exact from_cert_even even pairs c7_1_0_4_32 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · rcases hn with rfl|rfl
      · exact from_cert_even even pairs c7_1_0_6_34 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
      · exact from_cert_even even pairs c7_1_0_6_36 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · by_cases tails : 4 ≤ h
    · exact from_cert_even even pairs c7_1_1_4_0 (Or.inl rfl) (by omega) (by omega) ⟨k-2, by omega⟩ total hM (by decide)
    rcases (show h=2 by omega) with rfl
    rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_1_1_2_34 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_1_1_2_36 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_2 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*2+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 2 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 2 ≤ q
  · exact from_cert_even even pairs c7_2_2_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
  · by_cases tails : 8 ≤ h
    · exact from_cert_even even pairs c7_2_0_8_0 (Or.inl rfl) (by omega) (by omega) ⟨k-4, by omega⟩ total hM (by decide)
    rcases (show h=2 ∨ h=4 ∨ h=6 by omega) with rfl|rfl|rfl
    · rcases hn with rfl|rfl
      · exact from_cert_even even pairs c7_2_0_2_32 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
      · exact from_cert_even even pairs c7_2_0_2_34 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · rcases hn with rfl|rfl
      · exact from_cert_even even pairs c7_2_0_4_36 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
      · exact from_cert_even even pairs c7_2_0_4_38 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · rcases hn with rfl|rfl
      · exact from_cert_even even pairs c7_2_0_6_40 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
      · exact from_cert_even even pairs c7_2_0_6_42 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · by_cases tails : 4 ≤ h
    · exact from_cert_even even pairs c7_2_1_4_0 (Or.inl rfl) (by omega) (by omega) ⟨k-2, by omega⟩ total hM (by decide)
    rcases (show h=2 by omega) with rfl
    rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_2_1_2_40 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_2_1_2_42 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_3 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*3+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 3 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 1 ≤ q
  · exact from_cert_even even pairs c7_3_1_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_cert_even even pairs c7_3_0_6_0 (Or.inl rfl) (by omega) (by omega) ⟨k-3, by omega⟩ total hM (by decide)
  rcases (show h=2 ∨ h=4 by omega) with rfl|rfl
  · rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_3_0_2_38 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_3_0_2_40 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_3_0_4_42 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_3_0_4_44 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_4 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*4+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 4 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 1 ≤ q
  · exact from_cert_even even pairs c7_4_1_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_cert_even even pairs c7_4_0_6_0 (Or.inl rfl) (by omega) (by omega) ⟨k-3, by omega⟩ total hM (by decide)
  rcases (show h=2 ∨ h=4 by omega) with rfl|rfl
  · rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_4_0_2_44 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_4_0_2_46 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_4_0_4_48 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_4_0_4_50 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_5 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*5+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 5 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 1 ≤ q
  · exact from_cert_even even pairs c7_5_1_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_cert_even even pairs c7_5_0_6_0 (Or.inl rfl) (by omega) (by omega) ⟨k-3, by omega⟩ total hM (by decide)
  rcases (show h=2 ∨ h=4 by omega) with rfl|rfl
  · rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_5_0_2_50 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_5_0_2_52 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_5_0_4_54 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_5_0_4_56 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_6 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*6+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 6 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 1 ≤ q
  · exact from_cert_even even pairs c7_6_1_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 6 ≤ h
  · exact from_cert_even even pairs c7_6_0_6_0 (Or.inl rfl) (by omega) (by omega) ⟨k-3, by omega⟩ total hM (by decide)
  rcases (show h=2 ∨ h=4 by omega) with rfl|rfl
  · rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_6_0_2_56 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_6_0_2_58 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · rcases hn with rfl|rfl
    · exact from_cert_even even pairs c7_6_0_4_60 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
    · exact from_cert_even even pairs c7_6_0_4_62 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_7 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*7+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 7 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 1 ≤ q
  · exact from_cert_even even pairs c7_7_1_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_cert_even even pairs c7_7_0_4_0 (Or.inl rfl) (by omega) (by omega) ⟨k-2, by omega⟩ total hM (by decide)
  rcases (show h=2 by omega) with rfl
  rcases hn with rfl|rfl
  · exact from_cert_even even pairs c7_7_0_2_62 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · exact from_cert_even even pairs c7_7_0_2_64 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_8 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*8+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 8 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 1 ≤ q
  · exact from_cert_even even pairs c7_8_1_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_cert_even even pairs c7_8_0_4_0 (Or.inl rfl) (by omega) (by omega) ⟨k-2, by omega⟩ total hM (by decide)
  rcases (show h=2 by omega) with rfl
  rcases hn with rfl|rfl
  · exact from_cert_even even pairs c7_8_0_2_68 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · exact from_cert_even even pairs c7_8_0_2_70 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_9 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*9+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 9 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 1 ≤ q
  · exact from_cert_even even pairs c7_9_1_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_cert_even even pairs c7_9_0_4_0 (Or.inl rfl) (by omega) (by omega) ⟨k-2, by omega⟩ total hM (by decide)
  rcases (show h=2 by omega) with rfl
  rcases hn with rfl|rfl
  · exact from_cert_even even pairs c7_9_0_2_74 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · exact from_cert_even even pairs c7_9_0_2_76 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

private theorem short7_10 {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (q h : ℕ) (eh : Even h) (hh : 2 ≤ h) (total : 7+3*10+4*q+h=M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n 10 q 0 h) := by
  obtain ⟨k, hk⟩ := eh
  by_cases squares : 1 ≤ q
  · exact from_cert_even even pairs c7_10_1_2_0 (Or.inl rfl) (by omega) (by omega) ⟨k-1, by omega⟩ total hM (by decide)
  rcases (show q=0 by omega) with rfl
  by_cases tails : 4 ≤ h
  · exact from_cert_even even pairs c7_10_0_4_0 (Or.inl rfl) (by omega) (by omega) ⟨k-2, by omega⟩ total hM (by decide)
  rcases (show h=2 by omega) with rfl
  rcases hn with rfl|rfl
  · exact from_cert_even even pairs c7_10_0_2_80 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)
  · exact from_cert_even even pairs c7_10_0_2_82 (Or.inr (by omega)) (by omega) (by omega) ⟨0, by omega⟩ total hM (by decide)

theorem realizes_even {n M : ℕ} [NeZero n] (even : Even n) (pairs : ConsecutivePairs n)
    (t q h : ℕ) (ht : 0 < t) (short : t ≤ 10) (eh : Even h) (hh : 2 ≤ h)
    (total : 7+3*t+4*q+h=M) (hM : 2*M < n) (hn : n = 2*M + 2 ∨ n = 2*M + 4)
    (exc : ¬(t = 1 ∧ q = 0 ∧ h = 2)) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n t q 0 h) := by
  rcases (show t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact short7_1 even pairs q h eh hh total hM hn (fun ⟨hq, hh'⟩ => exc ⟨rfl, hq, hh'⟩)
  · exact short7_2 even pairs q h eh hh total hM hn
  · exact short7_3 even pairs q h eh hh total hM hn
  · exact short7_4 even pairs q h eh hh total hM hn
  · exact short7_5 even pairs q h eh hh total hM hn
  · exact short7_6 even pairs q h eh hh total hM hn
  · exact short7_7 even pairs q h eh hh total hM hn
  · exact short7_8 even pairs q h eh hh total hM hn
  · exact short7_9 even pairs q h eh hh total hM hn
  · exact short7_10 even pairs q h eh hh total hM hn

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

private def plan7_14 : MixedPlan := ⟨([4121, 4647, 5144, 5661, 6174, 6694, 7204, 7708, 8223, 8736, 9243, 9750, 10266, 10775] : List ℕ).map unpackPrefixTriangle,[],[⟨35,37⟩]⟩

private theorem prefixBase7_14 : Base 7 14 :=
  ⟨plan7_14,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_15 : MixedPlan := ⟨([4136, 4624, 5156, 5665, 6179, 6693, 7197, 7707, 8738, 9247, 9754, 10261, 11296, 11806, 12316] : List ℕ).map unpackPrefixTriangle,[],[⟨38,39⟩]⟩

private theorem prefixBase7_15 : Base 7 15 :=
  ⟨plan7_15,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_16 : MixedPlan := ⟨([4120, 4638, 5162, 5675, 6188, 6681, 7199, 7715, 8229, 8738, 9245, 9755, 10268, 10788, 11297, 11802] : List ℕ).map unpackPrefixTriangle,[],[⟨40,41⟩]⟩

private theorem prefixBase7_16 : Base 7 16 :=
  ⟨plan7_16,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_17 : MixedPlan := ⟨([4124, 4639, 5170, 5680, 6189, 6694, 7198, 7719, 8218, 8736, 9250, 9765, 10267, 10777, 11297, 11811, 12317] : List ℕ).map unpackPrefixTriangle,[],[⟨41,43⟩]⟩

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

private def plan7_21 : MixedPlan := ⟨([4137, 4644, 5158, 6200, 6710, 7220, 7712, 8222, 8759, 9779, 10284, 10781, 11307, 11813, 12327, 12834, 13343, 13859, 14369, 5674, 9256] : List ℕ).map unpackPrefixTriangle,[],[⟨69,71⟩]⟩

private theorem prefixBase7_21 : Base 7 21 :=
  ⟨plan7_21,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_22 : MixedPlan := ⟨([4133, 4648, 5177, 5696, 6180, 6714, 7198, 7739, 8223, 8755, 9250, 9782, 10290, 10793, 11307, 11809, 12327, 12835, 13358, 13866, 14374, 14880] : List ℕ).map unpackPrefixTriangle,[],[⟨53,55⟩]⟩

private theorem prefixBase7_22 : Base 7 22 :=
  ⟨plan7_22,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_24 : MixedPlan := ⟨([4128, 4646, 5164, 5696, 6199, 6722, 7227, 7726, 8257, 8767, 9269, 9767, 10292, 10788, 11298, 11827,
    12333, 12835, 13362, 13867, 14385, 14881, 15408, 15909] : List ℕ).map unpackPrefixTriangle,[],[⟨41,42⟩]⟩

private theorem prefixBase7_24 : Base 7 24 :=
  ⟨plan7_24,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_25 : MixedPlan := ⟨([4129, 4681, 5180, 5671, 6180, 6718, 7208, 7714, 8259, 8767, 9274, 9780, 10275, 10809, 11306, 11819, 12332, 12856, 13358, 13862, 14387, 14893, 15407, 15925, 16421] : List ℕ).map unpackPrefixTriangle,[],[⟨59,61⟩]⟩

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

private def plan7_29 : MixedPlan := ⟨([4183, 4661, 5204, 5714, 6224, 7218, 7731, 8246, 8772, 9255, 9776, 10311, 10807, 11320, 11813, 12360, 12861, 13355, 14382, 14907, 15407, 15930, 16425, 16938, 17457, 17964, 18477, 6683, 19508] : List ℕ).map unpackPrefixTriangle,[],[⟨63,65⟩]⟩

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

private def plan7_37 : MixedPlan := ⟨([4201, 4654, 5190, 5735, 6252, 6754, 7219, 7725, 8253, 8751, 9265, 9825, 10294, 10848, 11330, 11847, 12357, 12853, 13398, 13903, 14417, 14921, 15417, 15931, 16456, 16952, 17484, 18004, 18514, 19006, 19519, 20036, 20555, 21042, 21562, 22068, 22576] : List ℕ).map unpackPrefixTriangle,[],[⟨83,85⟩]⟩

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

private def plan7_41 : MixedPlan := ⟨([4218, 4731, 5224, 5748, 6263, 6709, 7227, 7785, 8246, 8773, 9311, 9788, 10302, 10860, 11348, 11874, 12340, 12872, 13411, 13904, 14385, 14919, 15415, 15930, 16467, 16964, 17464, 17995, 18520, 19001, 19521, 20055, 20558, 21053, 21554, 22090, 22595, 23091, 23615, 24145, 24640] : List ℕ).map unpackPrefixTriangle,[],[⟨91,93⟩]⟩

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

private def plan7_45 : MixedPlan := ⟨([4206, 4733, 5173, 5765, 6246, 6721, 7294, 7792, 8264, 8778, 9283, 9784, 10363, 10859, 11372, 11846, 12348, 12857, 13428, 13928, 14404, 14909, 15422, 15978, 16493, 17001, 17477, 17979, 18513, 19042, 19529, 20051, 20535, 21071, 21562, 22070, 22608, 23116, 23638, 24130, 24647, 25175, 25689, 26176, 26701] : List ℕ).map unpackPrefixTriangle,[],[⟨99,101⟩]⟩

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

private def plan7_49 : MixedPlan := ⟨([4244, 4667, 5254, 5694, 6204, 6783, 7262, 7757, 8259, 8836, 9277, 9842, 10365, 10862, 11330, 11851, 12400, 12930, 13375, 13917, 14458, 15456, 15936, 16966, 17465, 17996, 18519, 19061, 19560, 20068, 20549, 21057, 21603, 22094, 22608, 23141, 23634, 24169, 24647, 25146, 25685, 26214, 26710, 27226, 27745, 28234, 28753, 14966, 16468] : List ℕ).map unpackPrefixTriangle,[],[⟨113,115⟩]⟩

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

private def plan7_54 : MixedPlan := ⟨([4169, 4764, 5274, 5698, 6250, 6796, 7236, 7815, 8322, 8808, 9357, 9800, 10391, 10816, 11389, 11847, 12408, 12875, 13382, 13935, 14410, 14958, 15427, 15996, 16510, 17012, 17486, 18047, 18515, 19006, 19561, 20037, 20569, 21079, 21584, 22106, 22629, 23126, 23675, 24159, 24664, 25684, 26221, 26739, 27215, 28253, 28779, 29297, 29799, 30306, 30812, 31308, 25205, 27762] : List ℕ).map unpackPrefixTriangle,[],[⟨63,65⟩]⟩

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

private def plan7_69 : MixedPlan := ⟨([4273, 4704, 5288, 5802, 6258, 6784, 7274, 7863, 8294, 9402, 10333, 10940, 11376, 11960, 12479, 12989, 13449, 14003, 14466, 15035, 15533, 15963, 16564, 16974, 17512, 18008, 18521, 19038, 19542, 20065, 20579, 21084, 21657, 22119, 22683, 23200, 23700, 24207, 24721, 25247, 25751, 26228, 26774, 27215, 27790, 28277, 28781, 29303, 29804, 30323, 30807, 31353, 31851, 32357, 32917, 33415, 33887, 34381, 34945, 35413, 35980, 36433, 36954, 37474, 37971, 38500, 38992, 42094, 43135] : List ℕ).map unpackPrefixTriangle,[],[⟨17,19⟩]⟩

private theorem prefixBase7_69 : Base 7 69 :=
  ⟨plan7_69,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_70 : MixedPlan := ⟨([4219, 4716, 5240, 5714, 6222, 6809, 7259, 7784, 8271, 8877, 9392, 9907, 10423, 10948, 11351, 11964, 12477, 12881, 13464, 13910, 14436, 14946, 15545, 16049, 16495, 17064, 17492, 18090, 18578, 19109, 19544, 20128, 20601, 21148, 21600, 22115, 22608, 23142, 23724, 24208, 24673, 25225, 25734, 26219, 26707, 27252, 27758, 28314, 28835, 29334, 29825, 30363, 30834, 31364, 31877, 32397, 32871, 33395, 33932, 34396, 34964, 35440, 35962, 36491, 36949, 37465, 37989, 38525, 39048, 39518] : List ℕ).map unpackPrefixTriangle,[],[⟨149,151⟩]⟩

private theorem prefixBase7_70 : Base 7 70 :=
  ⟨plan7_70,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_72 : MixedPlan := ⟨([4244, 4697, 5327, 5834, 6256, 6769, 7251, 7760, 8401, 8798, 9297, 9812, 10438, 10947, 11364, 11862,
    12445, 12974, 13441, 14002, 14477, 14964, 15465, 16031, 16490, 17050, 17560, 18082, 18581, 19108, 19638, 20072,
    20598, 21102, 21684, 22187, 22615, 23205, 23634, 24225, 24739, 25173, 25773, 26229, 26751, 27283, 27736, 28293,
    28762, 29303, 29832, 30340, 30843, 31392, 31897, 32370, 32893, 33419, 33893, 34412, 34918, 35465, 35936, 36473,
    37004, 37506, 38038, 38544, 39032, 39531, 40051, 40541] : List ℕ).map unpackPrefixTriangle,[],[⟨91,92⟩]⟩

private theorem prefixBase7_72 : Base 7 72 :=
  ⟨plan7_72,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_73 : MixedPlan := ⟨([4312, 4805, 5231, 5718, 6355, 6748, 7255, 7843, 8397, 8873, 9342, 9822, 10385, 10860, 11456, 11952, 12483, 13003, 13499, 13938, 14439, 14941, 15497, 16066, 16467, 17070, 17493, 18095, 18513, 19095, 19598, 20052, 20578, 21081, 21662, 22120, 22663, 23221, 23640, 24210, 24719, 25224, 25699, 26283, 26733, 27256, 27796, 28332, 28778, 29311, 29792, 30367, 30880, 31323, 31897, 32363, 32900, 33413, 33908, 34454, 34916, 35423, 35979, 36470, 37004, 37486, 37970, 38502, 39002, 39548, 40048, 40573, 41088] : List ℕ).map unpackPrefixTriangle,[],[⟨155,157⟩]⟩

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

private def plan7_77 : MixedPlan := ⟨([4314, 4710, 5225, 5861, 6339, 6868, 7262, 7786, 8358, 8800, 9399, 9944, 10356, 10874, 11359, 11987, 12376, 12899, 13440, 14011, 14439, 15024, 15515, 15964, 16471, 17093, 17499, 18054, 18611, 19140, 19649, 20148, 20573, 21137, 21614, 22197, 22706, 23137, 23666, 24221, 24720, 25237, 25738, 26219, 26799, 27245, 27822, 28246, 28819, 29337, 29797, 30358, 30868, 31362, 31895, 32429, 32936, 33415, 33896, 34431, 34987, 35448, 35972, 36437, 36982, 37502, 38052, 38546, 39073, 39553, 40025, 40546, 41097, 41611, 42074, 42636, 43108] : List ℕ).map unpackPrefixTriangle,[],[⟨163,165⟩]⟩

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

private def plan7_81 : MixedPlan := ⟨([4210, 4849, 5238, 5737, 6247, 6836, 7370, 7861, 8407, 8939, 9322, 10337, 10974, 11459, 11880, 12508, 12912, 13485, 13917, 14533, 14940, 16062, 16478, 17067, 17506, 18010, 18632, 19045, 19569, 20070, 20686, 21126, 21640, 22116, 22710, 23135, 23694, 24203, 24779, 25223, 25777, 26295, 26780, 27244, 27781, 28334, 28771, 29328, 29785, 30318, 30905, 31389, 31894, 32347, 32927, 33429, 33968, 34400, 34980, 35457, 36007, 36500, 37022, 37541, 38054, 38553, 39084, 39594, 40082, 40579, 41071, 41640, 42091, 42626, 43131, 43629, 44151, 44696, 45201, 9888, 15522] : List ℕ).map unpackPrefixTriangle,[],[⟨209,211⟩]⟩

private theorem prefixBase7_81 : Base 7 81 :=
  ⟨plan7_81,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_82 : MixedPlan := ⟨([4321, 4849, 5326, 5808, 6341, 6768, 7274, 7772, 8315, 8908, 9319, 9828, 10369, 10927, 11496, 11991, 12493, 12954, 13449, 13925, 14548, 14975, 15579, 16086, 16576, 16989, 17506, 18054, 18626, 19110, 19558, 20062, 20624, 21203, 21615, 22121, 22735, 23238, 23665, 24155, 24692, 25274, 25696, 26243, 26809, 27329, 27793, 28360, 28771, 29344, 29839, 30397, 30888, 31384, 31935, 32365, 32892, 33457, 33900, 34394, 34931, 35493, 36001, 36462, 36982, 37526, 37992, 38495, 39063, 39591, 40053, 40589, 41090, 41630, 42120, 42593, 43150, 43682, 44154, 44679, 45170, 45715] : List ℕ).map unpackPrefixTriangle,[],[⟨171,173⟩]⟩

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

private def plan7_85 : MixedPlan := ⟨([4237, 4746, 5303, 5882, 6254, 6799, 7398, 7876, 8318, 8807, 9445, 9952, 10465, 10972, 11501, 12004, 12393, 13035, 13494, 14043, 14570, 14973, 15582, 16081, 16590, 17090, 17631, 18037, 18529, 19139, 19554, 20113, 20611, 21143, 21636, 22123, 22623, 23226, 23671, 24172, 24735, 25192, 25760, 26325, 26735, 27245, 27812, 28304, 28796, 29382, 30321, 30877, 31347, 31945, 32426, 32862, 33376, 33965, 34479, 34984, 35456, 36028, 36537, 36970, 37469, 38028, 38512, 39089, 39526, 40073, 40617, 41083, 41607, 42083, 42617, 43126, 43647, 44146, 44711, 45684, 46180, 46722, 47238, 29784, 51860] : List ℕ).map unpackPrefixTriangle,[],[⟨189,191⟩]⟩

private theorem prefixBase7_85 : Base 7 85 :=
  ⟨plan7_85,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_86 : MixedPlan := ⟨([4341, 4708, 5356, 5828, 6284, 6767, 7302, 7775, 8433, 8929, 9460, 9822, 10430, 10978, 11480, 11891, 12429, 13029, 13411, 13960, 14440, 15085, 15593, 16093, 16607, 17046, 17639, 18100, 18565, 19056, 19618, 20196, 20657, 21090, 21630, 22119, 22675, 23198, 23764, 24161, 24692, 25244, 25735, 26325, 26790, 27323, 27803, 28280, 28777, 29280, 29898, 30325, 30921, 31391, 31930, 32364, 32886, 33464, 33915, 34431, 34945, 35465, 35968, 36524, 37031, 37530, 38048, 38557, 39055, 39598, 40050, 40599, 41130, 41650, 42126, 42669, 43138, 43639, 44134, 44665, 45163, 45690, 46225, 46723, 47205, 47722] : List ℕ).map unpackPrefixTriangle,[],[⟨179,181⟩]⟩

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

private def plan7_90 : MixedPlan := ⟨([4347, 4842, 5376, 5894, 6251, 6790, 7422, 7821, 8335, 8962, 9444, 9864, 10398, 10875, 11514, 12029, 12394, 13027, 13553, 13966, 14497, 15005, 15567, 15974, 16617, 16995, 17511, 18020, 18570, 19055, 19595, 20128, 20710, 21141, 21698, 22124, 22710, 23770, 24248, 24752, 25250, 25805, 26318, 26846, 27237, 27873, 28345, 28836, 29396, 29836, 30388, 30851, 31415, 31911, 32366, 32892, 33450, 33945, 34469, 35019, 35473, 35945, 36979, 37496, 38059, 38522, 39078, 39549, 40136, 40616, 41141, 41570, 42179, 42605, 43134, 43683, 44159, 44661, 45206, 45680, 46198, 46764, 47208, 47744, 48257, 48761, 49265, 49816, 23111, 58514] : List ℕ).map unpackPrefixTriangle,[],[⟨215,217⟩]⟩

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

private def plan7_94 : MixedPlan := ⟨([4214, 4872, 5223, 5743, 6415, 7417, 8464, 8915, 9482, 9832, 10472, 10921, 11366, 11892, 12395, 12937, 13429, 14002, 14441, 15012, 15495, 16128, 16617, 17004, 17616, 18130, 18600, 19164, 19658, 20218, 20600, 21140, 21689, 22231, 22643, 23191, 23781, 24194, 24703, 25213, 25766, 26338, 26752, 27250, 27845, 28396, 28854, 29375, 29850, 30396, 30919, 31415, 31905, 32474, 32938, 33497, 33950, 34413, 34961, 35438, 36046, 36502, 37006, 37570, 38044, 38603, 39104, 39556, 40089, 40629, 41160, 41578, 42157, 42682, 43203, 43721, 44181, 44696, 45190, 45725, 46243, 46763, 47302, 47760, 48275, 48752, 49281, 49810, 50348, 50843, 51319, 51896, 62092, 69770] : List ℕ).map unpackPrefixTriangle,[],[⟨13,15⟩]⟩

private theorem prefixBase7_94 : Base 7 94 :=
  ⟨plan7_94,MixedPlan.valid_of_check (by decide +kernel)⟩

private def plan7_97 : MixedPlan := ⟨([4204, 4730, 5335, 5897, 6309, 6930, 7273, 7922, 8469, 8943, 9349, 9858, 10503, 11016, 11526, 11901, 12431, 13075, 13476, 13965, 14586, 14971, 15618, 16034, 16631, 17005, 17537, 18038, 18543, 19180, 19563, 20181, 20662, 21178, 21632, 22156, 22703, 23291, 23801, 24225, 24820, 25311, 25734, 26358, 26730, 27331, 27820, 28329, 28882, 29382, 29929, 30408, 30898, 31376, 31972, 32392, 32883, 33482, 34024, 34478, 34937, 35463, 35999, 36469, 37035, 37556, 38008, 38512, 39097, 39633, 40152, 40603, 41117, 41626, 42123, 42702, 43204, 43647, 44164, 44725, 45182, 45760, 46230, 46783, 47242, 47730, 48265, 48816, 49276, 49837, 50332, 50834, 51360, 51822, 52421, 52902, 53361] : List ℕ).map unpackPrefixTriangle,[],[⟨201,203⟩]⟩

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

private def plan7_101 : MixedPlan := ⟨([4400, 4744, 5242, 5752, 6361, 6908, 7441, 7911, 8469, 8843, 9442, 9871, 10445, 10896, 11464, 11931, 12573, 13072, 13423, 14104, 14500, 14982, 15635, 16062, 16536, 17158, 17666, 18070, 18675, 19068, 19712, 20078, 20751, 21253, 21632, 22257, 22637, 23244, 23789, 24280, 24827, 25294, 25760, 26306, 26770, 27254, 27862, 28272, 28892, 29301, 29944, 30377, 30839, 31374, 31859, 32503, 33007, 33516, 33919, 34417, 34939, 35555, 35969, 36477, 36980, 37563, 38095, 38595, 39125, 39562, 40144, 40599, 41162, 41648, 42142, 42636, 43174, 43677, 44180, 44658, 45268, 45743, 46298, 46760, 47286, 47742, 48269, 48812, 49325, 49845, 50311, 50877, 51354, 51909, 52354, 52857, 53434, 53893, 54419, 54943, 55479] : List ℕ).map unpackPrefixTriangle,[],[⟨209,211⟩]⟩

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

/- EvenMixed7 -/
section
open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

private theorem circulant_bulk_even {n M : ℕ} [NeZero n] (even : Even n)
    (t q h' : ℕ) (eh : Even h') (hh : 2 ≤ h') (total : 7+3*t+4*q+h' = M) (hM : 2*M < n)
    (hn : n = 2*M + 2 ∨ n = 2*M + 4) (exc : ¬(t = 1 ∧ q = 0 ∧ h' = 2)) :
    Realizes (Circulant n (Finset.Icc 1 M \ jumps 7)) (bulk n t q 0 h') := by
  have pairs := Cayley.consecutive_hamilton_even even
  by_cases small : 0 < t ∧ t ≤ 10
  · exact MixedSmall.realizes_even even pairs t q h' small.1 small.2 eh hh total hM hn exc
  · have ht : t = 0 ∨ 2*7 - 4 < t := by omega
    obtain ⟨P, ok⟩ := MixedTable.extend_to_all (w:=7) (fun t' _ _ h1 h2 => MixedTable.bounded7 t' h1 h2)
      (by omega) (by omega) ht
    obtain ⟨k, hk⟩ := eh
    exact P.complete_even even pairs (Or.inl rfl) ok (Nat.zero_le q) hh ⟨k-1, by omega⟩ total hM (by omega)

private theorem even_w7_case {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n)
    (t q h : ℕ) (hh : 2 ≤ h) (total : 7 + 3*t + 4*q + h = n/2 - 1)
    (exc1 : ¬(n = 26 ∧ 7 = 7 ∧ t = 1 ∧ h = 2))
    (exc2 : ¬(7 = 7 ∧ t = 1 ∧ q = 0 ∧ h = 3)) :
    ExtendsCirculant n 7 (bulk n t q 0 h) := by
  obtain ⟨m, hm⟩ := even
  have en : n = 2*m := by omega
  clear hm
  subst n
  have half : 2*m / 2 = m := by omega
  have j7 : jumps 7 = Finset.Icc 1 7 := if_neg (by omega)
  have sj7 : jumps 7 ⊆ Finset.Icc 1 (2*m/2) := by
    rw [j7, half]; intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  by_cases evenH : Even h
  · let M := m - 1
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y = m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half, adj_iff_jump sj, Finset.mem_singleton]
    have sA : Finset.Icc 1 M \ jumps 7 ⊆ Finset.Icc 1 (2*m/2) := by
      rw [half]; intro x hx; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1; apply Finset.mem_Icc.mpr; omega
    have exc : ¬(t = 1 ∧ q = 0 ∧ h = 2) := by
      rintro ⟨rfl, rfl, rfl⟩
      exact exc1 ⟨by omega, rfl, rfl, rfl⟩
    have cycles := circulant_bulk_even (n:=2*m) (M:=M) ⟨m, by omega⟩ t q h evenH hh (by dsimp [M]; omega)
      (by dsimp [M]; omega) (Or.inl (by dsimp [M]; omega)) exc
    refine ⟨J, diameterMatching_perfect ⟨m, by omega⟩, ?_, ?_⟩
    · intro x y he
      refine ⟨he.ne, fun hJ => ?_⟩
      have h1 := (adj_iff_jump sj7 x y).mp he
      have h2 := (adj x y).mp hJ
      rw [j7, Finset.mem_Icc] at h1
      omega
    · convert cycles using 1
      ext x y
      change ((x ≠ y ∧ ¬J.Adj x y) ∧ ¬(Circulant (2*m) (jumps 7)).Adj x y) ↔ _
      rw [adj, adj_iff_jump sj7, adj_iff_jump sA, Finset.mem_sdiff, Finset.mem_Icc]
      by_cases eq : x = y
      · subst y
        have : jump x x = 0 := by simp [jump]
        simp [this]
      · have hpos : 1 ≤ jump x y ∧ jump x y ≤ m := by
          have sum : (x - y).val + (y - x).val = 2*m := by
            rcases lt_or_gt_of_ne eq with hlt|hlt
            · rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.coe_sub_iff_le.mpr hlt.le]
              have : x.val < y.val := hlt; have := y.isLt; omega
            · rw [Fin.coe_sub_iff_le.mpr hlt.le, Fin.coe_sub_iff_lt.mpr hlt]
              have : y.val < x.val := hlt; have := x.isLt; omega
          have nz1 : (x - y).val ≠ 0 := by intro hz; exact eq (sub_eq_zero.mp (Fin.ext hz))
          have nz2 : (y - x).val ≠ 0 := by intro hz; exact eq (sub_eq_zero.mp (Fin.ext hz)).symm
          unfold jump; omega
        dsimp only [M]
        constructor
        · rintro ⟨⟨_, hne⟩, hnot7⟩
          exact ⟨⟨hpos.1, by omega⟩, hnot7⟩
        · rintro ⟨⟨_, hle⟩, hnot7⟩
          exact ⟨⟨eq, by omega⟩, hnot7⟩
  · have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k, hk⟩ := oddH
    let M := m - 2
    let top : Finset ℕ := {m - 1, m}
    let A := Finset.Icc 1 M \ jumps 7
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      rw [half]; intro x hx; simp only [top, Finset.mem_insert, Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sA : A ⊆ Finset.Icc 1 (2*m/2) := by
      rw [half]; intro x hx; have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1
      apply Finset.mem_Icc.mpr; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y ∈ top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    have exc : ¬(t = 1 ∧ q = 0 ∧ h - 1 = 2) := by
      rintro ⟨rfl, rfl, hh'⟩
      exact exc2 ⟨rfl, rfl, rfl, by omega⟩
    have body := circulant_bulk_even (n:=2*m) (M:=M) ⟨m, by omega⟩ t q (h - 1) ⟨k, by omega⟩ (by omega)
      (by dsimp [M]; omega) (by dsimp [M]; omega) (Or.inr (by dsimp [M]; omega)) exc
    have hprism := Prism.hamilton (m:=m) (by omega)
    refine ⟨J, Prism.perfect _, ?_, ?_⟩
    · intro x y he
      refine ⟨he.ne, fun hJ => ?_⟩
      have h1 := (adj_iff_jump sj7 x y).mp he
      have h2 := incl hJ
      rw [j7, Finset.mem_Icc] at h1
      simp only [top, Finset.mem_insert, Finset.mem_singleton] at h2
      omega
    · have hbul : bulk (2*m) t q 0 h = bulk (2*m) t q 0 (h - 1) + {2*m} := by
        simp only [bulk, rep]
        conv_lhs => rw [show h = (h - 1) + 1 by omega]
        rw [Multiset.replicate_add, Multiset.replicate_one, add_assoc]
      rw [hbul]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _ body hprism
      · intro x y hx
        have ha := (adj_iff_jump sA x y).mp hx
        have hmem := Finset.mem_sdiff.mp ha
        have hIcc := Finset.mem_Icc.mp hmem.1
        refine ⟨⟨hx.ne, fun hJ => ?_⟩, fun hG => hmem.2 ((adj_iff_jump sj7 x y).mp hG)⟩
        have ht := incl hJ
        simp only [top, Finset.mem_insert, Finset.mem_singleton] at ht
        dsimp [M] at hIcc
        omega
      · intro x y hx
        have ht := (adj_iff_jump st x y).mp hx.1
        refine ⟨⟨hx.1.ne, hx.2⟩, fun hG => ?_⟩
        have h1 := (adj_iff_jump sj7 x y).mp hG
        rw [j7, Finset.mem_Icc] at h1
        simp only [top, Finset.mem_insert, Finset.mem_singleton] at ht
        omega
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((x ≠ y ∧ ¬J.Adj x y) ∧ ¬(Circulant (2*m) (jumps 7)).Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st, adj_iff_jump sA, Finset.mem_sdiff, Finset.mem_Icc]
          have hpos : 1 ≤ jump x y ∧ jump x y ≤ m := by
            have sum : (x - y).val + (y - x).val = 2*m := by
              rcases lt_or_gt_of_ne he.1.1 with hlt|hlt
              · rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.coe_sub_iff_le.mpr hlt.le]
                have : x.val < y.val := hlt; have := y.isLt; omega
              · rw [Fin.coe_sub_iff_le.mpr hlt.le, Fin.coe_sub_iff_lt.mpr hlt]
                have : y.val < x.val := hlt; have := x.isLt; omega
            have nz1 : (x - y).val ≠ 0 := by intro hz; exact he.1.1 (sub_eq_zero.mp (Fin.ext hz))
            have nz2 : (y - x).val ≠ 0 := by intro hz; exact he.1.1 (sub_eq_zero.mp (Fin.ext hz)).symm
            unfold jump; omega
          have hnot7 : jump x y ∉ jumps 7 := fun h7 => he.2 ((adj_iff_jump sj7 x y).mpr h7)
          simp only [top, Finset.mem_insert, Finset.mem_singleton, he.1.2, not_false_eq_true, and_true, hnot7, M]
          omega

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H4]
  intro n ev hn inst w t q h hw hh wt exc1 exc2
  subst w
  exact even_w7_case ev hn t q h hh wt exc1 exc2.2.1

end
