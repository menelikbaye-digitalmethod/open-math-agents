import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1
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

/- MixedRows -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleRow where
  a : ℕ
  b : ℕ
  c : ℕ

def TriangleRow.labels (R : TriangleRow) := [R.a,R.b,R.c]

def TriangleRow.valid (R : TriangleRow) (N : ℕ) := R.a+R.b=R.c ∨ R.a+R.b+R.c=N

instance TriangleRow.decidableValid (R : TriangleRow) (N : ℕ) : Decidable (R.valid N) := by unfold TriangleRow.valid; infer_instance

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

end TwoHams
end

/- EvenHard -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams.EvenHard

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
local instance {n : ℕ} [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case22 : ExtendsCirculant 22 4 (bulk 22 1 0 0 3) := by
  let R : TriangleRow := ⟨5,7,10⟩
  have orbit := R.realizes (n:=22) (N:=22) (Or.inr rfl) (by decide) (by decide) (by unfold Short; decide)
  let S := R.labels.toFinset
  let D : Finset ℕ := {6,8,9}
  let rows : List (List (Fin 22)) := [[4,12,18,9,1,10,2,16,7,15,21,13,5,14,8,0,6,19,3,17,11,20],[20,7,1,14,6,15,2,18,4,10,19,13,0,16,8,17,9,3,11,5,21,12],[15,1,17,4,13,7,21,8,2,11,19,5,18,10,16,3,12,6,20,14,0,9]]
  have ham : Realizes (Circulant 22 D) (rep 3 22) := Table.realizes _ rows _ (by decide +kernel) (by decide +kernel)
  have front := join_jumps (n:=22) (S:=S) (T:=D) (by unfold Short; decide) (by decide) orbit ham
  have eq : S ∪ D=Finset.Icc 1 10 \ jumps 4 := by decide
  rw [eq] at front
  have all := complete_prefix_even (n:=22) (q:=0) (h:=0) (by decide) (by decide) (by decide) (by decide) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Nat.one_mul,Multiset.replicate_zero,zero_add,add_zero] using all

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem case28 : ExtendsCirculant 28 7 (bulk 28 1 0 0 3) := by
  let R : TriangleRow := ⟨8,9,11⟩
  have orbit := R.realizes (n:=28) (N:=28) (Or.inr rfl) (by decide) (by decide) (by unfold Short; decide)
  let S := R.labels.toFinset
  let D : Finset ℕ := {10,12,13}
  let rows : List (List (Fin 28)) := [[23,8,18,6,22,7,19,1,17,4,16,3,15,27,12,0,10,26,14,2,20,5,21,11,24,9,25,13],[26,13,3,21,8,20,10,23,7,25,15,0,18,5,17,2,12,22,4,19,9,27,14,24,6,16,1,11],[18,2,15,5,23,11,27,17,7,20,4,14,1,13,0,16,26,8,24,12,25,10,22,9,21,6,19,3]]
  have ham : Realizes (Circulant 28 D) (rep 3 28) := Table.realizes _ rows _ (by decide +kernel) (by decide +kernel)
  have front := join_jumps (n:=28) (S:=S) (T:=D) (by unfold Short; decide) (by decide) orbit ham
  have eq : S ∪ D=Finset.Icc 1 13 \ jumps 7 := by decide
  rw [eq] at front
  have all := complete_prefix_even (n:=28) (q:=0) (h:=0) (by decide) (by decide) (by decide) (by decide) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Nat.one_mul,Multiset.replicate_zero,zero_add,add_zero] using all

end TwoHams.EvenHard
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3]
  intro n ev hn inst w hw total
  obtain ⟨d,hd⟩ := ev
  rcases hw with rfl|rfl
  · obtain rfl : n=22 := by omega
    exact EvenHard.case22
  · obtain rfl : n=28 := by omega
    exact EvenHard.case28
