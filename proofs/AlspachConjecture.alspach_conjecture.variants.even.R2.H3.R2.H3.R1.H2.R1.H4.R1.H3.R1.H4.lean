import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-! Difference partitions for even-order cycle decompositions.

Balanced quintuples of differences yield pentagons by translation. The two
other differences in the initial interval yield Hamilton cycles, and the
upper interval supplies the remaining Hamilton cycles and a perfect matching.

The cycle constructions, Hamilton decompositions and Langford extension are
from AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H4.R1.H3.R1.H3.
-/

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

private theorem empty_jumps : Realizes (Circulant n ∅) 0 := by
  classical
  refine ⟨0, ?_, by simp [lengths]⟩
  intro e he
  obtain ⟨_,h,_⟩ := (circulant_edge_iff (by simp [Short]) _).mp (mem_edgeFinset.mp he)
  simp at h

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
    simpa [empty,rep] using empty_jumps (n := n)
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
end

/- Completing the upper interval -/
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

theorem complete_prefix_even {n b w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + rep h n) := by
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
  obtain ⟨J,perfect,matching,tail⟩ := upper_including_zero even hn sum
  rw [complement_interval b (by omega)] at matching tail
  let G := completeGraph (Fin n) \ J.spanningCoe
  have incl : B ≤ G := by
    intro x y he
    exact ⟨he.ne, fun hm => (matching hm).2 he⟩
  have rest : Realizes (G \ B) (rep h n) := by
    convert tail using 1
    ext x y
    change ((x≠y ∧ ¬J.Adj x y) ∧ ¬B.Adj x y) ↔ ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y)
    tauto
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base rest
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
  | nil => simpa [rep] using empty_jumps (n := n)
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

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

end TwoHams
end

/- EvenPentagonPlans -/
section
open SimpleGraph
namespace TwoHams

def PentagonPlan.EvenPair (P : PentagonPlan) := P.u+1=P.v ∨ Odd P.u

instance (P : PentagonPlan) : Decidable P.EvenPair := by unfold PentagonPlan.EvenPair; infer_instance

theorem PentagonPlan.realizes_even {n w r h : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (P : PentagonPlan) (ok : P.Valid w r) (pair : P.EvenPair)
    (hh : 2 ≤ h) (total : w+5*r+h=n/2-1) :
    ExtendsCirculant n w (bulk n 0 0 r h) := by
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  have union : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have sh : Short n (Q ∪ D) := by
    rw [union]; intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    dsimp [B] at this; omega
  have base := pentagon_rows P.rows balanced (List.nodup_append'.mp nd).1
    (fun d hd => sh _ (Finset.mem_union_left D hd))
  have su := sh P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := sh P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have ham : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa [D,←eq] using Cayley.consecutive_hamilton_even even P.u su.1 (by omega)
    · have od : Odd P.u := (show P.u+1=P.v ∨ Odd P.u from pair).resolve_left (by omega)
      simpa [D,←eq] using even_distance_two_odd even od su.1 (by omega)
  have dis : Disjoint Q D := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    apply (List.nodup_append'.mp nd).2.2 (List.mem_toFinset.mp hd)
    simpa [D] using hd'
  have front := join_jumps sh dis base ham
  rw [union,len] at front
  have all := complete_prefix_even (h:=h-2) even (by omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero,
    add_assoc,←Multiset.replicate_add,show 2+(h-2)=h by omega] using all

def EvenPentagonPlan (w r : ℕ) := ∃ P : PentagonPlan, P.Valid w r ∧ P.EvenPair

theorem EvenPentagonPlan.extend {w s m : ℕ} (base : EvenPentagonPlan w s)
    (block : PentagonBlock (w+5*s+2) m) : EvenPentagonPlan w (s+m) := by
  obtain ⟨P,ok,even⟩ := base
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : PentagonPlan := ⟨P.rows++L,P.u,P.v⟩
  refine ⟨Q,?_,even⟩
  obtain ⟨len,oldBalanced,nd,uv,cov⟩ := ok
  change (PentagonPlan.mk (P.rows++L) P.u P.v).Valid w (s+m)
  refine ⟨?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (oldBalanced x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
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

namespace TwoHams.WidthEight

/-- At the bottom of the interval, each balanced row gives five signed
differences for a pentagon, and the final two differences give two Hamilton cycles. -/
private def plan : ℕ → PentagonPlan
  | 0 => ⟨[],9,10⟩
  | 2 => ⟨[⟨9,12,14,15,20⟩, ⟨10,11,13,16,18⟩],17,19⟩
  | 3 => ⟨[⟨9,10,19,18,20⟩, ⟨11,13,14,16,22⟩, ⟨12,15,17,21,23⟩],24,25⟩
  | 4 => ⟨[⟨9,10,17,13,23⟩, ⟨11,15,18,19,25⟩, ⟨12,21,22,27,28⟩, ⟨14,16,20,24,26⟩],29,30⟩
  | 5 => ⟨[⟨9,13,20,12,30⟩, ⟨10,18,26,22,32⟩, ⟨11,15,25,23,28⟩, ⟨14,16,21,24,27⟩,
      ⟨17,19,29,31,34⟩],33,35⟩
  | 6 => ⟨[⟨9,16,28,22,31⟩, ⟨10,12,34,26,30⟩, ⟨11,17,33,21,40⟩, ⟨13,15,18,14,32⟩,
      ⟨19,23,25,29,38⟩, ⟨20,24,27,35,36⟩],37,39⟩
  | 7 => ⟨[⟨9,14,19,18,24⟩, ⟨10,32,38,37,43⟩, ⟨11,29,41,39,42⟩, ⟨12,13,30,15,40⟩,
      ⟨16,20,25,28,33⟩, ⟨17,22,26,31,34⟩, ⟨21,23,27,35,36⟩],44,45⟩
  | 8 => ⟨[⟨9,17,21,10,37⟩, ⟨11,24,35,32,38⟩, ⟨12,18,33,22,41⟩, ⟨13,29,45,43,44⟩,
      ⟨14,23,36,25,48⟩, ⟨15,20,34,27,42⟩, ⟨16,19,39,28,46⟩, ⟨26,30,31,40,47⟩],49,50⟩
  | 9 => ⟨[⟨9,30,41,33,47⟩, ⟨10,23,31,22,42⟩, ⟨11,19,48,29,49⟩, ⟨12,26,36,24,50⟩,
      ⟨13,35,43,45,46⟩, ⟨14,17,25,18,38⟩, ⟨15,21,52,34,54⟩, ⟨16,28,44,37,51⟩,
      ⟨20,27,32,39,40⟩],53,55⟩
  | 10 => ⟨[⟨9,23,40,30,42⟩, ⟨10,13,48,15,56⟩, ⟨11,16,47,35,39⟩, ⟨12,29,36,19,58⟩,
      ⟨14,25,41,26,54⟩, ⟨17,22,53,43,49⟩, ⟨18,32,51,46,55⟩, ⟨20,21,24,28,37⟩,
      ⟨27,31,44,50,52⟩, ⟨33,34,38,45,60⟩],57,59⟩
  | 11 => ⟨[⟨9,45,49,44,59⟩, ⟨10,14,52,35,41⟩, ⟨11,33,50,43,51⟩, ⟨12,17,57,26,60⟩,
      ⟨13,16,53,28,54⟩, ⟨15,19,37,24,47⟩, ⟨18,22,56,34,62⟩, ⟨20,27,58,42,63⟩,
      ⟨21,32,38,36,55⟩, ⟨23,29,40,31,61⟩, ⟨25,30,39,46,48⟩],64,65⟩
  | 12 => ⟨[⟨9,20,36,13,52⟩, ⟨10,46,48,37,67⟩, ⟨11,31,60,47,55⟩, ⟨12,44,63,54,65⟩,
      ⟨14,26,30,29,41⟩, ⟨15,22,49,27,59⟩, ⟨16,33,64,56,57⟩, ⟨17,18,58,43,50⟩,
      ⟨19,32,45,34,62⟩, ⟨21,25,28,23,51⟩, ⟨24,35,40,38,61⟩, ⟨39,42,53,66,68⟩],69,70⟩
  | 13 => ⟨[⟨9,11,30,21,29⟩, ⟨10,25,65,37,63⟩, ⟨12,34,62,41,67⟩, ⟨13,15,51,35,44⟩,
      ⟨14,46,59,45,74⟩, ⟨16,43,61,50,70⟩, ⟨17,39,64,54,66⟩, ⟨18,42,56,48,68⟩,
      ⟨19,24,69,52,60⟩, ⟨20,47,53,49,71⟩, ⟨22,23,31,36,40⟩, ⟨26,27,33,28,58⟩,
      ⟨32,38,57,55,72⟩],73,75⟩
  | 14 => ⟨[⟨9,22,38,29,40⟩, ⟨10,26,60,25,71⟩, ⟨11,45,51,32,75⟩, ⟨12,18,65,21,74⟩,
      ⟨13,15,69,41,56⟩, ⟨14,19,47,37,43⟩, ⟨16,42,64,49,73⟩, ⟨17,24,78,57,62⟩,
      ⟨20,27,36,31,52⟩, ⟨23,33,58,48,66⟩, ⟨28,35,53,55,61⟩, ⟨30,39,70,67,72⟩,
      ⟨34,50,59,63,80⟩, ⟨44,46,54,68,76⟩],77,79⟩
  | 15 => ⟨[⟨9,35,72,43,73⟩, ⟨10,37,82,46,83⟩, ⟨11,32,74,42,75⟩, ⟨12,30,78,41,79⟩,
      ⟨13,28,80,40,81⟩, ⟨14,36,70,49,71⟩, ⟨15,25,76,39,77⟩, ⟨16,38,68,53,69⟩,
      ⟨17,31,64,47,65⟩, ⟨18,34,66,51,67⟩, ⟨19,27,62,45,63⟩, ⟨20,33,60,52,61⟩,
      ⟨21,24,58,44,59⟩, ⟨22,29,56,50,57⟩, ⟨23,26,54,48,55⟩],84,85⟩
  | 16 => ⟨[⟨9,34,85,42,86⟩, ⟨10,35,87,44,88⟩, ⟨11,38,75,48,76⟩, ⟨12,43,83,54,84⟩,
      ⟨13,27,77,39,78⟩, ⟨14,40,79,53,80⟩, ⟨15,31,81,45,82⟩, ⟨16,26,69,41,70⟩,
      ⟨17,36,71,52,72⟩, ⟨18,30,67,47,68⟩, ⟨19,32,73,50,74⟩, ⟨20,37,65,56,66⟩,
      ⟨21,29,63,49,64⟩, ⟨22,25,61,46,62⟩, ⟨23,33,59,55,60⟩, ⟨24,28,57,51,58⟩],89,90⟩
  | 17 => ⟨[⟨9,34,92,41,94⟩, ⟨10,48,84,57,85⟩, ⟨11,33,86,43,87⟩, ⟨12,31,82,42,83⟩,
      ⟨13,35,80,47,81⟩, ⟨14,39,78,52,79⟩, ⟨15,44,88,58,89⟩, ⟨16,40,90,55,91⟩,
      ⟨17,37,72,53,73⟩, ⟨18,29,74,46,75⟩, ⟨19,36,76,54,77⟩, ⟨20,26,70,45,71⟩,
      ⟨21,30,66,50,67⟩, ⟨22,38,68,59,69⟩, ⟨23,27,64,49,65⟩, ⟨24,28,62,51,63⟩,
      ⟨25,32,60,56,61⟩],93,95⟩
  | 18 => ⟨[⟨9,49,98,56,100⟩, ⟨10,39,91,48,92⟩, ⟨11,34,87,44,88⟩, ⟨12,29,81,40,82⟩,
      ⟨13,30,93,42,94⟩, ⟨14,37,85,50,86⟩, ⟨15,46,95,60,96⟩, ⟨16,43,79,58,80⟩,
      ⟨17,35,89,51,90⟩, ⟨18,45,75,62,76⟩, ⟨19,41,73,59,74⟩, ⟨20,36,77,55,78⟩,
      ⟨21,27,71,47,72⟩, ⟨22,31,83,52,84⟩, ⟨23,32,69,54,70⟩, ⟨24,38,67,61,68⟩,
      ⟨25,33,65,57,66⟩, ⟨26,28,63,53,64⟩],97,99⟩
  | 20 => ⟨[⟨9,59,95,67,96⟩, ⟨10,55,97,64,98⟩, ⟨11,37,103,47,104⟩, ⟨12,52,107,63,108⟩,
      ⟨13,36,93,48,94⟩, ⟨14,33,89,46,90⟩, ⟨15,42,99,56,100⟩, ⟨16,38,101,53,102⟩,
      ⟨17,41,105,57,106⟩, ⟨18,43,91,60,92⟩, ⟨19,32,87,50,88⟩, ⟨20,30,85,49,86⟩,
      ⟨21,34,81,54,82⟩, ⟨22,45,83,66,84⟩, ⟨23,29,77,51,78⟩, ⟨24,39,79,62,80⟩,
      ⟨25,44,75,68,76⟩, ⟨26,40,73,65,74⟩, ⟨27,35,71,61,72⟩, ⟨28,31,69,58,70⟩],109,110⟩
  | 21 => ⟨[⟨9,34,112,41,114⟩, ⟨10,59,100,68,101⟩, ⟨11,55,108,65,109⟩, ⟨12,36,96,47,97⟩,
      ⟨13,54,104,66,105⟩, ⟨14,39,106,52,107⟩, ⟨15,48,110,62,111⟩, ⟨16,45,92,60,93⟩,
      ⟨17,51,102,67,103⟩, ⟨18,46,90,63,91⟩, ⟨19,32,94,50,95⟩, ⟨20,30,88,49,89⟩,
      ⟨21,37,98,57,99⟩, ⟨22,35,86,56,87⟩, ⟨23,31,84,53,85⟩, ⟨24,38,82,61,83⟩,
      ⟨25,40,80,64,81⟩, ⟨26,33,76,58,77⟩, ⟨27,44,78,70,79⟩, ⟨28,42,74,69,75⟩,
      ⟨29,43,72,71,73⟩],113,115⟩
  | 22 => ⟨[⟨9,37,118,44,120⟩, ⟨10,63,103,72,104⟩, ⟨11,58,105,68,106⟩, ⟨12,38,99,49,100⟩,
      ⟨13,57,113,69,114⟩, ⟨14,43,115,56,116⟩, ⟨15,41,111,55,112⟩, ⟨16,39,109,54,110⟩,
      ⟨17,31,95,47,96⟩, ⟨18,35,97,52,98⟩, ⟨19,53,107,71,108⟩, ⟨20,45,101,64,102⟩,
      ⟨21,50,93,70,94⟩, ⟨22,46,91,67,92⟩, ⟨23,51,89,73,90⟩, ⟨24,36,87,59,88⟩,
      ⟨25,42,85,66,86⟩, ⟨26,40,81,65,82⟩, ⟨27,48,79,74,80⟩, ⟨28,34,83,61,84⟩,
      ⟨29,32,77,60,78⟩, ⟨30,33,75,62,76⟩],117,119⟩
  | 24 => ⟨[⟨9,46,111,54,112⟩, ⟨10,58,119,67,120⟩, ⟨11,68,107,78,108⟩, ⟨12,64,117,75,118⟩,
      ⟨13,61,103,73,104⟩, ⟨14,35,125,48,126⟩, ⟨15,39,115,53,116⟩, ⟨16,65,101,80,102⟩,
      ⟨17,36,113,52,114⟩, ⟨18,40,121,57,122⟩, ⟨19,37,123,55,124⟩, ⟨20,41,99,60,100⟩,
      ⟨21,50,127,70,128⟩, ⟨22,51,105,72,106⟩, ⟨23,44,109,66,110⟩, ⟨24,56,95,79,96⟩,
      ⟨25,38,97,62,98⟩, ⟨26,49,91,74,92⟩, ⟨27,33,93,59,94⟩, ⟨28,42,89,69,90⟩,
      ⟨29,43,85,71,86⟩, ⟨30,34,87,63,88⟩, ⟨31,47,83,77,84⟩, ⟨32,45,81,76,82⟩],129,130⟩
  | 25 => ⟨[⟨9,74,132,81,134⟩, ⟨10,46,130,55,131⟩, ⟨11,37,128,47,129⟩, ⟨12,68,112,79,113⟩,
      ⟨13,60,116,72,117⟩, ⟨14,39,108,52,109⟩, ⟨15,56,126,70,127⟩, ⟨16,61,124,76,125⟩,
      ⟨17,57,118,73,119⟩, ⟨18,34,104,51,105⟩, ⟨19,36,120,54,121⟩, ⟨20,43,122,62,123⟩,
      ⟨21,44,114,64,115⟩, ⟨22,42,110,63,111⟩, ⟨23,49,100,71,101⟩, ⟨24,59,98,82,99⟩,
      ⟨25,53,102,77,103⟩, ⟨26,58,106,83,107⟩, ⟨27,41,96,67,97⟩, ⟨28,38,94,65,95⟩,
      ⟨29,50,92,78,93⟩, ⟨30,40,90,69,91⟩, ⟨31,45,88,75,89⟩, ⟨32,35,86,66,87⟩,
      ⟨33,48,84,80,85⟩],133,135⟩
  | 26 => ⟨[⟨9,37,138,44,140⟩, ⟨10,60,117,69,118⟩, ⟨11,36,103,46,104⟩, ⟨12,61,135,72,136⟩,
      ⟨13,63,127,75,128⟩, ⟨14,64,129,77,130⟩, ⟨15,39,111,53,112⟩, ⟨16,67,115,82,116⟩,
      ⟨17,41,119,57,120⟩, ⟨18,66,133,83,134⟩, ⟨19,38,113,56,114⟩, ⟨20,59,131,78,132⟩,
      ⟨21,35,101,55,102⟩, ⟨22,49,123,70,124⟩, ⟨23,62,121,84,122⟩, ⟨24,42,125,65,126⟩,
      ⟨25,47,105,71,106⟩, ⟨26,43,107,68,108⟩, ⟨27,50,109,76,110⟩, ⟨28,52,99,79,100⟩,
      ⟨29,58,95,86,96⟩, ⟨30,45,97,74,98⟩, ⟨31,51,93,81,94⟩, ⟨32,54,91,85,92⟩,
      ⟨33,48,89,80,90⟩, ⟨34,40,87,73,88⟩],137,139⟩
  | 28 => ⟨[⟨9,77,139,85,140⟩, ⟨10,55,143,64,144⟩, ⟨11,66,141,76,142⟩, ⟨12,41,115,52,116⟩,
      ⟨13,74,145,86,146⟩, ⟨14,37,109,50,110⟩, ⟨15,68,135,82,136⟩, ⟨16,48,127,63,128⟩,
      ⟨17,44,125,60,126⟩, ⟨18,71,133,88,134⟩, ⟨19,69,123,87,124⟩, ⟨20,42,119,61,120⟩,
      ⟨21,39,111,59,112⟩, ⟨22,70,129,91,130⟩, ⟨23,43,147,65,148⟩, ⟨24,67,137,90,138⟩,
      ⟨25,38,113,62,114⟩, ⟨26,54,131,79,132⟩, ⟨27,58,117,84,118⟩, ⟨28,46,121,73,122⟩,
      ⟨29,53,107,81,108⟩, ⟨30,51,105,80,106⟩, ⟨31,45,103,75,104⟩, ⟨32,47,99,78,100⟩,
      ⟨33,40,101,72,102⟩, ⟨34,56,97,89,98⟩, ⟨35,49,95,83,96⟩, ⟨36,57,93,92,94⟩],149,150⟩
  | 29 => ⟨[⟨9,39,152,46,154⟩, ⟨10,64,144,73,145⟩, ⟨11,75,150,85,151⟩, ⟨12,83,114,94,115⟩,
      ⟨13,45,140,57,141⟩, ⟨14,40,124,53,125⟩, ⟨15,38,146,52,147⟩, ⟨16,66,136,81,137⟩,
      ⟨17,51,132,67,133⟩, ⟨18,60,134,77,135⟩, ⟨19,43,126,61,127⟩, ⟨20,74,138,93,139⟩,
      ⟨21,48,130,68,131⟩, ⟨22,70,112,91,113⟩, ⟨23,56,142,78,143⟩, ⟨24,65,120,88,121⟩,
      ⟨25,47,122,71,123⟩, ⟨26,54,116,79,117⟩, ⟨27,69,148,95,149⟩, ⟨28,62,118,89,119⟩,
      ⟨29,58,128,86,129⟩, ⟨30,63,110,92,111⟩, ⟨31,42,108,72,109⟩, ⟨32,59,104,90,105⟩,
      ⟨33,55,106,87,107⟩, ⟨34,49,102,82,103⟩, ⟨35,50,100,84,101⟩, ⟨36,41,98,76,99⟩,
      ⟨37,44,96,80,97⟩],153,155⟩
  | 30 => ⟨[⟨9,39,158,46,160⟩, ⟨10,52,143,61,144⟩, ⟨11,49,151,59,152⟩, ⟨12,83,145,94,146⟩,
      ⟨13,80,141,92,142⟩, ⟨14,82,129,95,130⟩, ⟨15,72,123,86,124⟩, ⟨16,40,153,55,154⟩,
      ⟨17,42,137,58,138⟩, ⟨18,68,127,85,128⟩, ⟨19,70,139,88,140⟩, ⟨20,45,155,64,156⟩,
      ⟨21,69,147,89,148⟩, ⟨22,60,131,81,132⟩, ⟨23,65,125,87,126⟩, ⟨24,56,133,79,134⟩,
      ⟨25,50,149,74,150⟩, ⟨26,66,117,91,118⟩, ⟨27,47,119,73,120⟩, ⟨28,51,135,78,136⟩,
      ⟨29,43,121,71,122⟩, ⟨30,48,111,77,112⟩, ⟨31,54,113,84,114⟩, ⟨32,67,115,98,116⟩,
      ⟨33,44,107,76,108⟩, ⟨34,63,109,96,110⟩, ⟨35,41,105,75,106⟩, ⟨36,62,103,97,104⟩,
      ⟨37,57,101,93,102⟩, ⟨38,53,99,90,100⟩],157,159⟩
  | 32 => ⟨[⟨9,95,151,103,152⟩, ⟨10,81,161,90,162⟩, ⟨11,69,165,79,166⟩, ⟨12,89,163,100,164⟩,
      ⟨13,43,121,55,122⟩, ⟨14,54,145,67,146⟩, ⟨15,73,153,87,154⟩, ⟨16,84,167,99,168⟩,
      ⟨17,48,131,64,132⟩, ⟨18,85,157,102,158⟩, ⟨19,78,159,96,160⟩, ⟨20,57,143,76,144⟩,
      ⟨21,51,135,71,136⟩, ⟨22,83,155,104,156⟩, ⟨23,53,141,75,142⟩, ⟨24,42,119,65,120⟩,
      ⟨25,44,123,68,124⟩, ⟨26,63,147,88,148⟩, ⟨27,60,149,86,150⟩, ⟨28,45,127,72,128⟩,
      ⟨29,46,129,74,130⟩, ⟨30,41,117,70,118⟩, ⟨31,47,133,77,134⟩, ⟨32,49,137,80,138⟩,
      ⟨33,50,139,82,140⟩, ⟨34,61,113,94,114⟩, ⟨35,58,115,92,116⟩, ⟨36,66,125,101,126⟩,
      ⟨37,62,111,98,112⟩, ⟨38,56,109,93,110⟩, ⟨39,59,107,97,108⟩, ⟨40,52,105,91,106⟩],169,170⟩
  | 33 => ⟨[⟨9,90,172,97,174⟩, ⟨10,55,156,64,157⟩, ⟨11,46,132,56,133⟩, ⟨12,48,134,59,135⟩,
      ⟨13,87,166,99,167⟩, ⟨14,53,148,66,149⟩, ⟨15,92,168,106,169⟩, ⟨16,89,158,104,159⟩,
      ⟨17,70,154,86,155⟩, ⟨18,76,150,93,151⟩, ⟨19,45,128,63,129⟩, ⟨20,72,162,91,163⟩,
      ⟨21,80,164,100,165⟩, ⟨22,54,146,75,147⟩, ⟨23,60,160,82,161⟩, ⟨24,42,124,65,125⟩,
      ⟨25,71,152,95,153⟩, ⟨26,44,140,69,141⟩, ⟨27,68,144,94,145⟩, ⟨28,58,170,85,171⟩,
      ⟨29,77,138,105,139⟩, ⟨30,50,142,79,143⟩, ⟨31,73,126,103,127⟩, ⟨32,47,136,78,137⟩,
      ⟨33,51,130,83,131⟩, ⟨34,74,120,107,121⟩, ⟨35,67,122,101,123⟩, ⟨36,49,118,84,119⟩,
      ⟨37,52,116,88,117⟩, ⟨38,61,114,98,115⟩, ⟨39,43,112,81,113⟩, ⟨40,57,110,96,111⟩,
      ⟨41,62,108,102,109⟩],173,175⟩
  | 34 => ⟨[⟨9,52,178,59,180⟩, ⟨10,91,173,100,174⟩, ⟨11,48,137,58,138⟩, ⟨12,88,169,99,170⟩,
      ⟨13,53,147,65,148⟩, ⟨14,47,133,60,134⟩, ⟨15,94,161,108,162⟩, ⟨16,82,171,97,172⟩,
      ⟨17,89,165,105,166⟩, ⟨18,67,167,84,168⟩, ⟨19,51,135,69,136⟩, ⟨20,55,145,74,146⟩,
      ⟨21,73,153,93,154⟩, ⟨22,80,155,101,156⟩, ⟨23,56,175,78,176⟩, ⟨24,83,157,106,158⟩,
      ⟨25,72,163,96,164⟩, ⟨26,85,151,110,152⟩, ⟨27,64,159,90,160⟩, ⟨28,43,131,70,132⟩,
      ⟨29,49,139,77,140⟩, ⟨30,66,141,95,142⟩, ⟨31,57,149,87,150⟩, ⟨32,44,143,75,144⟩,
      ⟨33,71,129,103,130⟩, ⟨34,76,125,109,126⟩, ⟨35,45,127,79,128⟩, ⟨36,46,121,81,122⟩,
      ⟨37,50,123,86,124⟩, ⟨38,61,119,98,120⟩, ⟨39,54,115,92,116⟩, ⟨40,68,117,107,118⟩,
      ⟨41,62,113,102,114⟩, ⟨42,63,111,104,112⟩],177,179⟩
  | 36 => ⟨[⟨9,99,167,107,168⟩, ⟨10,84,179,93,180⟩, ⟨11,102,137,112,138⟩, ⟨12,60,173,71,174⟩,
      ⟨13,47,181,59,182⟩, ⟨14,49,175,62,176⟩, ⟨15,50,185,64,186⟩, ⟨16,91,155,106,156⟩,
      ⟨17,56,169,72,170⟩, ⟨18,94,143,111,144⟩, ⟨19,65,165,83,166⟩, ⟨20,69,187,88,188⟩,
      ⟨21,48,177,68,178⟩, ⟨22,92,139,113,140⟩, ⟨23,52,183,74,184⟩, ⟨24,82,147,105,148⟩,
      ⟨25,61,171,85,172⟩, ⟨26,70,163,95,164⟩, ⟨27,51,161,77,162⟩, ⟨28,89,145,116,146⟩,
      ⟨29,75,159,103,160⟩, ⟨30,80,133,109,134⟩, ⟨31,57,151,87,152⟩, ⟨32,79,135,110,136⟩,
      ⟨33,46,157,78,158⟩, ⟨34,81,141,114,142⟩, ⟨35,67,153,101,154⟩, ⟨36,73,149,108,150⟩,
      ⟨37,54,131,90,132⟩, ⟨38,63,127,100,128⟩, ⟨39,66,129,104,130⟩, ⟨40,76,125,115,126⟩,
      ⟨41,58,121,98,122⟩, ⟨42,45,123,86,124⟩, ⟨43,55,119,97,120⟩, ⟨44,53,117,96,118⟩],189,190⟩
  | 37 => ⟨[⟨9,54,192,61,194⟩, ⟨10,78,188,87,189⟩, ⟨11,55,150,65,151⟩, ⟨12,107,190,118,191⟩,
      ⟨13,93,184,105,185⟩, ⟨14,100,176,113,177⟩, ⟨15,96,186,110,187⟩, ⟨16,97,178,112,179⟩,
      ⟨17,70,168,86,169⟩, ⟨18,46,138,63,139⟩, ⟨19,51,146,69,147⟩, ⟨20,90,170,109,171⟩,
      ⟨21,60,148,80,149⟩, ⟨22,98,182,119,183⟩, ⟨23,89,180,111,181⟩, ⟨24,56,166,79,167⟩,
      ⟨25,49,142,73,143⟩, ⟨26,58,152,83,153⟩, ⟨27,75,174,101,175⟩, ⟨28,57,154,84,155⟩,
      ⟨29,48,140,76,141⟩, ⟨30,66,160,95,161⟩, ⟨31,64,164,94,165⟩, ⟨32,77,162,108,163⟩,
      ⟨33,72,172,104,173⟩, ⟨34,52,156,85,157⟩, ⟨35,82,144,116,145⟩, ⟨36,68,158,103,159⟩,
      ⟨37,81,136,117,137⟩, ⟨38,62,132,99,133⟩, ⟨39,53,134,91,135⟩, ⟨40,67,130,106,131⟩,
      ⟨41,74,128,114,129⟩, ⟨42,47,126,88,127⟩, ⟨43,50,124,92,125⟩, ⟨44,59,122,102,123⟩,
      ⟨45,71,120,115,121⟩],193,195⟩
  | 38 => ⟨[⟨9,110,198,117,200⟩, ⟨10,112,149,121,150⟩, ⟨11,47,141,57,142⟩, ⟨12,55,163,66,164⟩,
      ⟨13,104,193,116,194⟩, ⟨14,109,195,122,196⟩, ⟨15,99,155,113,156⟩, ⟨16,92,153,107,154⟩,
      ⟨17,53,177,69,178⟩, ⟨18,98,181,115,182⟩, ⟨19,52,175,70,176⟩, ⟨20,67,173,86,174⟩,
      ⟨21,74,187,94,188⟩, ⟨22,64,171,85,172⟩, ⟨23,80,191,102,192⟩, ⟨24,82,189,105,190⟩,
      ⟨25,72,183,96,184⟩, ⟨26,62,151,87,152⟩, ⟨27,71,159,97,160⟩, ⟨28,54,167,81,168⟩,
      ⟨29,65,179,93,180⟩, ⟨30,59,169,88,170⟩, ⟨31,49,145,79,146⟩, ⟨32,58,165,89,166⟩,
      ⟨33,51,147,83,148⟩, ⟨34,68,161,101,162⟩, ⟨35,77,157,111,158⟩, ⟨36,73,185,108,186⟩,
      ⟨37,84,143,120,144⟩, ⟨38,63,139,100,140⟩, ⟨39,76,137,114,138⟩, ⟨40,56,133,95,134⟩,
      ⟨41,78,135,118,136⟩, ⟨42,50,129,91,130⟩, ⟨43,48,131,90,132⟩, ⟨44,60,127,103,128⟩,
      ⟨45,75,125,119,126⟩, ⟨46,61,123,106,124⟩],197,199⟩
  | 40 => ⟨[⟨9,56,175,64,176⟩, ⟨10,60,181,69,182⟩, ⟨11,51,189,61,190⟩, ⟨12,98,197,109,198⟩,
      ⟨13,62,207,74,208⟩, ⟨14,84,203,97,204⟩, ⟨15,111,153,125,154⟩, ⟨16,107,157,122,158⟩,
      ⟨17,94,191,110,192⟩, ⟨18,50,205,67,206⟩, ⟨19,108,145,126,146⟩, ⟨20,57,173,76,174⟩,
      ⟨21,59,183,79,184⟩, ⟨22,96,163,117,164⟩, ⟨23,83,171,105,172⟩, ⟨24,55,193,78,194⟩,
      ⟨25,80,201,104,202⟩, ⟨26,66,195,91,196⟩, ⟨27,101,147,127,148⟩, ⟨28,93,159,120,160⟩,
      ⟨29,71,179,99,180⟩, ⟨30,92,199,121,200⟩, ⟨31,58,185,88,186⟩, ⟨32,85,167,116,168⟩,
      ⟨33,70,177,102,178⟩, ⟨34,54,187,87,188⟩, ⟨35,52,165,86,166⟩, ⟨36,89,155,124,156⟩,
      ⟨37,77,169,113,170⟩, ⟨38,82,161,119,162⟩, ⟨39,90,149,128,150⟩, ⟨40,75,151,114,152⟩,
      ⟨41,63,143,103,144⟩, ⟨42,65,139,106,140⟩, ⟨43,81,141,123,142⟩, ⟨44,72,137,115,138⟩,
      ⟨45,68,135,112,136⟩, ⟨46,73,133,118,134⟩, ⟨47,49,131,95,132⟩, ⟨48,53,129,100,130⟩],209,210⟩
  | 42 => ⟨[⟨9,119,218,126,220⟩, ⟨10,121,185,130,186⟩, ⟨11,57,169,67,170⟩, ⟨12,105,203,116,204⟩,
      ⟨13,53,157,65,158⟩, ⟨14,90,201,103,202⟩, ⟨15,83,207,97,208⟩, ⟨16,64,181,79,182⟩,
      ⟨17,55,159,71,160⟩, ⟨18,51,153,68,154⟩, ⟨19,52,149,70,150⟩, ⟨20,106,213,125,214⟩,
      ⟨21,56,171,76,172⟩, ⟨22,113,193,134,194⟩, ⟨23,58,165,80,166⟩, ⟨24,72,205,95,206⟩,
      ⟨25,91,187,115,188⟩, ⟨26,74,215,99,216⟩, ⟨27,88,209,114,210⟩, ⟨28,60,197,87,198⟩,
      ⟨29,84,195,112,196⟩, ⟨30,89,199,118,200⟩, ⟨31,92,189,122,190⟩, ⟨32,100,211,131,212⟩,
      ⟨33,77,173,109,174⟩, ⟨34,96,179,129,180⟩, ⟨35,86,191,120,192⟩, ⟨36,75,175,110,176⟩,
      ⟨37,66,177,102,178⟩, ⟨38,61,161,98,162⟩, ⟨39,94,163,132,164⟩, ⟨40,69,183,108,184⟩,
      ⟨41,93,151,133,152⟩, ⟨42,63,155,104,156⟩, ⟨43,85,167,127,168⟩, ⟨44,81,147,124,148⟩,
      ⟨45,73,143,117,144⟩, ⟨46,78,145,123,146⟩, ⟨47,82,141,128,142⟩, ⟨48,54,139,101,140⟩,
      ⟨49,59,137,107,138⟩, ⟨50,62,135,111,136⟩],217,219⟩
  | 44 => ⟨[⟨9,67,223,75,224⟩, ⟨10,63,221,72,222⟩, ⟨11,58,227,68,228⟩, ⟨12,114,179,125,180⟩,
      ⟨13,59,217,71,218⟩, ⟨14,69,219,82,220⟩, ⟨15,64,225,78,226⟩, ⟨16,100,197,115,198⟩,
      ⟨17,80,215,96,216⟩, ⟨18,66,211,83,212⟩, ⟨19,102,201,120,202⟩, ⟨20,108,173,127,174⟩,
      ⟨21,74,213,94,214⟩, ⟨22,116,193,137,194⟩, ⟨23,54,209,76,210⟩, ⟨24,56,205,79,206⟩,
      ⟨25,109,155,133,156⟩, ⟨26,105,167,130,168⟩, ⟨27,61,207,87,208⟩, ⟨28,85,203,112,204⟩,
      ⟨29,110,161,138,162⟩, ⟨30,88,187,117,188⟩, ⟨31,89,189,119,190⟩, ⟨32,93,195,124,196⟩,
      ⟨33,99,175,131,176⟩, ⟨34,106,165,139,166⟩, ⟨35,101,171,135,172⟩, ⟨36,91,181,126,182⟩,
      ⟨37,104,169,140,170⟩, ⟨38,55,199,92,200⟩, ⟨39,98,159,136,160⟩, ⟨40,95,157,134,158⟩,
      ⟨41,57,183,97,184⟩, ⟨42,81,191,122,192⟩, ⟨43,90,163,132,164⟩, ⟨44,86,185,129,186⟩,
      ⟨45,84,177,128,178⟩, ⟨46,73,153,118,154⟩, ⟨47,77,151,123,152⟩, ⟨48,60,149,107,150⟩,
      ⟨49,65,147,113,148⟩, ⟨50,62,145,111,146⟩, ⟨51,53,143,103,144⟩, ⟨52,70,141,121,142⟩],229,230⟩
  | 46 => ⟨[⟨9,68,238,75,240⟩, ⟨10,63,171,72,172⟩, ⟨11,116,229,126,230⟩, ⟨12,121,221,132,222⟩,
      ⟨13,125,235,137,236⟩, ⟨14,104,231,117,232⟩, ⟨15,56,163,70,164⟩, ⟨16,123,219,138,220⟩,
      ⟨17,115,223,131,224⟩, ⟨18,65,179,82,180⟩, ⟨19,55,161,73,162⟩, ⟨20,57,173,76,174⟩,
      ⟨21,81,209,101,210⟩, ⟨22,113,233,134,234⟩, ⟨23,107,225,129,226⟩, ⟨24,87,215,110,216⟩,
      ⟨25,59,169,83,170⟩, ⟨26,64,199,89,200⟩, ⟨27,60,175,86,176⟩, ⟨28,97,227,124,228⟩,
      ⟨29,112,217,140,218⟩, ⟨30,93,207,122,208⟩, ⟨31,84,213,114,214⟩, ⟨32,69,193,100,194⟩,
      ⟨33,62,187,94,188⟩, ⟨34,106,211,139,212⟩, ⟨35,77,203,111,204⟩, ⟨36,61,167,96,168⟩,
      ⟨37,99,205,135,206⟩, ⟨38,108,201,145,202⟩, ⟨39,67,191,105,192⟩, ⟨40,91,195,130,196⟩,
      ⟨41,79,197,119,198⟩, ⟨42,103,189,144,190⟩, ⟨43,85,181,127,182⟩, ⟨44,66,177,109,178⟩,
      ⟨45,58,165,102,166⟩, ⟨46,98,183,143,184⟩, ⟨47,74,185,120,186⟩, ⟨48,71,159,118,160⟩,
      ⟨49,88,157,136,158⟩, ⟨50,92,155,141,156⟩, ⟨51,78,153,128,154⟩, ⟨52,95,151,146,152⟩,
      ⟨53,90,149,142,150⟩, ⟨54,80,147,133,148⟩],237,239⟩
  | 48 => ⟨[⟨9,130,231,138,232⟩, ⟨10,124,225,133,226⟩, ⟨11,75,207,85,208⟩, ⟨12,63,175,74,176⟩,
      ⟨13,91,221,103,222⟩, ⟨14,128,223,141,224⟩, ⟨15,129,235,143,236⟩, ⟨16,134,233,149,234⟩,
      ⟨17,86,211,102,212⟩, ⟨18,65,185,82,186⟩, ⟨19,117,227,135,228⟩, ⟨20,73,191,92,192⟩,
      ⟨21,120,239,140,240⟩, ⟨22,80,205,101,206⟩, ⟨23,123,237,145,238⟩, ⟨24,58,169,81,170⟩,
      ⟨25,90,215,114,216⟩, ⟨26,127,229,152,230⟩, ⟨27,125,243,151,244⟩, ⟨28,95,241,122,242⟩,
      ⟨29,59,171,87,172⟩, ⟨30,121,245,150,246⟩, ⟨31,96,247,126,248⟩, ⟨32,76,209,107,210⟩,
      ⟨33,79,203,111,204⟩, ⟨34,67,179,100,180⟩, ⟨35,113,219,147,220⟩, ⟨36,109,217,144,218⟩,
      ⟨37,70,189,106,190⟩, ⟨38,57,167,94,168⟩, ⟨39,66,201,104,202⟩, ⟨40,60,181,99,182⟩,
      ⟨41,72,195,112,196⟩, ⟨42,78,199,119,200⟩, ⟨43,68,183,110,184⟩, ⟨44,62,173,105,174⟩,
      ⟨45,98,193,142,194⟩, ⟨46,71,197,116,198⟩, ⟨47,69,187,115,188⟩, ⟨48,61,177,108,178⟩,
      ⟨49,83,213,131,214⟩, ⟨50,88,165,137,166⟩, ⟨51,89,163,139,164⟩, ⟨52,97,161,148,162⟩,
      ⟨53,84,159,136,160⟩, ⟨54,93,157,146,158⟩, ⟨55,64,155,118,156⟩, ⟨56,77,153,132,154⟩],249,250⟩
  | 50 => ⟨[⟨9,133,258,140,260⟩, ⟨10,65,195,74,196⟩, ⟨11,75,199,85,200⟩, ⟨12,111,253,122,254⟩,
      ⟨13,142,245,154,246⟩, ⟨14,77,215,90,216⟩, ⟨15,136,243,150,244⟩, ⟨16,76,207,91,208⟩,
      ⟨17,102,249,118,250⟩, ⟨18,130,241,147,242⟩, ⟨19,70,189,88,190⟩, ⟨20,67,197,86,198⟩,
      ⟨21,129,251,149,252⟩, ⟨22,124,247,145,248⟩, ⟨23,131,255,153,256⟩, ⟨24,61,175,84,176⟩,
      ⟨25,119,233,143,234⟩, ⟨26,69,205,94,206⟩, ⟨27,71,185,97,186⟩, ⟨28,79,219,106,220⟩,
      ⟨29,59,187,87,188⟩, ⟨30,99,239,128,240⟩, ⟨31,114,235,144,236⟩, ⟨32,103,237,134,238⟩,
      ⟨33,105,227,137,228⟩, ⟨34,62,177,95,178⟩, ⟨35,89,229,123,230⟩, ⟨36,120,231,155,232⟩,
      ⟨37,96,223,132,224⟩, ⟨38,104,213,141,214⟩, ⟨39,78,211,116,212⟩, ⟨40,68,191,107,192⟩,
      ⟨41,117,225,157,226⟩, ⟨42,98,221,139,222⟩, ⟨43,109,209,151,210⟩, ⟨44,115,217,158,218⟩,
      ⟨45,83,201,127,202⟩, ⟨46,63,179,108,180⟩, ⟨47,80,203,126,204⟩, ⟨48,66,183,113,184⟩,
      ⟨49,64,181,112,182⟩, ⟨50,72,193,121,194⟩, ⟨51,60,173,110,174⟩, ⟨52,101,171,152,172⟩,
      ⟨53,73,167,125,168⟩, ⟨54,82,169,135,170⟩, ⟨55,92,165,146,166⟩, ⟨56,93,163,148,164⟩,
      ⟨57,100,161,156,162⟩, ⟨58,81,159,138,160⟩],257,259⟩
  | 54 => ⟨[⟨9,92,278,99,280⟩, ⟨10,71,273,80,274⟩, ⟨11,77,263,87,264⟩, ⟨12,82,275,93,276⟩,
      ⟨13,156,201,168,202⟩, ⟨14,78,271,91,272⟩, ⟨15,138,225,152,226⟩, ⟨16,85,267,100,268⟩,
      ⟨17,105,257,121,258⟩, ⟨18,102,255,119,256⟩, ⟨19,145,217,163,218⟩, ⟨20,69,269,88,270⟩,
      ⟨21,112,253,132,254⟩, ⟨22,73,265,94,266⟩, ⟨23,137,223,159,224⟩, ⟨24,147,205,170,206⟩,
      ⟨25,141,187,165,188⟩, ⟨26,133,199,158,200⟩, ⟨27,140,189,166,190⟩, ⟨28,126,211,153,212⟩,
      ⟨29,136,185,164,186⟩, ⟨30,125,215,154,216⟩, ⟨31,120,221,150,222⟩, ⟨32,117,219,148,220⟩,
      ⟨33,65,261,97,262⟩, ⟨34,70,247,103,248⟩, ⟨35,67,259,101,260⟩, ⟨36,83,251,118,252⟩,
      ⟨37,86,249,122,250⟩, ⟨38,109,235,146,236⟩, ⟨39,68,245,106,246⟩, ⟨40,110,237,149,238⟩,
      ⟨41,90,239,130,240⟩, ⟨42,128,203,169,204⟩, ⟨43,115,213,157,214⟩, ⟨44,64,233,107,234⟩,
      ⟨45,98,241,142,242⟩, ⟨46,84,243,129,244⟩, ⟨47,81,229,127,230⟩, ⟨48,96,227,143,228⟩,
      ⟨49,114,197,162,198⟩, ⟨50,75,231,124,232⟩, ⟨51,111,195,161,196⟩, ⟨52,104,209,155,210⟩,
      ⟨53,108,207,160,208⟩, ⟨54,63,193,116,194⟩, ⟨55,113,183,167,184⟩, ⟨56,89,191,144,192⟩,
      ⟨57,95,181,151,182⟩, ⟨58,66,179,123,180⟩, ⟨59,76,177,134,178⟩, ⟨60,72,175,131,176⟩,
      ⟨61,79,173,139,174⟩, ⟨62,74,171,135,172⟩],277,279⟩
  | 58 => ⟨[⟨9,80,298,87,300⟩, ⟨10,90,251,99,252⟩, ⟨11,83,243,93,244⟩, ⟨12,78,231,89,232⟩,
      ⟨13,147,287,159,288⟩, ⟨14,84,235,97,236⟩, ⟨15,163,293,177,294⟩, ⟨16,100,263,115,264⟩,
      ⟨17,70,207,86,208⟩, ⟨18,153,275,170,276⟩, ⟨19,127,295,145,296⟩, ⟨20,69,205,88,206⟩,
      ⟨21,141,291,161,292⟩, ⟨22,113,283,134,284⟩, ⟨23,154,267,176,268⟩, ⟨24,79,215,102,216⟩,
      ⟨25,124,271,148,272⟩, ⟨26,137,281,162,282⟩, ⟨27,116,277,142,278⟩, ⟨28,133,269,160,270⟩,
      ⟨29,68,203,96,204⟩, ⟨30,72,213,101,214⟩, ⟨31,143,289,173,290⟩, ⟨32,76,221,107,222⟩,
      ⟨33,146,285,178,286⟩, ⟨34,77,219,110,220⟩, ⟨35,104,261,138,262⟩, ⟨36,117,273,152,274⟩,
      ⟨37,130,279,166,280⟩, ⟨38,75,217,112,218⟩, ⟨39,81,211,119,212⟩, ⟨40,92,259,131,260⟩,
      ⟨41,140,245,180,246⟩, ⟨42,126,249,167,250⟩, ⟨43,123,257,165,258⟩, ⟨44,125,265,168,266⟩,
      ⟨45,128,253,172,254⟩, ⟨46,73,209,118,210⟩, ⟨47,135,239,181,240⟩, ⟨48,67,201,114,202⟩,
      ⟨49,109,255,157,256⟩, ⟨50,122,237,171,238⟩, ⟨51,129,247,179,248⟩, ⟨52,98,233,149,234⟩,
      ⟨53,106,223,158,224⟩, ⟨54,103,241,156,242⟩, ⟨55,85,225,139,226⟩, ⟨56,120,227,175,228⟩,
      ⟨57,108,229,164,230⟩, ⟨58,94,197,151,198⟩, ⟨59,74,199,132,200⟩, ⟨60,91,195,150,196⟩,
      ⟨61,95,193,155,194⟩, ⟨62,121,191,182,192⟩, ⟨63,82,189,144,190⟩, ⟨64,111,187,174,188⟩,
      ⟨65,105,185,169,186⟩, ⟨66,71,183,136,184⟩],297,299⟩
  | 62 => ⟨[⟨9,173,318,180,320⟩, ⟨10,179,315,188,316⟩, ⟨11,167,303,177,304⟩, ⟨12,105,269,116,270⟩,
      ⟨13,170,313,182,314⟩, ⟨14,181,299,194,300⟩, ⟨15,119,275,133,276⟩, ⟨16,78,223,93,224⟩,
      ⟨17,169,293,185,294⟩, ⟨18,174,311,191,312⟩, ⟨19,80,241,98,242⟩, ⟨20,87,247,106,248⟩,
      ⟨21,108,281,128,282⟩, ⟨22,90,253,111,254⟩, ⟨23,74,217,96,218⟩, ⟨24,148,301,171,302⟩,
      ⟨25,88,243,112,244⟩, ⟨26,140,295,165,296⟩, ⟨27,81,227,107,228⟩, ⟨28,141,297,168,298⟩,
      ⟨29,104,257,132,258⟩, ⟨30,123,289,152,290⟩, ⟨31,84,233,114,234⟩, ⟨32,147,285,178,286⟩,
      ⟨33,144,307,176,308⟩, ⟨34,159,305,192,306⟩, ⟨35,156,287,190,288⟩, ⟨36,127,309,162,310⟩,
      ⟨37,139,291,175,292⟩, ⟨38,146,277,183,278⟩, ⟨39,120,283,158,284⟩, ⟨40,122,273,161,274⟩,
      ⟨41,73,231,113,232⟩, ⟨42,102,255,143,256⟩, ⟨43,82,229,124,230⟩, ⟨44,92,251,135,252⟩,
      ⟨45,86,235,130,236⟩, ⟨46,72,215,117,216⟩, ⟨47,99,263,145,264⟩, ⟨48,79,239,126,240⟩,
      ⟨49,115,279,163,280⟩, ⟨50,137,265,186,266⟩, ⟨51,110,259,160,260⟩, ⟨52,103,267,154,268⟩,
      ⟨53,77,221,129,222⟩, ⟨54,131,271,184,272⟩, ⟨55,71,213,125,214⟩, ⟨56,83,225,138,226⟩,
      ⟨57,97,245,153,246⟩, ⟨58,136,261,193,262⟩, ⟨59,76,219,134,220⟩, ⟨60,91,249,150,250⟩,
      ⟨61,89,237,149,238⟩, ⟨62,94,211,155,212⟩, ⟨63,95,207,157,208⟩, ⟨64,109,209,172,210⟩,
      ⟨65,100,205,164,206⟩, ⟨66,101,201,166,202⟩, ⟨67,85,203,151,204⟩, ⟨68,75,199,142,200⟩,
      ⟨69,121,197,189,198⟩, ⟨70,118,195,187,196⟩],317,319⟩
  | 66 => ⟨[⟨9,130,338,137,340⟩, ⟨10,194,237,203,238⟩, ⟨11,192,225,202,226⟩, ⟨12,81,329,92,330⟩,
      ⟨13,171,265,183,266⟩, ⟨14,80,311,93,312⟩, ⟨15,75,333,89,334⟩, ⟨16,191,229,206,230⟩,
      ⟨17,106,327,122,328⟩, ⟨18,156,269,173,270⟩, ⟨19,172,263,190,264⟩, ⟨20,79,323,98,324⟩,
      ⟨21,77,319,97,320⟩, ⟨22,87,321,108,322⟩, ⟨23,83,315,105,316⟩, ⟨24,95,325,118,326⟩,
      ⟨25,96,331,120,332⟩, ⟨26,175,223,200,224⟩, ⟨27,131,303,157,304⟩, ⟨28,101,317,128,318⟩,
      ⟨29,86,313,114,314⟩, ⟨30,82,335,111,336⟩, ⟨31,94,305,124,306⟩, ⟨32,162,251,193,252⟩,
      ⟨33,102,309,134,310⟩, ⟨34,126,297,159,298⟩, ⟨35,136,295,170,296⟩, ⟨36,139,279,174,280⟩,
      ⟨37,161,257,197,258⟩, ⟨38,164,235,201,236⟩, ⟨39,144,285,182,286⟩, ⟨40,129,287,168,288⟩,
      ⟨41,127,283,167,284⟩, ⟨42,140,255,181,256⟩, ⟨43,154,241,196,242⟩, ⟨44,104,307,147,308⟩,
      ⟨45,155,233,199,234⟩, ⟨46,142,273,187,274⟩, ⟨47,119,277,165,278⟩, ⟨48,151,231,198,232⟩,
      ⟨49,115,293,163,294⟩, ⟨50,99,299,148,300⟩, ⟨51,135,271,185,272⟩, ⟨52,133,261,184,262⟩,
      ⟨53,100,289,152,290⟩, ⟨54,90,281,143,282⟩, ⟨55,112,291,166,292⟩, ⟨56,103,301,158,302⟩,
      ⟨57,113,275,169,276⟩, ⟨58,123,267,180,268⟩, ⟨59,91,253,149,254⟩, ⟨60,145,243,204,244⟩,
      ⟨61,117,259,177,260⟩, ⟨62,125,247,186,248⟩, ⟨63,76,249,138,250⟩, ⟨64,132,245,195,246⟩,
      ⟨65,141,227,205,228⟩, ⟨66,85,239,150,240⟩, ⟨67,110,221,176,222⟩, ⟨68,121,219,188,220⟩,
      ⟨69,78,215,146,216⟩, ⟨70,84,217,153,218⟩, ⟨71,109,213,179,214⟩, ⟨72,107,211,178,212⟩,
      ⟨73,88,209,160,210⟩, ⟨74,116,207,189,208⟩],337,339⟩
  | 70 => ⟨[⟨9,205,358,212,360⟩, ⟨10,193,259,202,260⟩, ⟨11,91,313,101,314⟩, ⟨12,83,291,94,292⟩,
      ⟨13,203,235,215,236⟩, ⟨14,82,325,95,326⟩, ⟨15,199,241,213,242⟩, ⟨16,152,305,167,306⟩,
      ⟨17,191,257,207,258⟩, ⟨18,116,333,133,334⟩, ⟨19,85,347,103,348⟩, ⟨20,88,329,107,330⟩,
      ⟨21,190,239,210,240⟩, ⟨22,102,351,123,352⟩, ⟨23,86,323,108,324⟩, ⟨24,181,275,204,276⟩,
      ⟨25,154,335,178,336⟩, ⟨26,184,249,209,250⟩, ⟨27,87,317,113,318⟩, ⟨28,92,315,119,316⟩,
      ⟨29,183,261,211,262⟩, ⟨30,147,311,176,312⟩, ⟨31,129,303,159,304⟩, ⟨32,146,301,177,302⟩,
      ⟨33,174,267,206,268⟩, ⟨34,81,331,114,332⟩, ⟨35,122,343,156,344⟩, ⟨36,105,353,140,354⟩,
      ⟨37,89,299,125,300⟩, ⟨38,138,345,175,346⟩, ⟨39,120,355,158,356⟩, ⟨40,97,319,136,320⟩,
      ⟨41,117,339,157,340⟩, ⟨42,121,337,162,338⟩, ⟨43,172,243,214,244⟩, ⟨44,130,307,173,308⟩,
      ⟨45,126,293,170,294⟩, ⟨46,96,321,141,322⟩, ⟨47,155,255,201,256⟩, ⟨48,149,279,196,280⟩,
      ⟨49,139,289,187,290⟩, ⟨50,93,309,142,310⟩, ⟨51,144,281,194,282⟩, ⟨52,131,287,182,288⟩,
      ⟨53,145,297,197,298⟩, ⟨54,165,247,218,248⟩, ⟨55,109,327,163,328⟩, ⟨56,106,349,161,350⟩,
      ⟨57,124,341,180,342⟩, ⟨58,111,295,168,296⟩, ⟨59,128,283,186,284⟩, ⟨60,84,273,143,274⟩,
      ⟨61,100,277,160,278⟩, ⟨62,110,285,171,286⟩, ⟨63,127,269,189,270⟩, ⟨64,132,263,195,264⟩,
      ⟨65,134,265,198,266⟩, ⟨66,135,271,200,272⟩, ⟨67,150,245,216,246⟩, ⟨68,118,251,185,252⟩,
      ⟨69,98,253,166,254⟩, ⟨70,148,237,217,238⟩, ⟨71,99,233,169,234⟩, ⟨72,137,229,208,230⟩,
      ⟨73,79,227,151,228⟩, ⟨74,80,231,153,232⟩, ⟨75,90,225,164,226⟩, ⟨76,104,223,179,224⟩,
      ⟨77,112,221,188,222⟩, ⟨78,115,219,192,220⟩],357,359⟩
  | _ => ⟨[],0,0⟩

/-- The starting size puts the remaining number of rows in the congruence
class required by the Langford pairing. -/
private def seed (r : ℕ) : ℕ :=
  let s := (19-r%4)%4
  if s=1 then 5 else s

private def canExtend (r : ℕ) : Prop :=
  seed r ≤ r ∧ 2*(8+5*seed r+2)-1 ≤ r-seed r

private instance (r : ℕ) : Decidable (canExtend r) := by
  unfold canExtend
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem initial_certificates : ∀ r : Fin 71,
    ¬canExtend r.val → r.val ≠ 1 → (plan r.val).check 8 r.val ∧ (plan r.val).EvenPair := by
  decide +kernel

private theorem initial_plans (r : ℕ) (early : ¬canExtend r) (ne : r ≠ 1) :
    EvenPentagonPlan 8 r := by
  have bound : r < 71 := by
    simp only [canExtend, seed] at early
    split_ifs at early <;> omega
  obtain ⟨checked, pair⟩ := initial_certificates ⟨r, bound⟩ early ne
  exact ⟨plan r, PentagonPlan.valid_of_check checked, pair⟩

/-- A Langford block covers the new differences above the initial partition. -/
theorem plans (r : ℕ) (ne : r ≠ 1) : EvenPentagonPlan 8 r := by
  by_cases long : canExtend r
  · let s := seed r
    have initial : ¬canExtend s := by
      have small : s ≤ 5 := by dsimp [s, seed]; split_ifs <;> omega
      intro impossible
      unfold canExtend at impossible
      omega
    have notOne : s ≠ 1 := by dsimp [s, seed]; split_ifs <;> omega
    have cong : (r-s)%4 = (2*(8+5*s+2)-1)%4 := by
      have le := long.1
      dsimp [s, seed] at le ⊢
      split_ifs at le ⊢ <;> omega
    have all := (initial_plans s initial notOne).extend
      (odd_langford_pentagons (d:=8+5*s+2) (m:=r-s) (by omega) long.2 cong)
    have sum : s + (r-s) = r := Nat.add_sub_of_le long.1
    simpa only [sum] using all
  · exact initial_plans r long ne

end TwoHams.WidthEight

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution :
    OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H4]
  intro n even hn inst w s h lo hi hh total _ excluded
  obtain rfl : w = 8 := by omega
  obtain ⟨P, valid, pair⟩ := WidthEight.plans s (fun e => excluded ⟨rfl, e⟩)
  exact P.realizes_even even hn valid pair hh total
