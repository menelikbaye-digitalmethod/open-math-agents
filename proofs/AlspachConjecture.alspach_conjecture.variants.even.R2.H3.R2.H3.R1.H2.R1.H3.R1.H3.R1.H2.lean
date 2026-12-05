import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-! Cycle decompositions of the circulant with jumps 1, 2, 3, 4, 5 and 7.

Consecutive columns have finite tilings by small cycles. When a longer cycle is
prescribed, reserve one edge of a short initial cycle and extend the corresponding
open path across further columns. The three extensions preserve the edge partition
and increase the cycle length by six, four, or one.

The interval and path-extension lemmas are from
`AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H3.R1.H2.R1.H3.R1.H2`. -/

/- Lifting and joining cycle decompositions. -/
section
open SimpleGraph AlspachConjecture

namespace AlspachWidthSix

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

end AlspachWidthSix
end

/- Unique edge coordinates for jumps smaller than half the order. -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace AlspachWidthSix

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

end AlspachWidthSix
end

/- Transport along a vertex embedding. -/
section
open SimpleGraph AlspachConjecture

namespace AlspachWidthSix

theorem realizes_map {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) {G : SimpleGraph V} {m : Multiset ℕ} (h : Realizes G m) :
    Realizes (G.map f) m := by
  classical
  let hom := (Embedding.map f G).toHom
  let move (c : Cycle G) : Cycle (G.map f) :=
    ⟨f c.base,c.walk.map hom,c.isCycle.map f.injective⟩
  have edge (c : Cycle G) (e : Sym2 V) :
      f.sym2Map e ∈ (move c).edges ↔ e ∈ c.edges := by
    change _ ∈ (c.walk.map hom).edges ↔ _
    rw [Walk.edges_map,List.mem_map]
    exact ⟨fun ⟨d,hd,eq⟩ => f.sym2Map.injective eq ▸ hd,fun he => ⟨_,he,rfl⟩⟩
  obtain ⟨C,dec,rfl⟩ := h
  refine ⟨C.map move,?_,?_⟩
  · intro e he
    have mem : e ∈ (G.map f).edgeSet := by
      apply mem_edgeFinset.mp
      convert he using 0
      congr!
    rw [edgeSet_map] at mem
    obtain ⟨d,hd,rfl⟩ := mem
    rw [Multiset.filter_map,Multiset.card_map]
    simpa only [Function.comp_def,edge] using dec d (mem_edgeFinset.mpr hd)
  · change Multiset.map _ (Multiset.map move C) = Multiset.map _ C
    rw [Multiset.map_map]
    exact congrArg (fun g => Multiset.map g C) (funext fun c => c.walk.length_map hom)

end AlspachWidthSix
end

/- Reading cycles from vertex lists. -/
section
open SimpleGraph AlspachConjecture

namespace AlspachWidthSix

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

end AlspachWidthSix
end

/- Consecutive columns of edges in the circulant. -/
section
open SimpleGraph Fin.NatCast

namespace AlspachWidthSix.Interval

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def cell (n : ℕ) [NeZero n] (o : ℕ → ℕ) (i d : ℕ) :=
  stepEdge ((i + o d : ℕ) : Fin n) d

def block (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (a t : ℕ) :
    SimpleGraph (Fin n) :=
  fromEdgeSet {e | ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d}

theorem mem_block (hs : Short n S) (o : ℕ → ℕ) (a t : ℕ) (e) :
    e ∈ (block n S o a t).edgeSet ↔
    ∃ i d, a ≤ i ∧ i < a+t ∧ d ∈ S ∧ e = cell n o i d := by
  rw [block,edgeSet_fromEdgeSet]
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  obtain ⟨i,d,_,_,hd,rfl⟩ := h
  have he := (circulant_edge_iff hs (cell n o i d)).mpr ⟨d,hd,_,rfl⟩
  exact (Circulant n S).not_isDiag_of_mem_edgeSet he

theorem full (hs : Short n S) (o : ℕ → ℕ) :
    block n S o 0 n = Circulant n S := by
  apply edgeSet_inj.mp
  ext e
  rw [mem_block hs,circulant_edge_iff hs]
  constructor
  · rintro ⟨i,d,_,_,hd,rfl⟩
    exact ⟨d,hd,_,rfl⟩
  · rintro ⟨d,hd,p,rfl⟩
    let i := p - (o d : Fin n)
    refine ⟨i.val,d,Nat.zero_le _,by simp,hd,?_⟩
    simp [cell,i]

theorem split_block (hs : Short n S) (o : ℕ → ℕ) {a t u : ℕ} (room : a+t+u ≤ n) :
    block n S o a (t+u) = block n S o a t ⊔ block n S o (a+t) u ∧
    Disjoint (block n S o a t).edgeSet (block n S o (a+t) u).edgeSet := by
  constructor
  · apply edgeSet_inj.mp
    ext e
    simp only [edgeSet_sup,Set.mem_union,mem_block hs]
    constructor
    · rintro ⟨i,d,lo,hi,hd,h⟩
      by_cases c : i < a+t
      · exact Or.inl ⟨i,d,lo,c,hd,h⟩
      · exact Or.inr ⟨i,d,by omega,by omega,hd,h⟩
    · rintro (⟨i,d,lo,hi,hd,h⟩|⟨i,d,lo,hi,hd,h⟩) <;>
        exact ⟨i,d,by omega,by omega,hd,h⟩
  · apply Set.disjoint_left.mpr
    intro e h₁ h₂
    obtain ⟨j,f,jl,jh,hf,eq'⟩ := (mem_block hs o a t e).mp h₁
    obtain ⟨i,d,il,ih,hd,eq⟩ := (mem_block hs o (a+t) u e).mp h₂
    obtain ⟨p,rfl⟩ := step_unique (hs _ hd) (hs _ hf) (eq.symm.trans eq')
    push_cast at p
    have v := congrArg Fin.val (add_right_cancel p)
    simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i<n by omega),
      Nat.mod_eq_of_lt (show j<n by omega)] at v
    omega

theorem concat (hs : Short n S) (o : ℕ → ℕ) {a t u : ℕ}
    (room : a+t+u ≤ n) {m r : Multiset ℕ}
    (left : Realizes (block n S o a t) m)
    (right : Realizes (block n S o (a+t) u) r) :
    Realizes (block n S o a (t+u)) (m+r) := by
  obtain ⟨eq,dis⟩ := split_block hs o room
  rw [eq]
  apply join le_sup_left le_sup_right _ left right
  intro e he
  rw [edgeSet_sup,Set.mem_union] at he
  exact ⟨fun h₂ h₁ => Set.disjoint_left.mp dis h₁ h₂,he.resolve_left⟩

def forward (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Prop :=
  x < y ∧ y-x ∈ S ∧ o (y-x) ≤ x ∧ x < t+o (y-x)

instance (S : Finset ℕ) (o : ℕ → ℕ) (t x y : ℕ) : Decidable (forward S o t x y) := by
  unfold forward; infer_instance

def window (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : SimpleGraph (Fin k) where
  Adj x y := forward S o t x.val y.val ∨ forward S o t y.val x.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => by rcases h with h|h <;> exact (lt_irrefl _ h.1)⟩

instance (k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) : DecidableRel (window k S o t).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

def windowEmbedding {k n : ℕ} [NeZero n] (a : ℕ) (hk : k≤n) : Fin k ↪ Fin n := {
    toFun x := (a : Fin n) + (x.val : Fin n)
    inj' := by
      intro x y eq
      have v := congrArg Fin.val (add_left_cancel eq)
      simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (x.isLt.trans_le hk),
        Nat.mod_eq_of_lt (y.isLt.trans_le hk),Fin.val_inj] using v }

theorem map_window (hs : Short n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) :
    (window k S o t).map (windowEmbedding a hk) = block n S o a t := by
  let f := windowEmbedding a hk
  change (window k S o t).map f = _
  apply edgeSet_inj.mp
  ext e
  rw [edgeSet_map,Set.mem_image,mem_block hs]
  have next (x y : Fin k) (d : ℕ) (eq : x.val+d=y.val) :
      s(f x,f y) = stepEdge (f x) d := by
    change s((a:Fin n)+(x.val:Fin n),(a:Fin n)+(y.val:Fin n)) = s((a:Fin n)+(x.val:Fin n),((a:Fin n)+(x.val:Fin n))+(d:Fin n))
    rw [←eq,Nat.cast_add,add_assoc]
  have fwd (x y : Fin k) (hxy : forward S o t x.val y.val) :
      ∃ i d, a ≤ i ∧ i<a+t ∧ d∈S ∧ s(f x,f y) = cell n o i d := by
    let d := y.val-x.val
    obtain ⟨lt,hd,lo,hi⟩ := hxy
    refine ⟨a+(x.val-o d),d,by omega,by dsimp [d]; omega,hd,?_⟩
    rw [next x y d (by dsimp [d]; omega)]
    unfold cell
    congr 1
    change (a:Fin n)+(x.val:Fin n) = _
    rw [← Nat.cast_add]
    congr 1
    dsimp [d]
    omega
  constructor
  · rintro ⟨q,hq,rfl⟩
    induction q using Sym2.ind with
    | h x y =>
      rcases hq with hxy|hyx
      · exact fwd x y hxy
      · obtain ⟨i,d,lo,hi,hd,eq⟩ := fwd y x hyx
        exact ⟨i,d,lo,hi,hd,Sym2.eq_swap.trans eq⟩
  · rintro ⟨i,d,lo,hi,hd,rfl⟩
    have lim := bound d hd
    have pos := (hs d hd).1
    let x : Fin k := ⟨i-a+o d,by omega⟩
    let y : Fin k := ⟨x.val+d,by dsimp [x]; omega⟩
    refine ⟨s(x,y),Or.inl ?_,?_⟩
    · dsimp [forward,x,y]
      simpa only [Nat.add_sub_cancel_left] using
        (show i-a+o d < i-a+o d+d ∧ d∈S ∧ o d ≤ i-a+o d ∧ i-a+o d<t+o d from
          ⟨by omega,hd,by omega,by omega⟩)
    · change s(f x,f y) = _
      rw [next x y d rfl]
      unfold cell
      congr 1
      change (a:Fin n)+((i-a+o d : ℕ):Fin n) = _
      rw [← Nat.cast_add]
      congr 1
      omega

theorem place (hs : Short n S) (o : ℕ → ℕ) {k t : ℕ} (hk : k ≤ n)
    (bound : ∀ d ∈ S, t + o d + d ≤ k) (a : ℕ) {m : Multiset ℕ}
    (h : Realizes (window k S o t) m) : Realizes (block n S o a t) m := by
  exact map_window hs o hk bound a ▸ realizes_map (windowEmbedding a hk) h

end AlspachWidthSix.Interval

open SimpleGraph
namespace AlspachWidthSix.Interval.Fast

def key {n : ℕ} (e : Sym2 (Fin n)) := e.inf.val * n + e.sup.val

private theorem decode {n : ℕ} (a b : Fin n) :
    (a.val*n+b.val)/n = a.val ∧ (a.val*n+b.val)%n = b.val := by
  have pos : 0<n := Nat.zero_lt_of_lt a.isLt
  simp [Nat.mul_comm a.val n, Nat.mul_add_div pos, Nat.div_eq_of_lt b.isLt,
    Nat.mod_eq_of_lt b.isLt]

theorem key_inj {n : ℕ} : Function.Injective (key (n:=n)) := by
  intro e f eq
  apply Sym2.inf_eq_inf_and_sup_eq_sup.mp
  exact ⟨Fin.ext ((decode e.inf e.sup).1.symm.trans
    ((congrArg (·/n) eq).trans (decode f.inf f.sup).1)),
    Fin.ext ((decode e.inf e.sup).2.symm.trans
    ((congrArg (·%n) eq).trans (decode f.inf f.sup).2))⟩

def family {n : ℕ} {G : SimpleGraph (Fin n)} (C : Multiset (Cycle G)) : Multiset (Sym2 (Fin n)) :=
  C.bind fun c => (c.edges : Multiset _)

theorem count_family {n : ℕ} {G : SimpleGraph (Fin n)} (C : Multiset (Cycle G)) (e : Sym2 (Fin n)) :
    (family C).count e = (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp [family]
  | cons c C ih =>
    simp only [family,Multiset.cons_bind,Multiset.count_add] at ih ⊢
    by_cases h : e ∈ c.edges
    · simp [h,ih,Nat.add_comm]
      exact List.count_eq_one_of_mem c.isCycle.isTrail.edges_nodup h
    · simp [h,ih]

def expected (n : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  (List.range (n*n)).filter (fun z => decide (forward S o t (z/n) (z%n)))

def Valid {n : ℕ} (E : Multiset (Sym2 (Fin n))) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  E.map key = (expected n S o t : Multiset ℕ)

instance {n : ℕ} (E : Multiset (Sym2 (Fin n))) (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :
    Decidable (Valid E S o t) := inferInstanceAs (Decidable (_ = _))

theorem valid_count {n : ℕ} {E : Multiset (Sym2 (Fin n))} {S o t} (h : Valid E S o t)
    (i j : Fin n) : E.count s(i,j) = if (window n S o t).Adj i j then 1 else 0 := by
  rw [← Multiset.count_map_eq_count' key E key_inj s(i,j), h]
  rw [Multiset.coe_count]
  have count (a b : Fin n) :
      (expected n S o t).count (a.val*n+b.val) = if forward S o t a.val b.val then 1 else 0 := by
    have lt : a.val*n+b.val < n*n := calc
      _ < a.val*n+n := by omega
      _ = (a.val+1)*n := by simp [Nat.add_mul]
      _ ≤ n*n := Nat.mul_le_mul_right _ a.isLt
    by_cases hit : forward S o t a.val b.val
    · simp [expected,List.count_filter, (decode a b).1,(decode a b).2,hit,lt]
    · rw [if_neg hit,List.count_eq_zero]
      simp [expected,(decode a b).1,(decode a b).2,hit]
  rcases le_total i j with ij|ji
  · have rev : ¬ forward S o t j.val i.val := fun h => (not_lt_of_ge ij) h.1
    simpa [key,Sym2.inf_mk,Sym2.sup_mk,min_eq_left ij,max_eq_right ij,window,rev] using count i j
  · have rev : ¬ forward S o t i.val j.val := fun h => (not_lt_of_ge ji) h.1
    simpa [key,Sym2.inf_mk,Sym2.sup_mk,min_eq_right ji,max_eq_left ji,window,rev] using count j i

end AlspachWidthSix.Interval.Fast
end

/- Multisets of triangles, squares, and pentagons. -/
section
namespace AlspachWidthSix
abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end AlspachWidthSix
end

/- The prescribed multiset of lengths. -/
section
namespace AlspachWidthSix

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

end AlspachWidthSix
end

/- Jump sets in the reduction. -/
section
namespace AlspachWidthSix

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end AlspachWidthSix
end

/- Tiling intervals by small cycles. -/
section
open SimpleGraph Fin.NatCast

namespace AlspachWidthSix.Interval

variable {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}

def Pack (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) (m : Multiset ℕ) :=
  ∀ a, a+t ≤ n → Realizes (block n S o a t) m

theorem pack_zero (hs : Short n S) : Pack n S o 0 0 := by
  classical
  intro a _
  refine ⟨0,?_,rfl⟩
  intro e he
  have h := (mem_block hs o a 0 e).mp (mem_edgeFinset.mp he)
  obtain ⟨_,_,_,_,_,_⟩ := h
  omega

theorem Pack.add {t u : ℕ} {m r : Multiset ℕ} (h : Pack n S o t m)
    (g : Pack n S o u r) (hs : Short n S) : Pack n S o (t+u) (m+r) := by
  intro a room
  exact concat hs o (by omega) (h a (by omega)) (g (a+t) (by omega))

theorem Pack.finish {m : Multiset ℕ} (h : Pack n S o n m) (hs : Short n S) :
    Realizes (Circulant n S) m := full hs o ▸ h 0 (by omega)

theorem parts_add (x y z i j k : ℕ) :
    parts (x+i) (y+j) (z+k) = parts x y z + parts i j k := by
  simp only [parts,rep,Multiset.replicate_add]
  ac_rfl

theorem pack_step {t x y z b i j k : ℕ} (hs : Short n S)
    (tile : Pack n S o b (parts i j k))
    (bg : b ≤ t) (ix : i ≤ x) (jy : j ≤ y) (kz : k ≤ z)
    (rest : Pack n S o (t-b) (parts (x-i) (y-j) (z-k))) :
    Pack n S o t (parts x y z) := by
  simpa only [←parts_add,Nat.sub_add_cancel bg,Nat.sub_add_cancel ix,
    Nat.sub_add_cancel jy,Nat.sub_add_cancel kz] using rest.add tile hs

structure ClosedTile where
  cells : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  rows : List (List ℕ)
  deriving DecidableEq

def ClosedTile.vertices (p : ClosedTile) (k : ℕ) [NeZero k] : List (List (Fin k)) :=
  p.rows.map (List.map fun v : ℕ => (v : Fin k))

def ClosedTile.CheckedWith (p : ClosedTile) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  let k := p.cells+pad+1
  let G := window k S o p.cells
  let C := Table.cycles G (p.vertices k)
  Fast.Valid (Fast.family (G:=G) C) S o p.cells ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = parts p.x p.y p.z + extra ∧
    0 < p.cells ∧ 3*p.x+4*p.y+5*p.z+extra.sum=w*p.cells

instance (p : ClosedTile) (extra : Multiset ℕ) (w pad : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.CheckedWith extra w pad S o) := by unfold ClosedTile.CheckedWith; infer_instance

abbrev ClosedTile.Checked (p : ClosedTile) := p.CheckedWith 0

theorem ClosedTile.packWith {p : ClosedTile} {extra : Multiset ℕ} {w pad : ℕ} (hs : Short n S)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1) (room : p.cells+pad+1 ≤ n)
    (h : p.CheckedWith extra w pad S o) : Pack n S o p.cells (parts p.x p.y p.z + extra) := by
  intro a _
  apply place hs o room (fun d hd => by have := bound d hd; omega)
  apply Table.realizes _ (p.vertices _) _ _ h.2.1
  intro i j adj
  simpa only [if_pos adj, Fast.count_family, Multiset.filter_coe, Multiset.coe_card] using
    Fast.valid_count h.1 i j

def ClosedTile.Usable (p : ClosedTile) (P : ℕ → ℕ → ℕ → Prop) (x y z : ℕ) : Prop :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z ∧ P (x-p.x) (y-p.y) (z-p.z)

instance (p : ClosedTile) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] (x y z : ℕ) :
    Decidable (p.Usable P x y z) := by unfold ClosedTile.Usable; infer_instance

theorem pack_available (hs : Short n S) {w pad : ℕ} (positive : 0 < w)
    (B : List ClosedTile) (P : ℕ → ℕ → ℕ → Prop)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (available : ∀ p ∈ B, Pack n S o p.cells (parts p.x p.y p.z))
    (peel : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    Pack n S o t (parts x y z) := by
  induction t using Nat.strong_induction_on generalizing x y z with
  | h t ih =>
    by_cases zero : x+y+z=0
    · obtain ⟨rfl,rfl,rfl⟩ : x=0 ∧ y=0 ∧ z=0 := by omega
      have ht : t=0 := by simpa [Nat.ne_of_gt positive] using total.symm
      subst t
      simpa [parts,rep] using (pack_zero (o := o) hs)
    obtain ⟨p,hp,hx,hy,hz,hP⟩ := peel x y z ok (by omega) (by simp [total])
    have check := tables p hp
    have eq : 3*p.x+4*p.y+5*p.z = w*p.cells := by simpa using check.2.2.2
    have lower : p.cells ≤ t := by
      by_contra! lt
      have := Nat.mul_lt_mul_of_pos_left lt positive
      omega
    apply pack_step (i := p.x) (j := p.y) (k := p.z) (b := p.cells) hs (available p hp) lower hx hy hz
    apply ih _ (by have hc : 0 < p.cells := check.2.2.1; omega) _ _ _ _ hP
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    omega

theorem pack_tiles (hs : Short n S) {w pad : ℕ} (positive : 0 < w)
    (B : List ClosedTile) (P : ℕ → ℕ → ℕ → Prop)
    (bound : ∀ d ∈ S, o d+d ≤ pad+1)
    (tables : ∀ p ∈ B, p.Checked w pad S o) (room : ∀ p ∈ B, p.cells+pad+1 ≤ n)
    (peel : ∀ x y z, P x y z → 0<x+y+z → (3*x+4*y+5*z)%w=0 →
      ∃ p ∈ B, p.Usable P x y z)
    (t x y z : ℕ) (total : 3*x+4*y+5*z=w*t) (ok : P x y z) :
    Pack n S o t (parts x y z) := by
  apply pack_available hs positive B P tables _ peel t x y z total ok
  intro p hp
  simpa using ClosedTile.packWith hs bound (room p hp) (tables p hp)

end AlspachWidthSix.Interval
end

/- Open paths and their extensions. -/
section
open SimpleGraph AlspachConjecture

namespace AlspachWidthSix.Interval

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

structure OpenPiece (G : SimpleGraph V) (u v : V) where
  cycles : Multiset (SimpleGraph.Cycle G)
  path : G.Walk u v
  simple : path.IsPath

structure Arms (G : SimpleGraph V) (a u v b : V) where
  cycles : Multiset (SimpleGraph.Cycle G)
  left : G.Walk a u
  right : G.Walk v b
  leftSimple : left.IsPath
  rightSimple : right.IsPath

def OpenPiece.uses {u v} (p : OpenPiece G u v) (e : Sym2 V) : ℕ :=
  (p.cycles.filter fun c => e ∈ c.edges).card + p.path.edges.count e

def Arms.uses {a u v b} (p : Arms G a u v b) (e : Sym2 V) : ℕ :=
  (p.cycles.filter fun c => e ∈ c.edges).card + p.left.edges.count e + p.right.edges.count e

omit [DecidableEq V] in
private theorem append_simple {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (sep : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  exact ⟨hp.support_nodup,hq.support_nodup.tail,sep⟩

def OpenPiece.extend {a u v b : V} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first : q.left.support.Disjoint p.path.support.tail)
    (last : (q.left.append p.path).support.Disjoint q.right.support.tail) : OpenPiece G a b where
  cycles := p.cycles+q.cycles
  path := (q.left.append p.path).append q.right
  simple := append_simple (append_simple q.leftSimple p.simple first) q.rightSimple last

theorem OpenPiece.extend_uses {a u v b} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first last) (e : Sym2 V) :
    (p.extend q first last).uses e = p.uses e + q.uses e := by
  simp only [OpenPiece.extend,OpenPiece.uses,Arms.uses,Multiset.filter_add,Multiset.card_add,
    Walk.edges_append,List.count_append]
  omega

omit [DecidableEq V] in
theorem OpenPiece.extend_length {a u v b} (p : OpenPiece G u v) (q : Arms G a u v b)
    (first last) :
    (p.extend q first last).path.length = p.path.length + q.left.length + q.right.length := by
  simp [OpenPiece.extend,add_comm]

def OpenPiece.close {u v} (p : OpenPiece G u v) (q : G.Walk v u) (hq : q.IsPath)
    (sep : p.path.support.tail.Disjoint q.support.tail)
    (long : 1<p.path.length ∨ 1<q.length) : SimpleGraph.Cycle G :=
  ⟨u,p.path.append q,p.simple.isCycle_append hq sep long⟩

end AlspachWidthSix.Interval
end

/- The edge reserved to close the open path. -/
section
open SimpleGraph AlspachConjecture

namespace AlspachWidthSix.Interval

open Classical in
noncomputable def edgeCount {V : Type*} (B : SimpleGraph V) (e : Sym2 V) : ℕ :=
  if e ∈ B.edgeSet then 1 else 0

variable {V : Type*} [DecidableEq V] {K B T : SimpleGraph V}

structure Marked (K B : SimpleGraph V) (u v : V) where
  piece : OpenPiece K u v
  closing : K.Adj v u
  cover (e : Sym2 V) :
    piece.uses e + (if e=s(u,v) then 1 else 0) = edgeCount B e

end AlspachWidthSix.Interval
end

/- Reading a finite certificate with a reserved edge. -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace AlspachWidthSix.Interval.ClosedTile

private def readRow (p : ClosedTile) (pad left right : ℕ) :=
  let s := p.cells+pad+1
  let a := p.cells+left
  let b := p.cells+right
  let cycle := p.rows.head!
  let tail := (cycle.rotateLeft (cycle.idxOf a)).tail
  let via := (if tail.head?=some b then tail.reverse else tail).dropLast
  let G := completeGraph (Fin s)
  (do
    let q ← Table.follow G (a:Fin s) (b:Fin s) (via.map fun i => (i:Fin s))
    if h : q.support.Nodup then
      return ⟨Table.cycles G (p.vertices s).tail,q,by simpa only [Walk.isPath_def] using h⟩
    else none : Option (OpenPiece G (a:Fin s) (b:Fin s)))

def MarkedRow (p : ClosedTile) (w pad left right k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  match readRow p pad left right with
  | none => False
  | some q =>
    Fast.Valid (Fast.family q.cycles + (q.path.edges : Multiset _) +
      {s(((p.cells+left:ℕ):Fin (p.cells+pad+1)),((p.cells+right:ℕ):Fin (p.cells+pad+1)))}) S o p.cells ∧
    lengths q.cycles=parts p.x p.y p.z ∧ q.path.length+1=k ∧
    (∀ v ∈ q.path.support, p.cells+pad+1 ≤ k+v.val) ∧ 3*p.x+4*p.y+5*p.z+k=w*p.cells

instance (p : ClosedTile) (w pad left right k : ℕ) (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.MarkedRow w pad left right k S o) := by
  unfold MarkedRow; split <;> infer_instance

theorem read_mark {w pad left right k : ℕ} {S : Finset ℕ} {o : ℕ → ℕ} {r : ClosedTile}
    (lr : left < right) (inside : right ≤ pad) (h : r.MarkedRow w pad left right k S o) :
    ∃ p : Marked (completeGraph (Fin (r.cells+pad+1))) (window (r.cells+pad+1) S o r.cells)
        ((r.cells+left:ℕ):Fin (r.cells+pad+1)) ((r.cells+right:ℕ):Fin (r.cells+pad+1)),
      lengths p.piece.cycles=parts r.x r.y r.z ∧ p.piece.path.length+1=k ∧
      (∀ v∈p.piece.path.support, r.cells+pad+1 ≤ k+v.val) ∧ 3*r.x+4*r.y+5*r.z+k=w*r.cells := by
  unfold MarkedRow at h
  split at h
  · contradiction
  next q _ =>
    refine ⟨⟨q,?_,?_⟩,h.2⟩
    · intro eq
      have e := congrArg Fin.val eq
      simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show r.cells+left<r.cells+pad+1 by omega),
        Nat.mod_eq_of_lt (show r.cells+right<r.cells+pad+1 by omega)] at e
      omega
    · intro e
      induction e using Sym2.ind with
      | h i j =>
        have val := Fast.valid_count h.1 i j
        simp only [Multiset.count_add,Fast.count_family,Multiset.coe_count,
          Multiset.count_singleton] at val
        by_cases a : (window (r.cells+pad+1) S o r.cells).Adj i j <;> simpa [edgeCount,a,OpenPiece.uses,eq_comm] using val

end AlspachWidthSix.Interval.ClosedTile
end

/- Transporting paths and cycles into the circulant. -/
section
open SimpleGraph

namespace AlspachWidthSix.Interval

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

abbrev completeHom (f : V ↪ W) : completeGraph V →g completeGraph W where
  toFun := f
  map_rel' h eq := h (f.injective eq)

private def moveCycle (f : V ↪ W) (c : SimpleGraph.Cycle (completeGraph V)) :
    SimpleGraph.Cycle (completeGraph W) :=
  ⟨f c.base,c.walk.map (completeHom f),c.isCycle.map f.injective⟩

omit [DecidableEq V] [DecidableEq W] in
private theorem move_edges (f : V ↪ W) (c : SimpleGraph.Cycle (completeGraph V)) :
    (moveCycle f c).edges = c.edges.map f.sym2Map := c.walk.edges_map _

def Arms.map {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W) :
    Arms (completeGraph W) (f a) (f u) (f v) (f b) where
  cycles := q.cycles.map (moveCycle f)
  left := q.left.map (completeHom f)
  right := q.right.map (completeHom f)
  leftSimple := q.leftSimple.map f.injective
  rightSimple := q.rightSimple.map f.injective

theorem Arms.map_uses {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W) (e : Sym2 V) :
    (q.map f).uses (f.sym2Map e) = q.uses e := by
  simp only [Arms.uses,Arms.map,Multiset.filter_map,Multiset.card_map,Function.comp_def,
    move_edges,List.mem_map]
  rw [q.left.edges_map (completeHom f),q.right.edges_map (completeHom f)]
  change _ + ((q.left.edges.map f.sym2Map).count (f.sym2Map e)) +
    ((q.right.edges.map f.sym2Map).count (f.sym2Map e)) = _
  simp only [f.sym2Map.injective.eq_iff,exists_eq_right,List.count_map_of_injective _ _ f.sym2Map.injective]

omit [DecidableEq V] in
theorem Arms.outside {a u v b} (q : Arms (completeGraph V) a u v b) (f : V ↪ W)
    (e : Sym2 W) (miss : ∀ z, f.sym2Map z ≠ e) : (q.map f).uses e = 0 := by
  have zero (L : List (Sym2 V)) : (L.map f.sym2Map).count e = 0 := by
    apply List.count_eq_zero.mpr
    rintro h
    obtain ⟨z,_,eq⟩ := List.mem_map.mp h
    exact miss z eq
  simp only [Arms.uses,Arms.map,Multiset.filter_map,Multiset.card_map,Function.comp_def,
    move_edges,List.mem_map]
  rw [q.left.edges_map (completeHom f),q.right.edges_map (completeHom f)]
  change _ + (q.left.edges.map f.sym2Map).count e + (q.right.edges.map f.sym2Map).count e = _
  simp only [miss,and_false,exists_false,Multiset.filter_false,Multiset.card_zero,zero,Nat.zero_add]

private def OpenPiece.asArms {a b} (p : OpenPiece (completeGraph V) a b) :
    Arms (completeGraph V) a b b b :=
  ⟨p.cycles,p.path,.nil,p.simple,by simp⟩

def OpenPiece.map {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    OpenPiece (completeGraph W) (f a) (f b) :=
  let q := p.asArms.map f
  ⟨q.cycles,q.left,q.leftSimple⟩

theorem OpenPiece.map_uses {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) (e : Sym2 V) :
    (p.map f).uses (f.sym2Map e) = p.uses e := by
  simpa [OpenPiece.uses,Arms.uses,OpenPiece.map,OpenPiece.asArms,Arms.map] using p.asArms.map_uses f e

omit [DecidableEq V] [DecidableEq W] in
theorem Arms.map_lengths [Fintype V] [Fintype W] {a u v b}
    (q : Arms (completeGraph V) a u v b) (f : V ↪ W) :
    AlspachConjecture.lengths (q.map f).cycles = AlspachConjecture.lengths q.cycles := by
  simp [Arms.map,AlspachConjecture.lengths,Multiset.map_map,Function.comp_def,moveCycle,
    SimpleGraph.Cycle.length]
  rfl

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_lengths [Fintype V] [Fintype W] {a b}
    (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    AlspachConjecture.lengths (p.map f).cycles = AlspachConjecture.lengths p.cycles :=
  p.asArms.map_lengths f

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_support {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    (p.map f).path.support = p.path.support.map f := p.path.support_map _

omit [DecidableEq V] [DecidableEq W] in
theorem OpenPiece.map_length {a b} (p : OpenPiece (completeGraph V) a b) (f : V ↪ W) :
    (p.map f).path.length = p.path.length := p.path.length_map _

def Marked.map {T : SimpleGraph V} {a b} (p : Marked (completeGraph V) T a b) (f : V ↪ W) :
    Marked (completeGraph W) (T.map f) (f a) (f b) where
  piece := p.piece.map f
  closing := fun eq => p.closing (f.injective eq)
  cover e := by
    classical
    by_cases hit : ∃ z, f.sym2Map z=e
    · obtain ⟨z,rfl⟩ := hit
      rw [OpenPiece.map_uses]
      have image : s(f a,f b) = f.sym2Map s(a,b) := rfl
      simpa only [image,edgeCount,edgeSet_map,Set.mem_image,f.sym2Map.injective.eq_iff,
        exists_eq_right] using p.cover z
    · push Not at hit
      have ab := hit s(a,b)
      change s(f a,f b) ≠ e at ab
      have absent : e ∉ (T.map f).edgeSet := by
        rw [edgeSet_map,Set.mem_image]
        rintro ⟨z,_,eq⟩
        exact hit z eq
      have zero : (p.piece.map f).uses e=0 := by
        simpa [OpenPiece.uses,Arms.uses,OpenPiece.map,OpenPiece.asArms,Arms.map] using
          p.piece.asArms.outside f e hit
      simp [zero,ab.symm,edgeCount,absent]

end AlspachWidthSix.Interval
end

/- Closing the reserved edge and recovering cycles of the interval graph. -/
section
open SimpleGraph AlspachConjecture

namespace AlspachWidthSix.Interval

variable {V : Type*} [DecidableEq V] [Fintype V] {K B : SimpleGraph V}

theorem realizes_counts (C : Multiset (SimpleGraph.Cycle K))
    (cover : ∀ e, (C.filter fun c => e ∈ c.edges).card = edgeCount B e) :
    Realizes B (lengths C) := by
  classical
  have inside (c : {c // c∈C}) (e : Sym2 V) (he : e ∈ c.val.edges) : e ∈ B.edgeSet := by
    by_contra outside
    have hit : 0 < (C.filter fun c => e ∈ c.edges).card := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c.val,Multiset.mem_filter.mpr ⟨c.property,he⟩⟩
    have h := cover e
    rw [edgeCount,if_neg outside] at h
    exact (Nat.ne_of_gt hit) h
  let move (c : {c // c∈C}) : SimpleGraph.Cycle B :=
    ⟨c.val.base,c.val.walk.transfer B (inside c),c.val.isCycle.transfer (inside c)⟩
  have edges (c : {c // c∈C}) : (move c).edges = c.val.edges := Walk.edges_transfer ..
  have len (c : {c // c∈C}) : (move c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map move,?_,?_⟩
  · intro e he
    rw [Multiset.filter_map,Multiset.card_map]
    simp only [Function.comp_def,edges]
    rw [Multiset.filter_attach C (fun c => e ∈ c.edges),Multiset.card_map,Multiset.card_attach,cover]
    exact if_pos (mem_edgeFinset.mp he)
  · simp only [lengths,Multiset.map_map,Function.comp_def,len,Multiset.attach_map_val']

theorem OpenPiece.finish_block {u v} (p : OpenPiece K u v) (q : K.Walk v u)
    (hq : q.IsPath) (sep : p.path.support.tail.Disjoint q.support.tail)
    (long : 1<p.path.length ∨ 1<q.length)
    (cover : ∀ e, p.uses e + q.edges.count e = edgeCount B e) :
    Realizes B (lengths p.cycles + {p.path.length+q.length}) := by
  classical
  let c := p.close q hq sep long
  have h := realizes_counts (B := B) (p.cycles+{c}) (by
    intro e
    rw [Multiset.filter_add,Multiset.card_add,Multiset.filter_singleton]
    have cov := cover e
    dsimp only [OpenPiece.uses] at cov
    have edges : c.edges = p.path.edges ++ q.edges := Walk.edges_append ..
    by_cases hit : e ∈ c.edges
    · have nonzero := List.count_pos_iff.mpr hit
      rw [edges,List.count_append] at nonzero
      have atMost : edgeCount B e ≤ 1 := by unfold edgeCount; split <;> decide
      rw [if_pos hit,Multiset.card_singleton]
      omega
    · have zero := List.count_eq_zero.mpr hit
      rw [edges,List.count_append] at zero
      rw [if_neg hit]
      change _ + 0 = _
      omega)
  simpa [lengths,c,OpenPiece.close,SimpleGraph.Cycle.length] using h

theorem Marked.finish_block {u v} (p : Marked K B u v) (long : 1<p.piece.path.length) :
    Realizes B (lengths p.piece.cycles+{p.piece.path.length+1}) := by
  refine p.piece.finish_block p.closing.toWalk p.closing.isPath_toWalk ?_ (Or.inl long) ?_
  · have nd := p.piece.simple.support_nodup
    rw [←p.piece.path.cons_tail_support] at nd
    simpa using (List.nodup_cons.mp nd).1
  · intro e
    rw [SimpleGraph.Adj.edges_toWalk,Sym2.eq_swap (a := v) (b := u)]
    by_cases hit : e=s(u,v)
    · subst e; simpa [List.count_cons] using p.cover s(u,v)
    · simpa [hit,Ne.symm hit,List.count_cons] using p.cover e

end AlspachWidthSix.Interval
end

/- Bands of integer representatives modulo the order. -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace AlspachWidthSix.Interval.Paths

def Band {n : ℕ} [NeZero n] (a b : ℕ) (v : Fin n) : Prop :=
  ∃ i, a ≤ i ∧ i<b ∧ (i : Fin n)=v

theorem band_disjoint {n a b c : ℕ} [NeZero n] {v : Fin n} (room : c ≤ a+n)
    (h : Band a b v) (g : Band b c v) : False := by
  obtain ⟨i,il,ih,eq⟩ := h
  obtain ⟨j,jl,jh,eq'⟩ := g
  have p : ((a+(i-a) : ℕ) : Fin n) = ((a+(j-a) : ℕ) : Fin n) := by
    simpa only [show a+(i-a)=i by omega,show a+(j-a)=j by omega] using eq.trans eq'.symm
  push_cast at p
  have e := congrArg Fin.val (add_left_cancel p)
  simp only [Fin.val_natCast,Nat.mod_eq_of_lt (show i-a<n by omega),
    Nat.mod_eq_of_lt (show j-a<n by omega)] at e
  omega

end AlspachWidthSix.Interval.Paths
end

/- Extending an open path within a larger band. -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace AlspachWidthSix.Interval
open Paths

structure Trace (V : Type*) where
  u : V
  v : V
  p : OpenPiece (completeGraph V) u v

def Trace.flip {V : Type*} (P : Trace V) : Trace V :=
  ⟨P.v,P.u,⟨P.p.cycles,P.p.path.reverse,P.p.simple.reverse⟩⟩

theorem Trace.flip_uses {V : Type*} [DecidableEq V] (P : Trace V) : P.flip.p.uses=P.p.uses := by
  funext e
  simp [flip,OpenPiece.uses]

structure Lane (s : ℕ) where
  a : Fin s
  i : Fin s
  j : Fin s
  b : Fin s
  arms : Arms (completeGraph (Fin s)) a i j b

def Lane.Fresh {s} (L : Lane s) (cut : ℕ := 3) : Prop :=
  (∀ v∈L.arms.left.support, v=L.i ∨ cut ≤ v.val) ∧
  (∀ v∈L.arms.right.support.tail, cut ≤ v.val) ∧
  (∀ v : Fin s, v∈L.arms.left.support → v∈L.arms.right.support.tail → False)

instance {s} (L : Lane s) (cut : ℕ) : Decidable (L.Fresh cut) := by unfold Lane.Fresh; infer_instance

def Lane.Within {s} (L : Lane s) (lo hi : ℕ) : Prop :=
  ∀ v ∈ L.arms.left.support ++ L.arms.right.support, lo ≤ v.val ∧ v.val<hi

theorem window_val {n s : ℕ} [NeZero n] (t : ℕ) (fit : s ≤ n) (v : Fin s) :
    windowEmbedding t fit v=((t+v.val:ℕ):Fin n) := by
  change (t:Fin n)+(v.val:Fin n) = _
  rw [Nat.cast_add]

def Trace.InBand {n : ℕ} [NeZero n] (P : Trace (Fin n)) (lo hi : ℕ) :=
  ∀ v ∈ P.p.path.support, Band lo hi v

theorem Lane.route {n s : ℕ} [NeZero n] {t low lo hi cut : ℕ} (L : Lane s)
    (P : Trace (Fin n)) (fit : s ≤ n) (fresh : L.Fresh cut) (allowed : L.Within lo hi)
    (hu : P.u=windowEmbedding t fit L.i) (hv : P.v=windowEmbedding t fit L.j)
    (old : P.InBand low (t+cut)) (start : low ≤ t+lo) (room : t+hi ≤ low+n)
    (roomOld : cut ≤ hi) :
    ∃ R : Trace (Fin n), R.u=windowEmbedding t fit L.a ∧ R.v=windowEmbedding t fit L.b ∧
      R.p.uses = P.p.uses+(L.arms.map (windowEmbedding t fit)).uses ∧
      lengths R.p.cycles=lengths P.p.cycles+lengths L.arms.cycles ∧
      R.p.path.length=P.p.path.length+L.arms.left.length+L.arms.right.length ∧
      R.InBand low (t+hi) := by
  let f := windowEmbedding t fit
  obtain ⟨u,v,p⟩ := P
  dsimp only at hu hv
  subst u v
  let Q := L.arms.map f
  have ls : Q.left.support = L.arms.left.support.map f := L.arms.left.support_map _
  have rs : Q.right.support = L.arms.right.support.map f := L.arms.right.support_map _
  have rt : Q.right.support.tail = L.arms.right.support.tail.map f := by
    rw [rs]; cases L.arms.right.support <;> rfl
  have range (v : Fin s) (h : v∈L.arms.left.support ∨ v∈L.arms.right.support) :
      Band low (t+hi) (f v) ∧ (cut ≤ v.val → Band (t+cut) (t+hi) (f v)) := by
    obtain ⟨lb,ub⟩ := allowed v (List.mem_append.mpr h)
    exact ⟨⟨_,by omega,by omega,(window_val ..).symm⟩,
      fun h => ⟨_,by omega,by omega,(window_val ..).symm⟩⟩
  have first : Q.left.support.Disjoint p.path.support.tail := by
    intro v l h
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp (ls ▸ l)
    rcases fresh.1 i mem with e|gt
    · subst i
      have nd := p.simple.support_nodup
      rw [←p.path.cons_tail_support] at nd
      exact (List.nodup_cons.mp nd).1 h
    · exact band_disjoint room (old _ (List.mem_of_mem_tail h)) ((range i (.inl mem)).2 gt)
  have last : (Q.left.append p.path).support.Disjoint Q.right.support.tail := by
    intro v h r
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp (rt ▸ r)
    rcases (Walk.mem_support_append_iff ..).mp h with hl|hp
    · obtain ⟨j,hj,eq⟩ := List.mem_map.mp (ls ▸ hl)
      exact fresh.2.2 i (f.injective eq ▸ hj) mem
    · exact band_disjoint room (old _ hp) ((range i (.inr (List.mem_of_mem_tail mem))).2 (fresh.2.1 i mem))
  let R := p.extend Q first last
  refine ⟨⟨_,_,R⟩,rfl,rfl,funext (p.extend_uses Q first last),?_,?_,?_⟩
  · change (p.cycles+Q.cycles).map _ = _
    rw [Multiset.map_add]
    exact congrArg (lengths p.cycles + ·) (L.arms.map_lengths f)
  · exact (p.extend_length Q first last).trans (by
      change _+Q.left.length+Q.right.length=_
      rw [show Q.left.length=L.arms.left.length from Walk.length_map ..,
        show Q.right.length=L.arms.right.length from Walk.length_map ..])
  · intro v h
    change v∈((Q.left.append p.path).append Q.right).support at h
    rw [Walk.mem_support_append_iff,Walk.mem_support_append_iff,ls,rs] at h
    rcases h with (h|h)|h
    · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h; exact (range i (.inl mem)).1
    · obtain ⟨i,lb,ub,eq⟩ := old _ h; exact ⟨i,lb,by omega,eq⟩
    · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h; exact (range i (.inr mem)).1

theorem Trace.align {n : ℕ} [NeZero n] (P : Trace (Fin n)) (u v : Fin n)
    (ends : (P.u=u ∧ P.v=v) ∨ (P.u=v ∧ P.v=u)) (lo hi : ℕ) (inside : P.InBand lo hi) :
    ∃ R : Trace (Fin n), R.u=u ∧ R.v=v ∧ R.p.uses=P.p.uses ∧
      lengths R.p.cycles=lengths P.p.cycles ∧ R.p.path.length=P.p.path.length ∧ R.InBand lo hi := by
  rcases ends with ⟨a,b⟩|⟨b,a⟩
  · exact ⟨P,a,b,rfl,rfl,rfl,inside⟩
  · exact ⟨P.flip,a,b,P.flip_uses,rfl,Walk.length_reverse _,by simpa [flip,InBand] using inside⟩

def Lane.first {s : ℕ} (L : Lane s) := min L.a.val L.b.val
def Lane.last {s : ℕ} (L : Lane s) := max L.a.val L.b.val

theorem Lane.route_ordered {n s : ℕ} [NeZero n] {t low lo hi cut : ℕ} (L : Lane s)
    (P : Trace (Fin n)) (fit : s ≤ n) (fresh : L.Fresh cut) (allowed : L.Within lo hi)
    (hu : P.u=((t+L.i.val:ℕ):Fin n)) (hv : P.v=((t+L.j.val:ℕ):Fin n))
    (old : P.InBand low (t+cut)) (start : low ≤ t+lo) (room : t+hi ≤ low+n) (sz : cut ≤ hi) :
    ∃ R : Trace (Fin n), R.u=((t+L.first:ℕ):Fin n) ∧ R.v=((t+L.last:ℕ):Fin n) ∧
      R.p.uses=P.p.uses+(L.arms.map (windowEmbedding t fit)).uses ∧
      lengths R.p.cycles=lengths P.p.cycles+lengths L.arms.cycles ∧
      R.p.path.length=P.p.path.length+(L.arms.left.length+L.arms.right.length) ∧
      R.InBand low (t+hi) := by
  obtain ⟨T,ta,tb,use,size,len,band⟩ := L.route P fit fresh allowed
    (hu.trans (window_val ..).symm) (hv.trans (window_val ..).symm) old start room sz
  rw [window_val] at ta tb
  have ends : (T.u=((t+L.first:ℕ):Fin n) ∧ T.v=((t+L.last:ℕ):Fin n)) ∨
      (T.u=((t+L.last:ℕ):Fin n) ∧ T.v=((t+L.first:ℕ):Fin n)) := by
    rcases le_total L.a.val L.b.val with h|h
    · exact Or.inl (by simpa [first,last,min_eq_left h,max_eq_right h] using And.intro ta tb)
    · exact Or.inr (by simpa [first,last,min_eq_right h,max_eq_left h] using And.intro ta tb)
  obtain ⟨R,u,v,e,m,l,b⟩ := T.align _ _ ends _ _ band
  exact ⟨R,u,v,e.trans use,m.trans size,l.trans (by simpa only [add_assoc] using len),b⟩

end AlspachWidthSix.Interval
end

/- Transport of edge multiplicities. -/
section
open SimpleGraph

namespace AlspachWidthSix.Interval

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def atom (u v : V) (e : Sym2 V) : ℕ := if e=s(u,v) then 1 else 0

open Classical in
noncomputable def pushMass (f : V ↪ W) (F : Sym2 V → ℕ) (e : Sym2 W) :=
  if h : ∃ z, f.sym2Map z=e then F h.choose else 0

omit [DecidableEq V] [DecidableEq W] in
theorem push_hit (f : V ↪ W) (F : Sym2 V → ℕ) (e : Sym2 V) :
    pushMass f F (f.sym2Map e)=F e := by
  have h : ∃ z, f.sym2Map z=f.sym2Map e := ⟨e,rfl⟩
  simp only [pushMass,dif_pos h,f.sym2Map.injective h.choose_spec]

omit [DecidableEq V] [DecidableEq W] in
theorem push_miss (f : V ↪ W) (F : Sym2 V → ℕ) (e : Sym2 W) (h : ∀z, f.sym2Map z≠e) :
    pushMass f F e=0 := dif_neg (by simpa using h)

omit [DecidableEq V] [DecidableEq W] in
theorem push_add (f : V ↪ W) (A B : Sym2 V → ℕ) :
    pushMass f (A+B) = pushMass f A + pushMass f B := by
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h; simp only [Pi.add_apply,push_hit]
  · push Not at h; simp only [Pi.add_apply,push_miss _ _ _ h,Nat.zero_add]

theorem push_atom (f : V ↪ W) (u v : V) : pushMass f (atom u v) = atom (f u) (f v) := by
  funext e
  have image : s(f u,f v)=f.sym2Map s(u,v) := rfl
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h
    simp only [push_hit,atom,image,f.sym2Map.injective.eq_iff]
  · push Not at h
    simp only [push_miss _ _ _ h,atom,image,if_neg (h s(u,v)).symm]

omit [DecidableEq V] [DecidableEq W] in
theorem push_graph (f : V ↪ W) (B : SimpleGraph V) :
    pushMass f (edgeCount B)=edgeCount (B.map f) := by
  classical
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h
    simp only [push_hit,edgeCount,edgeSet_map,Set.mem_image,f.sym2Map.injective.eq_iff,exists_eq_right]
  · push Not at h
    simp only [push_miss _ _ _ h,edgeCount,edgeSet_map,Set.mem_image,h,and_false,exists_false,if_false]

theorem push_arms (f : V ↪ W) {a u v b} (q : Arms (completeGraph V) a u v b) :
    pushMass f q.uses = (q.map f).uses := by
  funext e
  by_cases h : ∃ z, f.sym2Map z=e
  · obtain ⟨z,rfl⟩ := h; rw [push_hit,Arms.map_uses]
  · push Not at h; rw [push_miss _ _ _ h,q.outside _ _ h]

end AlspachWidthSix.Interval
end

/- Growing an interval with a reserved closing edge. -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace AlspachWidthSix.Interval
open Paths (Band)

structure Boundary where
  S : Finset ℕ
  o : ℕ → ℕ
  pad : ℕ
  left : ℕ
  right : ℕ
  ordered : left<right
  inside : right<pad
  bound (d : ℕ) : d∈S → o d+d ≤ pad

structure Boundary.State (J : Boundary) (n t k : ℕ) [NeZero n] (m : Multiset ℕ) where
  mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t)
    ((t+J.left:ℕ):Fin n) ((t+J.right:ℕ):Fin n)
  sizes : lengths mark.piece.cycles=m
  length : mark.piece.path.length+1=k
  vertices : ∀ v∈mark.piece.path.support, Band J.pad (t+J.pad) v

def Lane.smallEnd {s} (L : Lane s) : Fin s := min L.a L.b
def Lane.largeEnd {s} (L : Lane s) : Fin s := max L.a L.b

theorem Lane.smallEnd_val {s} (L : Lane s) : L.smallEnd.val=L.first := by
  rcases le_total L.a L.b with h|h
  · simp [smallEnd,first,min_eq_left h,min_eq_left (show L.a.val ≤ L.b.val from h)]
  · simp [smallEnd,first,min_eq_right h,min_eq_right (show L.b.val ≤ L.a.val from h)]
theorem Lane.largeEnd_val {s} (L : Lane s) : L.largeEnd.val=L.last := by
  rcases le_total L.a L.b with h|h
  · simp [largeEnd,last,max_eq_right h,max_eq_right (show L.a.val ≤ L.b.val from h)]
  · simp [largeEnd,last,max_eq_left h,max_eq_left (show L.b.val ≤ L.a.val from h)]

structure Boundary.Tile (J : Boundary) (d : ℕ) (m : Multiset ℕ) where
  L : Lane (d+J.pad)
  src : L.i.val=J.left ∧ L.j.val=J.right
  dest : L.first=d+J.left ∧ L.last=d+J.right
  fresh : L.Fresh J.pad
  sizes : lengths L.arms.cycles=m
  length : L.arms.left.length+L.arms.right.length=d
  cover : L.arms.uses + atom L.smallEnd L.largeEnd =
    edgeCount (window (d+J.pad) J.S J.o d)+atom L.i L.j

theorem mass_split {n t d : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    (hs : Short n S) (room : t+d ≤ n) :
    edgeCount (block n S o 0 (t+d))=edgeCount (block n S o 0 t)+edgeCount (block n S o t d) := by
  obtain ⟨eq,dis⟩ := split_block hs o (a:=0) (t:=t) (u:=d) (by omega)
  simp only [Nat.zero_add] at eq dis
  classical
  funext e
  have ex : e ∈ (block n S o 0 t).edgeSet → e ∉ (block n S o t d).edgeSet := fun h => Set.disjoint_left.mp dis h
  simp only [eq,edgeCount,edgeSet_sup,Set.mem_union,Pi.add_apply]; split_ifs <;> simp_all

theorem Boundary.State.grow {J : Boundary} {n t k d : ℕ} [NeZero n] {m r : Multiset ℕ}
    (p : J.State n t k m) (tile : J.Tile d r) (hs : Short n J.S)
    (lo : J.pad ≤ t) (room : t+d ≤ n) : Nonempty (J.State n (t+d) (k+d) (m+r)) := by
  let P : Trace (Fin n) := ⟨_,_,p.mark.piece⟩
  have fit : d+J.pad ≤ n := by omega
  let f := windowEmbedding t fit
  obtain ⟨su,sv⟩ := tile.src
  obtain ⟨du,dv⟩ := tile.dest
  have all : tile.L.Within 0 (d+J.pad) := fun v _ => ⟨Nat.zero_le _,v.isLt⟩
  obtain ⟨R,ru,rv,uses,size,len,band⟩ := tile.L.route_ordered P fit tile.fresh all
    (by change ((t+J.left:ℕ):Fin n)=_; rw [su]) (by change ((t+J.right:ℕ):Fin n)=_; rw [sv])
    p.vertices (by omega) (by omega) (by omega)
  have u : R.u=((t+d+J.left:ℕ):Fin n) := by simpa only [du,Nat.add_assoc] using ru
  have v : R.v=((t+d+J.right:ℕ):Fin n) := by simpa only [dv,Nat.add_assoc] using rv
  have src₁ : f tile.L.i=((t+J.left:ℕ):Fin n) := by rw [window_val,su]
  have src₂ : f tile.L.j=((t+J.right:ℕ):Fin n) := by rw [window_val,sv]
  have end₁ : f tile.L.smallEnd=R.u := by rw [window_val,Lane.smallEnd_val,ru]
  have end₂ : f tile.L.largeEnd=R.v := by rw [window_val,Lane.largeEnd_val,rv]
  have neq : R.v≠R.u := by
    rw [←end₁,←end₂]
    intro eq
    have h := congrArg Fin.val (f.injective eq)
    rw [Lane.largeEnd_val,Lane.smallEnd_val,du,dv] at h
    have := J.ordered; omega
  have tileMass := congrArg (pushMass f) tile.cover
  simp only [push_add,push_atom,push_graph,push_arms,src₁,src₂,end₁,end₂] at tileMass
  have graph : (window (d+J.pad) J.S J.o d).map f=block n J.S J.o t d :=
    map_window hs _ fit (fun a ha => by have := J.bound a ha; omega) t
  rw [graph] at tileMass
  let mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 (t+d)) R.u R.v := {
    piece := R.p
    closing := neq
    cover e := by
      have h₁ := p.mark.cover e
      have h₂ := congrFun tileMass e
      have h₃ := congrFun uses e
      have h₄ := congrFun (mass_split (o:=J.o) hs room) e
      change R.p.uses e+_=_
      change R.p.uses e=p.mark.piece.uses e+(tile.L.arms.map f).uses e at h₃
      simp only [Pi.add_apply,atom] at h₂ h₄
      omega }
  have sz : lengths mark.piece.cycles=m+r := size.trans (congrArg₂ (·+·) p.sizes tile.sizes)
  have l : mark.piece.path.length+1=k+d := by
    change R.p.path.length+1=_
    change R.p.path.length=p.mark.piece.path.length+_ at len
    have := p.length; have := tile.length; omega
  have vs : ∀ i∈mark.piece.path.support, Band J.pad (t+d+J.pad) i := by
    change R.InBand J.pad (t+d+J.pad); simpa only [Nat.add_assoc] using band
  have ret {a b : Fin n} (M : Marked (completeGraph (Fin n)) (block n J.S J.o 0 (t+d)) a b)
      (ha : a=((t+d+J.left:ℕ):Fin n)) (hb : b=((t+d+J.right:ℕ):Fin n))
      (ms : lengths M.piece.cycles=m+r) (ml : M.piece.path.length+1=k+d)
      (mv : ∀ i∈M.piece.path.support, Band J.pad (t+d+J.pad) i) :
      Nonempty (J.State n (t+d) (k+d) (m+r)) := by subst a b; exact ⟨⟨M,ms,ml,mv⟩⟩
  exact ret mark u v sz l vs

theorem Boundary.State.finish {J : Boundary} {n t k : ℕ} [NeZero n] {m : Multiset ℕ}
    (p : J.State n t k m) (hk : 3 ≤ k) : Realizes (block n J.S J.o 0 t) (m+{k}) := by
  have len := p.length
  simpa only [p.sizes,len] using p.mark.finish_block (by omega)

end AlspachWidthSix.Interval
end

/- Verifying local extensions. -/
section
open SimpleGraph AlspachConjecture

namespace AlspachWidthSix.Interval

theorem count_pair {V : Type*} (B : SimpleGraph V) [DecidableRel B.Adj] (u v : V) :
    edgeCount B s(u,v) = if B.Adj u v then 1 else 0 := by
  classical
  by_cases h : B.Adj u v
  · rw [if_pos h]
    exact if_pos (show s(u,v)∈B.edgeSet from h)
  · rw [if_neg h]
    exact if_neg (show s(u,v)∉B.edgeSet from h)

def Boundary.tile_of_lane (J : Boundary) (d : ℕ) (m : Multiset ℕ) (L : Lane (d+J.pad))
    (src : L.i.val=J.left ∧ L.j.val=J.right)
    (dest : L.first=d+J.left ∧ L.last=d+J.right) (fresh : L.Fresh J.pad)
    (sizes : lengths L.arms.cycles=m) (len : L.arms.left.length+L.arms.right.length=d)
    (edges : ∀ i j, L.arms.uses s(i,j)+atom L.smallEnd L.largeEnd s(i,j) =
      (if (window (d+J.pad) J.S J.o d).Adj i j then 1 else 0)+atom L.i L.j s(i,j)) :
    J.Tile d m := by
  refine ⟨L,src,dest,fresh,sizes,len,?_⟩
  funext e
  induction e using Sym2.ind with
  | h i j =>
    change L.arms.uses s(i,j)+atom L.smallEnd L.largeEnd s(i,j) =
      edgeCount (window (d+J.pad) J.S J.o d) s(i,j)+atom L.i L.j s(i,j)
    rw [count_pair]
    exact edges i j

end AlspachWidthSix.Interval
end

/- Reading the two extending paths from vertex lists. -/
section
open SimpleGraph AlspachConjecture

namespace AlspachWidthSix.Interval.Paths

private def readArm {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (via : List V) : Option (G.Walk u v) :=
  if h : u=v ∧ via=[] then some (by rw [←h.1])
  else Table.follow G u v via

def makeArms {k : ℕ} (a u v b : Fin k)
    (left right : List (Fin k)) (rows : List (List (Fin k))) :
    Option (Arms (completeGraph (Fin k)) a u v b) := do
  let l ← readArm (completeGraph (Fin k)) a u left
  let r ← readArm (completeGraph (Fin k)) v b right
  if h : l.support.Nodup ∧ r.support.Nodup then
    return ⟨(Table.cycles (completeGraph (Fin k)) rows : Multiset _),l,r,by simpa only [Walk.isPath_def] using h.1,by simpa only [Walk.isPath_def] using h.2⟩
  else none

end AlspachWidthSix.Interval.Paths
end

/- Starting the open path after a prefix of small cycles. -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace AlspachWidthSix.Interval

theorem closed_family {V : Type*} [Fintype V] [DecidableEq V] {B : SimpleGraph V}
    {m : Multiset ℕ} (h : Realizes B m) :
    ∃ C : Multiset (Cycle (completeGraph V)), lengths C=m ∧
      ∀ e, (C.filter fun c => e ∈ c.edges).card=edgeCount B e := by
  classical
  obtain ⟨D,hD,rfl⟩ := h
  refine ⟨D.map (liftCycle (K:=completeGraph V) le_top), by simp [lengths,Multiset.map_map],?_⟩
  intro e
  have same (s : Multiset (Cycle B)) :
      ((s.map (liftCycle (K:=completeGraph V) le_top)).filter fun c => e ∈ c.edges).card =
        (s.filter fun c => e ∈ c.edges).card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => by_cases mem : e∈a.edges <;> simp [mem,ih]
  rw [same]
  by_cases mem : e∈B.edgeSet
  · simpa [edgeCount,mem] using hD e (mem_edgeFinset.mpr mem)
  · have zero : D.filter (fun c => e∈c.edges)=0 := by
      apply Multiset.eq_zero_iff_forall_notMem.mpr
      intro c hc
      exact mem (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2)
    simp [edgeCount,mem,zero]

theorem Boundary.start {J : Boundary} {n t k b s : ℕ} [NeZero n] {m r : Multiset ℕ}
    {u v : Fin s} (p : Marked (completeGraph (Fin s)) (window s J.S J.o b) u v)
    (sz : s=b+J.pad) (src : u.val=b+J.left) (dest : v.val=b+J.right)
    (ml : lengths p.piece.cycles=m) (len : p.piece.path.length+1=k)
    (vs : ∀ i∈p.piece.path.support, b+J.pad ≤ k+i.val)
    (hs : Short n J.S) (space : s ≤ n) (kt : k ≤ t) (bt : b ≤ t) (tn : t ≤ n)
    (initial : Realizes (block n J.S J.o 0 (t-b)) r) : Nonempty (J.State n t k (r+m)) := by
  classical
  let f := windowEmbedding (t-b) space
  let q := p.map f
  obtain ⟨C,Csize,Ccount⟩ := closed_family initial
  have eq : (window s J.S J.o b).map f=block n J.S J.o (t-b) b :=
    map_window hs _ space (fun d hd => by have := J.bound d hd; omega) (t-b)
  have split := mass_split (S:=J.S) (o:=J.o) (t:=t-b) (d:=b) hs (by omega)
  rw [Nat.sub_add_cancel bt] at split
  let mark : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t) (f u) (f v) := {
    piece := ⟨C+q.piece.cycles,q.piece.path,q.piece.simple⟩
    closing := q.closing
    cover e := by
      have H := (q.cover e).trans (congrArg (fun G => edgeCount G e) eq)
      have M := congrFun split e
      dsimp only [OpenPiece.uses] at H ⊢
      rw [Multiset.filter_add,Multiset.card_add,Ccount]
      simp only [Pi.add_apply] at M
      omega }
  have sizes : lengths mark.piece.cycles=r+m := by
    change lengths (C+(p.piece.map f).cycles)=_
    simpa [lengths,Multiset.map_add] using congrArg₂ (·+·) Csize ((p.piece.map_lengths f).trans ml)
  have length : mark.piece.path.length+1=k := by
    change (p.piece.map f).path.length+1=k
    rwa [OpenPiece.map_length]
  have vertices : ∀ i∈mark.piece.path.support, Paths.Band J.pad (t+J.pad) i := by
    intro i hi
    change i∈(p.piece.map f).path.support at hi
    rw [OpenPiece.map_support,List.mem_map] at hi
    obtain ⟨j,hj,rfl⟩ := hi
    have h := vs j hj
    exact ⟨t-b+j.val,by omega,by have := j.isLt; omega,(window_val ..).symm⟩
  have ret {a c : Fin n} (M : Marked (completeGraph (Fin n)) (block n J.S J.o 0 t) a c)
      (ha : a=((t+J.left:ℕ):Fin n)) (hc : c=((t+J.right:ℕ):Fin n))
      (ms : lengths M.piece.cycles=r+m) (ll : M.piece.path.length+1=k)
      (mv : ∀ i∈M.piece.path.support, Paths.Band J.pad (t+J.pad) i) :
      Nonempty (J.State n t k (r+m)) := by subst a c; exact ⟨⟨M,ms,ll,mv⟩⟩
  apply ret mark _ _ sizes length vertices
  · rw [window_val,src,←Nat.add_assoc,Nat.sub_add_cancel bt]
  · rw [window_val,dest,←Nat.add_assoc,Nat.sub_add_cancel bt]

end AlspachWidthSix.Interval
end


section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace AlspachWidthSix.Interval.Construction

private abbrev S : Finset ℕ := {1, 2, 3, 4, 5, 7}

/-- Column i consists of the triangles (i, i+5, i+7) and (i+3, i+6, i+7). -/
private def offset : ℕ → ℕ
  | 1 => 6
  | 2 => 5
  | 3 => 3
  | 4 => 3
  | _ => 0

private theorem short {n : ℕ} (hn : 16 ≤ n) : Short n S := by
  intro d hd
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
  omega

private theorem offset_bound (d : ℕ) (hd : d ∈ S) : offset d + d ≤ 7 := by
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The interval tiling allows every admissible list of small cycles other than three squares alone. -/
private abbrev Good (x y z : ℕ) : Prop := ¬ (x = 0 ∧ y = 3 ∧ z = 0)

/-- The rows give closed tilings for the minimal count triples and for absorbing an
additional group of three squares. Each cycle is given in cyclic vertex order. -/
private def closedTiles : List ClosedTile := [
  ⟨1, 2, 0, 0, [[3, 6, 7], [0, 5, 7]]⟩,
  ⟨4, 0, 6, 0, [[0, 5, 8, 7], [2, 7, 5, 9], [4, 7, 9, 8], [3, 7, 6, 10], [1, 6, 3, 8], [6, 8, 10, 9]]⟩,
  ⟨5, 0, 0, 6,
    [[0, 5, 8, 6, 7], [1, 6, 10, 7, 8], [3, 6, 9, 5, 7], [3, 8, 4, 9, 10], [2, 7, 4, 11, 9],
     [7, 9, 8, 10, 11]]⟩,
  ⟨4, 0, 1, 4, [[0, 5, 8, 4, 7], [5, 7, 6, 10, 9], [2, 7, 8, 9], [1, 6, 3, 10, 8], [3, 7, 9, 6, 8]]⟩,
  ⟨3, 0, 2, 2, [[1, 6, 3, 7, 8], [0, 5, 9, 7], [4, 7, 6, 8], [2, 7, 5, 8, 9]]⟩,
  ⟨3, 1, 0, 3, [[1, 6, 3, 7, 8], [0, 5, 8, 6, 7], [5, 7, 9], [2, 7, 4, 8, 9]]⟩,
  ⟨2, 1, 1, 1, [[0, 5, 7], [4, 7, 6, 8], [1, 6, 3, 7, 8]]⟩,
  ⟨3, 2, 3, 0, [[3, 6, 7], [1, 6, 8], [0, 5, 9, 7], [4, 7, 5, 8], [2, 7, 8, 9]]⟩,
  ⟨6, 0, 9, 0,
    [[0, 5, 9, 7], [1, 6, 10, 8], [3, 6, 9, 10], [2, 7, 8, 9], [4, 7, 11, 9], [4, 8, 12, 11],
     [5, 8, 11, 10], [3, 7, 6, 8], [5, 7, 10, 12]]⟩,
  ⟨7, 0, 3, 6,
    [[0, 5, 10, 7], [2, 7, 11, 12, 9], [1, 6, 9, 7, 8], [3, 7, 4, 9, 8], [5, 7, 6, 8, 12],
     [4, 8, 10, 9, 11], [5, 8, 11, 13, 9], [3, 6, 11, 10], [6, 10, 12, 13]]⟩,
  ⟨6, 0, 4, 4,
    [[0, 5, 9, 11, 7], [2, 7, 6, 8, 9], [1, 6, 9, 10, 8], [4, 8, 5, 7, 9], [3, 6, 10, 7],
     [4, 7, 8, 11], [3, 8, 12, 10], [5, 10, 11, 12]]⟩,
  ⟨5, 0, 5, 2,
    [[0, 5, 8, 6, 7], [1, 6, 3, 8], [3, 7, 11, 9, 10], [6, 9, 7, 10], [4, 8, 10, 11], [4, 7, 5, 9],
     [2, 7, 8, 9]]⟩,
  ⟨5, 1, 3, 3,
    [[0, 5, 8, 6, 7], [1, 6, 3, 8], [3, 7, 11, 9, 10], [4, 7, 10, 11], [4, 8, 10, 6, 9], [5, 7, 9],
     [2, 7, 8, 9]]⟩,
  ⟨4, 1, 4, 1, [[0, 5, 8, 4, 7], [5, 7, 6, 9], [2, 7, 8, 9], [3, 7, 9, 10], [3, 6, 8], [1, 6, 10, 8]]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem closedChecked : ∀ p ∈ closedTiles, p.Checked 6 6 S offset := by decide +kernel

private theorem peel (x y z : ℕ) (ok : Good x y z) (pos : 0 < x+y+z)
    (modulus : (3*x+4*y+5*z)%6=0) :
    ∃ p ∈ closedTiles, p.Usable Good x y z := by
  by_cases large : 3 ≤ x
  · refine ⟨closedTiles[0], by decide, ?_⟩
    change 2 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ ¬ (x-2=0 ∧ y-0=3 ∧ z-0=0)
    omega
  by_cases large : 10 ≤ y
  · refine ⟨closedTiles[1], by decide, ?_⟩
    change 0 ≤ x ∧ 6 ≤ y ∧ 0 ≤ z ∧ ¬ (x-0=0 ∧ y-6=3 ∧ z-0=0)
    omega
  by_cases large : 7 ≤ z
  · refine ⟨closedTiles[2], by decide, ?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 6 ≤ z ∧ ¬ (x-0=0 ∧ y-0=3 ∧ z-6=0)
    omega
  have finite : ∀ i : Fin 3, ∀ j : Fin 10, ∀ k : Fin 7, Good i j k →
      0 < i.val+j.val+k.val → (3*i.val+4*j.val+5*k.val)%6=0 →
      ∃ p ∈ closedTiles, p.Usable Good i j k := by decide +kernel
  exact finite ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩ ok pos modulus

private theorem packSmall {n : ℕ} [NeZero n] (hn : 16 ≤ n) (t x y z : ℕ)
    (total : 3*x+4*y+5*z=6*t) (good : Good x y z) : Pack n S offset t (parts x y z) := by
  have fits : ∀ p ∈ closedTiles, p.cells+6+1 ≤ 16 := by decide
  exact pack_tiles (short hn) (by decide) closedTiles Good offset_bound closedChecked
    (fun p hp => (fits p hp).trans hn) peel t x y z total good

private abbrev boundary : Boundary where
  S := S
  o := offset
  pad := 7
  left := 5
  right := 6
  ordered := by decide
  inside := by decide
  bound := offset_bound

private def lane3 : Lane 13 :=
  ⟨12, 5, 6, 11, (Paths.makeArms (12 : Fin 13) 5 6 11 [8] [7, 10, 9]
    [[3, 7, 8], [3, 6, 10], [0, 5, 7], [1, 6, 8], [4, 8, 9],
     [4, 7, 11], [2, 7, 9], [5, 6, 9], [8, 10, 11], [5, 10, 12]]).get (by decide)⟩

set_option maxHeartbeats 0 in
private def grow3 : boundary.Tile 6 (parts 10 0 0) :=
  boundary.tile_of_lane _ _ lane3 (by decide) (by decide) (by change lane3.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

private def lane4 : Lane 11 :=
  ⟨9, 5, 6, 10, (Paths.makeArms (9 : Fin 11) 5 6 10 [8, 7] []
    [[2, 7, 6, 9], [3, 7, 4, 8], [3, 6, 8, 10], [0, 5, 9, 7], [1, 6, 5, 8]]).get (by decide)⟩

set_option maxHeartbeats 0 in
private def grow4 : boundary.Tile 4 (parts 0 5 0) :=
  boundary.tile_of_lane _ _ lane4 (by decide) (by decide) (by change lane4.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

private def lane5 : Lane 8 :=
  ⟨7, 5, 6, 6, (Paths.makeArms (7 : Fin 8) 5 6 6 [] []
    [[0, 5, 6, 3, 7]]).get (by decide)⟩

set_option maxHeartbeats 0 in
private def grow5 : boundary.Tile 1 (parts 0 0 1) :=
  boundary.tile_of_lane _ _ lane5 (by decide) (by decide) (by change lane5.Fresh 7; decide)
    (by decide) (by decide) (by decide +kernel)

/-- The first cycle in each row contains the edge from cells + 5 to cells + 6.
Its vertices lie in the final band of the interval, so subsequent columns can extend it. -/
private def markedSeeds : ℕ → List ClosedTile
  | 8 => [
      ⟨4, 0, 4, 0, [[9, 5, 7, 4, 8, 6, 3, 10], [0, 5, 8, 7], [2, 7, 6, 9], [3, 7, 9, 8], [1, 6, 10, 8]]⟩,
      ⟨4, 2, 0, 2, [[9, 5, 8, 4, 7, 6, 3, 10], [0, 5, 7], [2, 7, 3, 8, 9], [1, 6, 9, 7, 8], [6, 8, 10]]⟩,
      ⟨7, 0, 1, 6,
        [[12, 8, 11, 10, 6, 7, 9, 13], [0, 5, 12, 10, 7], [2, 7, 8, 10, 9], [3, 6, 8, 5, 10],
         [5, 7, 11, 12, 9], [3, 7, 4, 8], [1, 6, 11, 9, 8], [4, 9, 6, 13, 11]]⟩,
      ⟨4, 1, 2, 1, [[9, 5, 7, 4, 8, 3, 6, 10], [0, 5, 8, 9, 7], [2, 7, 6, 9], [3, 7, 8, 10], [1, 6, 8]]⟩,
      ⟨8, 0, 0, 8,
        [[13, 10, 11, 8, 12, 9, 7, 14], [0, 5, 8, 3, 7], [1, 6, 3, 10, 8], [2, 7, 11, 13, 9],
         [6, 9, 10, 12, 13], [6, 7, 12, 14, 10], [4, 8, 6, 11, 9], [4, 7, 5, 12, 11],
         [5, 9, 8, 7, 10]]⟩,
      ⟨4, 4, 1, 0,
        [[9, 5, 8, 4, 7, 3, 6, 10], [0, 5, 7], [2, 7, 8, 9], [1, 6, 8], [6, 7, 9], [3, 8, 10]]⟩]
  | 9 => [
      ⟨5, 0, 4, 1,
        [[10, 6, 3, 8, 7, 5, 9, 4, 11], [0, 5, 8, 6, 7], [1, 6, 9, 8], [2, 7, 11, 9], [3, 7, 9, 10],
         [4, 7, 10, 8]]⟩,
      ⟨5, 7, 0, 0,
        [[10, 3, 6, 9, 5, 8, 4, 7, 11], [0, 5, 7], [1, 6, 8], [2, 7, 9], [8, 9, 10], [4, 9, 11],
         [3, 7, 8], [6, 7, 10]]⟩,
      ⟨8, 0, 1, 7,
        [[13, 9, 10, 6, 8, 11, 7, 12, 14], [0, 5, 12, 8, 7], [1, 6, 9, 5, 8], [2, 7, 10, 11, 9],
         [5, 7, 14, 10], [3, 6, 11, 12, 10], [3, 7, 4, 9, 8], [4, 8, 10, 13, 11], [6, 7, 9, 12, 13]]⟩,
      ⟨5, 1, 2, 2,
        [[10, 8, 3, 6, 9, 5, 7, 4, 11], [0, 5, 8, 6, 7], [1, 6, 10, 7, 8], [3, 7, 9, 10], [4, 8, 9],
         [2, 7, 11, 9]]⟩,
      ⟨6, 1, 6, 0,
        [[11, 4, 8, 6, 9, 7, 10, 5, 12], [0, 5, 7], [1, 6, 10, 8], [2, 7, 4, 9], [8, 9, 10, 12],
         [3, 6, 7, 8], [3, 7, 11, 10], [5, 8, 11, 9]]⟩,
      ⟨7, 1, 0, 6,
        [[12, 11, 10, 6, 8, 5, 7, 9, 13], [0, 5, 9, 4, 7], [2, 7, 10, 12, 9], [4, 8, 10, 9, 11],
         [1, 6, 11, 7, 8], [6, 9, 8, 11, 13], [3, 6, 7], [3, 8, 12, 5, 10]]⟩,
      ⟨9, 0, 0, 9,
        [[14, 12, 9, 7, 10, 8, 11, 13, 15], [0, 5, 10, 3, 7], [3, 6, 11, 9, 8], [1, 6, 13, 12, 8],
         [2, 7, 8, 6, 9], [4, 7, 6, 10, 11], [4, 8, 13, 10, 9], [5, 8, 15, 11, 12],
         [5, 7, 14, 13, 9], [7, 11, 14, 10, 12]]⟩]
  | 10 => [
      ⟨5, 0, 0, 4,
        [[10, 3, 6, 8, 5, 7, 2, 9, 4, 11], [0, 5, 9, 11, 7], [1, 6, 7, 4, 8], [3, 7, 9, 10, 8],
         [6, 9, 8, 7, 10]]⟩,
      ⟨5, 0, 5, 0,
        [[10, 6, 3, 8, 5, 7, 2, 9, 4, 11], [0, 5, 9, 7], [1, 6, 9, 8], [7, 10, 9, 11], [4, 7, 6, 8],
         [3, 7, 8, 10]]⟩,
      ⟨5, 5, 0, 1,
        [[10, 6, 3, 8, 5, 7, 2, 9, 4, 11], [0, 5, 9, 11, 7], [1, 6, 8], [4, 7, 8], [8, 9, 10],
         [6, 7, 9], [3, 7, 10]]⟩,
      ⟨5, 4, 2, 0,
        [[10, 3, 6, 9, 2, 7, 5, 8, 4, 11], [0, 5, 9, 7], [1, 6, 8], [4, 7, 11, 9], [8, 9, 10],
         [3, 7, 8], [6, 7, 10]]⟩]
  | 11 => [
      ⟨5, 0, 1, 3,
        [[10, 3, 6, 1, 8, 5, 7, 2, 9, 4, 11], [0, 5, 9, 11, 7], [4, 7, 10, 6, 8], [3, 7, 6, 9, 8],
         [7, 8, 10, 9]]⟩,
      ⟨5, 1, 4, 0,
        [[10, 3, 6, 1, 8, 5, 7, 2, 9, 4, 11], [0, 5, 9, 7], [7, 8, 9, 11], [4, 7, 10, 8], [6, 9, 10],
         [3, 7, 6, 8]]⟩,
      ⟨5, 3, 0, 2,
        [[10, 3, 6, 1, 8, 5, 7, 2, 9, 4, 11], [0, 5, 9, 11, 7], [4, 7, 10, 6, 8], [8, 9, 10],
         [3, 7, 8], [6, 7, 9]]⟩,
      ⟨5, 5, 1, 0,
        [[10, 3, 6, 1, 8, 5, 9, 2, 7, 4, 11], [0, 5, 7], [7, 9, 11], [4, 8, 9], [6, 9, 10],
         [6, 7, 10, 8], [3, 7, 8]]⟩,
      ⟨6, 0, 0, 5,
        [[11, 4, 8, 3, 6, 10, 7, 2, 9, 5, 12], [0, 5, 10, 9, 7], [1, 6, 9, 11, 8], [4, 7, 6, 8, 9],
         [5, 7, 11, 10, 8], [3, 7, 8, 12, 10]]⟩,
      ⟨6, 0, 5, 1,
        [[11, 4, 8, 10, 6, 3, 7, 2, 9, 5, 12], [0, 5, 10, 9, 7], [1, 6, 9, 8], [3, 8, 12, 10],
         [4, 7, 11, 9], [5, 7, 6, 8], [7, 8, 11, 10]]⟩]
  | 12 => [
      ⟨5, 0, 2, 2,
        [[10, 3, 6, 1, 8, 5, 0, 7, 2, 9, 4, 11], [7, 8, 9, 11], [5, 7, 6, 10, 9], [3, 7, 4, 8],
         [6, 8, 10, 7, 9]]⟩,
      ⟨6, 8, 0, 0,
        [[11, 4, 8, 1, 6, 3, 7, 2, 9, 5, 10, 12], [0, 5, 7], [5, 8, 12], [6, 8, 9], [9, 10, 11],
         [4, 7, 9], [7, 8, 11], [3, 8, 10], [6, 7, 10]]⟩,
      ⟨7, 0, 0, 6,
        [[12, 8, 6, 3, 10, 5, 7, 2, 9, 4, 11, 13], [0, 5, 8, 4, 7], [1, 6, 9, 7, 8],
         [6, 7, 11, 9, 13], [3, 7, 10, 11, 8], [6, 10, 9, 12, 11], [5, 9, 8, 10, 12]]⟩,
      ⟨6, 0, 6, 0,
        [[11, 4, 9, 2, 7, 3, 6, 1, 8, 10, 5, 12], [0, 5, 9, 7], [3, 8, 12, 10], [5, 7, 11, 8],
         [6, 9, 11, 10], [4, 7, 6, 8], [7, 8, 9, 10]]⟩]
  | 13 => [
      ⟨6, 0, 2, 3,
        [[11, 10, 3, 6, 1, 8, 4, 9, 2, 7, 0, 5, 12], [7, 10, 12, 8, 11], [4, 7, 6, 9, 11],
         [5, 8, 6, 10, 9], [3, 7, 9, 8], [5, 7, 8, 10]]⟩,
      ⟨6, 1, 5, 0,
        [[11, 4, 8, 1, 6, 3, 10, 9, 2, 7, 0, 5, 12], [6, 8, 12, 10], [6, 7, 11, 9], [8, 10, 11],
         [3, 7, 5, 8], [5, 9, 7, 10], [4, 7, 8, 9]]⟩,
      ⟨6, 1, 0, 4,
        [[11, 10, 3, 6, 1, 8, 4, 9, 2, 7, 0, 5, 12], [7, 10, 12, 8, 11], [4, 7, 6, 9, 11],
         [6, 8, 10], [3, 7, 5, 9, 8], [5, 8, 7, 9, 10]]⟩,
      ⟨6, 6, 0, 1,
        [[11, 10, 3, 6, 1, 8, 4, 9, 2, 7, 0, 5, 12], [6, 8, 12, 10, 9], [6, 7, 10], [3, 7, 8],
         [5, 7, 9], [4, 7, 11], [8, 9, 11], [5, 8, 10]]⟩,
      ⟨7, 0, 6, 1,
        [[12, 5, 10, 9, 2, 7, 3, 6, 1, 8, 4, 11, 13], [0, 5, 8, 10, 7], [3, 8, 12, 10],
         [8, 9, 12, 11], [6, 8, 7, 11], [4, 7, 5, 9], [6, 7, 9, 13], [6, 9, 11, 10]]⟩,
      ⟨8, 0, 0, 7,
        [[13, 12, 5, 7, 2, 9, 4, 8, 3, 6, 11, 10, 14], [0, 5, 8, 12, 7], [1, 6, 13, 10, 8],
         [4, 7, 9, 13, 11], [6, 7, 14, 12, 9], [7, 8, 11, 12, 10], [5, 9, 8, 6, 10],
         [3, 7, 11, 9, 10]]⟩,
      ⟨6, 5, 2, 0,
        [[11, 4, 8, 1, 6, 3, 10, 9, 2, 7, 0, 5, 12], [6, 8, 12, 10], [6, 7, 11, 9], [3, 7, 8],
         [4, 7, 9], [5, 7, 10], [5, 8, 9], [8, 10, 11]]⟩]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem markedChecked (k : ℕ) (lo : 8 ≤ k) (hi : k ≤ 13) :
    ∀ p ∈ markedSeeds k, p.MarkedRow 6 6 5 6 k S offset := by
  interval_cases k <;> decide +kernel

private theorem markedRoom (k : ℕ) (lo : 8 ≤ k) (hi : k ≤ 13) :
    ∀ p ∈ markedSeeds k, p.cells + 7 ≤ 16 := by
  interval_cases k <;> decide

set_option maxHeartbeats 0 in
private theorem markedSelect (k t x y z : ℕ) (lo : 8 ≤ k) (hi : k ≤ 13)
    (floor : k ≤ t) (total : 3*x+4*y+5*z+k=6*t) :
    ∃ p ∈ markedSeeds k, p.Usable Good x y z := by
  interval_cases k <;>
    simp only [markedSeeds, List.exists_mem_cons_iff, List.not_mem_nil,
      false_and, exists_false, or_false, ClosedTile.Usable, Good]
  all_goals try omega
  by_cases hz : 6 ≤ z
  · omega
  · interval_cases z <;> omega

/-- Closed interval tilings containing a cycle of length six or seven. -/
private def ordinarySeeds : ℕ → List ClosedTile
  | 6 => [
      ⟨3, 0, 3, 0, [[6, 7, 2, 9, 8, 1], [3, 6, 8, 7], [0, 5, 9, 7], [4, 7, 5, 8]]⟩,
      ⟨2, 2, 0, 0, [[3, 6, 1, 8, 4, 7], [0, 5, 7], [6, 7, 8]]⟩,
      ⟨6, 0, 0, 6,
        [[8, 9, 7, 11, 12, 10], [1, 6, 7, 5, 8], [0, 5, 9, 10, 7], [5, 10, 6, 8, 12],
         [2, 7, 8, 11, 9], [3, 6, 9, 4, 7], [3, 8, 4, 11, 10]]⟩]
  | 7 => [
      ⟨4, 0, 3, 1, [[0, 5, 8, 10, 9, 2, 7], [4, 7, 6, 8], [5, 7, 8, 9], [3, 7, 9, 6, 10], [1, 6, 3, 8]]⟩,
      ⟨3, 2, 0, 1, [[6, 7, 0, 5, 9, 8, 1], [3, 6, 8, 5, 7], [4, 7, 8], [2, 7, 9]]⟩,
      ⟨3, 1, 2, 0, [[6, 7, 2, 9, 5, 8, 1], [3, 6, 8, 7], [0, 5, 7], [4, 7, 9, 8]]⟩,
      ⟨7, 0, 0, 7,
        [[3, 6, 13, 12, 5, 8, 10], [0, 5, 9, 10, 7], [2, 7, 6, 11, 9], [1, 6, 10, 12, 8],
         [3, 7, 9, 6, 8], [7, 8, 9, 13, 11], [4, 7, 5, 10, 11], [4, 8, 11, 12, 9]]⟩]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem ordinaryChecked (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 7) :
    ∀ p ∈ ordinarySeeds k, p.CheckedWith {k} 6 6 S offset := by
  interval_cases k <;> decide +kernel

private theorem ordinaryRoom (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 7) :
    ∀ p ∈ ordinarySeeds k, p.cells + 7 ≤ 16 := by
  interval_cases k <;> decide

set_option maxHeartbeats 0 in
private theorem ordinarySelect (k t x y z : ℕ) (lo : 6 ≤ k) (hi : k ≤ 7)
    (floor : 16 ≤ t) (total : 3*x+4*y+5*z+k=6*t) :
    ∃ p ∈ ordinarySeeds k, p.Usable Good x y z := by
  interval_cases k <;>
    simp only [ordinarySeeds, List.exists_mem_cons_iff, List.not_mem_nil,
      false_and, exists_false, or_false, ClosedTile.Usable, Good] <;> omega

private theorem markedBase {n : ℕ} [NeZero n] (hn : 16 ≤ n) (t k x y z : ℕ)
    (lo : 8 ≤ k) (hi : k ≤ 13) (kt : k ≤ t) (tn : t ≤ n)
    (total : 3*x+4*y+5*z+k=6*t) : Nonempty (boundary.State n t k (parts x y z)) := by
  obtain ⟨r, hr, hx, hy, hz, good⟩ := markedSelect k t x y z lo hi kt total
  obtain ⟨p, sizes, len, vertices, weight⟩ :=
    ClosedTile.read_mark (by decide) (by decide) (markedChecked k lo hi r hr)
  have bt : r.cells ≤ t := by omega
  have rest : 3*(x-r.x)+4*(y-r.y)+5*(z-r.z)=6*(t-r.cells) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
    omega
  have initial := (packSmall hn (t-r.cells) (x-r.x) (y-r.y) (z-r.z) rest good) 0 (by omega)
  have h := boundary.start (t := t) (k := k) (b := r.cells) p rfl
    (by change (r.cells+5)%(r.cells+7)=_; exact Nat.mod_eq_of_lt (by omega))
    (by change (r.cells+6)%(r.cells+7)=_; exact Nat.mod_eq_of_lt (by omega))
    sizes len vertices (short hn) ((markedRoom k lo hi r hr).trans hn) kt bt tn initial
  simpa only [← parts_add, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, Nat.sub_add_cancel hz] using h

/-- Extend the open path at the last edge of the interval, increasing its length together
with the number of columns. -/
private theorem markedState {n : ℕ} [NeZero n] (hn : 16 ≤ n) (t k x y z : ℕ)
    (lo : 8 ≤ k) (kt : k ≤ t) (tn : t ≤ n) (total : 3*x+4*y+5*z+k=6*t) :
    Nonempty (boundary.State n t k (parts x y z)) := by
  induction k using Nat.strong_induction_on generalizing t x y z with
  | h k ih =>
    by_cases small : k ≤ 13
    · exact markedBase hn t k x y z lo small kt tn total
    have grow (d i j l : ℕ) (tile : boundary.Tile d (parts i j l)) (step : 1 ≤ d ∧ d ≤ 6)
        (hx : i ≤ x) (hy : j ≤ y) (hz : l ≤ z) (budget : 3*i+4*j+5*l=5*d) :
        Nonempty (boundary.State n t k (parts x y z)) := by
      obtain ⟨q⟩ := ih (k-d) (by omega) (t-d) (x-i) (y-j) (z-l)
        (by omega) (by omega) (by omega) (by
          rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
          omega)
      have h := q.grow tile (short hn) (by change 7 ≤ t-d; omega) (by omega)
      simpa only [← parts_add, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy,
        Nat.sub_add_cancel hz, Nat.sub_add_cancel (by omega : d ≤ t),
        Nat.sub_add_cancel (by omega : d ≤ k)] using h
    by_cases triangles : 10 ≤ x
    · exact grow 6 10 0 0 grow3 (by decide) triangles (by omega) (by omega) rfl
    by_cases squares : 5 ≤ y
    · exact grow 4 0 5 0 grow4 (by decide) (by omega) squares (by omega) rfl
    exact grow 1 0 0 1 grow5 (by decide) (by omega) (by omega) (by omega) rfl

private theorem realizeOrdinary {n : ℕ} [NeZero n] (hn : 16 ≤ n) (k x y z : ℕ)
    (lo : 6 ≤ k) (hi : k ≤ 7) (total : 3*x+4*y+5*z+k=6*n) :
    Realizes (Circulant n S) (parts x y z + {k}) := by
  obtain ⟨p, hp, hx, hy, hz, good⟩ := ordinarySelect k n x y z lo hi hn total
  have checked := ordinaryChecked k lo hi p hp
  have weight : 3*p.x+4*p.y+5*p.z+k=6*p.cells := by simpa using checked.2.2.2
  have lower : p.cells ≤ n := by omega
  have seed := ClosedTile.packWith (short hn) offset_bound ((ordinaryRoom k lo hi p hp).trans hn) checked
  have remaining : 3*(x-p.x)+4*(y-p.y)+5*(z-p.z)=6*(n-p.cells) := by
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub]
    omega
  have filled := (packSmall hn (n-p.cells) (x-p.x) (y-p.y) (z-p.z) remaining good).add seed (short hn)
  rw [Nat.sub_add_cancel lower, ← add_assoc, ← parts_add, Nat.sub_add_cancel hx,
    Nat.sub_add_cancel hy, Nat.sub_add_cancel hz] at filled
  exact filled.finish (short hn)

private theorem realizeMiddle {n : ℕ} [NeZero n] (hn : 16 ≤ n) (k x y z : ℕ)
    (lo : 6 ≤ k) (hi : k ≤ n) (total : 3*x+4*y+5*z+k=6*n) :
    Realizes (Circulant n S) (parts x y z + {k}) := by
  by_cases small : k ≤ 7
  · exact realizeOrdinary hn k x y z lo small total
  obtain ⟨q⟩ := markedState hn n k x y z (by omega) hi le_rfl total
  rw [← full (o := offset) (short hn)]
  exact q.finish (by omega)

theorem realize {n : ℕ} [NeZero n] (hn : 16 ≤ n) (x y z : ℕ)
    (E : Multiset ℕ) (card : E.card ≤ 1) (bounds : ∀ k ∈ E, 6 ≤ k ∧ k < n)
    (total : (smallList n x y z 0 E).sum=6*n) :
    Realizes (Circulant n (jumps 6)) (smallList n x y z 0 E) := by
  rw [show jumps 6 = S by decide]
  by_cases empty : E = 0
  · subst E
    have weight : 3*x+4*y+5*z=6*n := by simpa [smallList, rep] using total
    have good : Good x y z := by unfold Good; omega
    simpa [smallList, parts, rep] using (packSmall hn n x y z weight good).finish (short hn)
  have cardOne : E.card = 1 := by
    have nc : E.card ≠ 0 := fun h => empty (Multiset.card_eq_zero.mp h)
    omega
  obtain ⟨k, rfl⟩ := Multiset.card_eq_one.mp cardOne
  obtain ⟨kl, kn⟩ := bounds k (by simp)
  have weight : 3*x+4*y+5*z+k=6*n := by simpa [smallList, rep] using total
  simpa [smallList, parts, rep] using realizeMiddle hn k x y z kl kn.le weight

end AlspachWidthSix.Interval.Construction
end



open SimpleGraph AlspachConjecture AlspachWidthSix
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H3_R1.H2]
  intro n ev hn inst w x y z l E width room room7 hl card bounds ok total
  obtain rfl : w = 6 := by omega
  obtain rfl : l = 0 := by omega
  change (AlspachWidthSix.smallList n x y z 0 E).sum = 6 * n at total
  change Realizes (Circulant n (jumps 6)) (AlspachWidthSix.smallList n x y z 0 E)
  exact Interval.Construction.realize hn x y z E card bounds total
