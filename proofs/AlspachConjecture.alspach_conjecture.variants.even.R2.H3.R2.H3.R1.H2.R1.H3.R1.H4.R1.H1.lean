import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H4_R1

-- The same cycle decomposition is proved in the sibling reduction step
-- AlspachConjecture.alspach_conjecture.R1.H3.R1.H3.R1.H2.R1.H3.R1.H4.R1.H1.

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

/- EmbeddedCycles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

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

/- JGraph -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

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

end TwoHams.JGraph

open SimpleGraph
namespace TwoHams.JGraph.Fast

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

end TwoHams.JGraph.Fast
end

/- Ancestor -/
section
namespace TwoHams
abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def smallList (n x y z l : ℕ) (E : Multiset ℕ) := parts x y z + E + rep l n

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

/- JGraphPacking -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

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

theorem fill_available {w pad k x y z : ℕ} {p : ClosedTile}
    (hs : Short n S) 
    (table : p.CheckedWith {k} w pad S o) (lower : p.cells ≤ n)
    (placed : Pack n S o p.cells (parts p.x p.y p.z + {k}))
    (hx : p.x ≤ x) (hy : p.y ≤ y) (hz : p.z ≤ z)
    (total : 3*x+4*y+5*z+k=w*n)
    (fill : ∀ t i j l, 3*i+4*j+5*l = w*t → Pack n S o t (parts i j l)) :
    Realizes (Circulant n S) (parts x y z + {k}) := by
  have eq : 3*p.x+4*p.y+5*p.z+k = w*p.cells := by simpa using table.2.2.2
  have small := fill (n-p.cells) (x-p.x) (y-p.y) (z-p.z) (by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
    omega)
  have both := small.add placed hs
  rw [Nat.sub_add_cancel lower,←add_assoc,←parts_add,Nat.sub_add_cancel hx,
    Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] at both
  exact both.finish hs

theorem fill_middle {w pad k x y z : ℕ} {p : ClosedTile}
    (hs : Short n S) (bound : ∀ d ∈ S, o d+d ≤ pad+1)
    (table : p.CheckedWith {k} w pad S o) (room : p.cells+pad+1 ≤ n)
    (hx : p.x ≤ x) (hy : p.y ≤ y) (hz : p.z ≤ z)
    (total : 3*x+4*y+5*z+k=w*n)
    (fill : ∀ t i j l, 3*i+4*j+5*l = w*t → Pack n S o t (parts i j l)) :
    Realizes (Circulant n S) (parts x y z + {k}) := by
  exact fill_available hs table (by omega) (ClosedTile.packWith hs bound room table)
    hx hy hz total fill

end TwoHams.JGraph
end

/- JGraphWrap -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.JGraph

private def rawBlock (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :
    SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ i ∈ Finset.range t, ∃ d ∈ S, s(x,y) = cell n o i d
  symm.symm x y h := by
    obtain ⟨ne,i,hi,d,hd,eq⟩ := h
    exact ⟨ne.symm,i,hi,d,hd,Sym2.eq_swap.trans eq⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def oriented {n : ℕ} [NeZero n] (o : ℕ → ℕ) (t : ℕ) (x y : Fin n) (d : ℕ) : Prop :=
  x + (d : Fin n) = y ∧ (x - (o d : Fin n)).val < t

private theorem oriented_iff {n : ℕ} [NeZero n] (o : ℕ → ℕ) (t : ℕ) (x y : Fin n) (d : ℕ) :
    oriented o t x y d ↔ ∃ i < t, ((i + o d : ℕ) : Fin n) = x ∧ x + (d : Fin n) = y := by
  constructor
  · rintro ⟨step,lt⟩
    exact ⟨_,lt,by simp,step⟩
  · rintro ⟨i,lt,rfl,step⟩
    refine ⟨step,?_⟩
    simp only [Nat.cast_add,add_sub_cancel_right,Fin.val_natCast]
    exact (Nat.mod_le _ _).trans_lt lt

private theorem adj_iff_oriented {n : ℕ} [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) (x y : Fin n) :
    (x ≠ y ∧ ∃ d ∈ S, oriented o t x y d ∨ oriented o t y x d) ↔
      (rawBlock n S o t).Adj x y := by
  constructor
  · rintro ⟨ne,d,hd,h⟩
    refine ⟨ne,?_⟩
    rcases h with h|h
    · obtain ⟨i,hi,e,s⟩ := (oriented_iff _ _ _ _ _).mp h
      exact ⟨i,Finset.mem_range.mpr hi,d,hd,Sym2.eq_iff.mpr (.inl ⟨e.symm,by rw [e,s]⟩)⟩
    · obtain ⟨i,hi,e,s⟩ := (oriented_iff _ _ _ _ _).mp h
      exact ⟨i,Finset.mem_range.mpr hi,d,hd,Sym2.eq_iff.mpr (.inr ⟨by rw [e,s],e.symm⟩)⟩
  · rintro ⟨ne,i,hi,d,hd,eq⟩
    refine ⟨ne,d,hd,?_⟩
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ((oriented_iff _ _ _ _ _).mpr ⟨i,Finset.mem_range.mp hi,a.symm,a ▸ b.symm⟩)
    · exact Or.inr ((oriented_iff _ _ _ _ _).mpr ⟨i,Finset.mem_range.mp hi,b.symm,b ▸ a.symm⟩)

local instance (o : ℕ → ℕ) (t : ℕ) {n : ℕ} [NeZero n] (x y : Fin n) (d : ℕ) :
    Decidable (oriented o t x y d) := by unfold oriented; infer_instance

local instance (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :
    DecidableRel (rawBlock n S o t).Adj :=
  fun x y => decidable_of_iff _ (adj_iff_oriented S o t x y)

private def blockKeys (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  ((Multiset.range t).bind fun i => S.val.map fun d => Fast.key (cell n o i d)).dedup

def ClosedTile.CheckedMod (p : ClosedTile) (extra : Multiset ℕ) (n : ℕ)
    [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) : Prop :=
  let G := rawBlock n S o p.cells
  let C := Table.cycles G (p.vertices n)
  (Fast.family (G:=G) C).map Fast.key = blockKeys n S o p.cells ∧
    (C.map SimpleGraph.Cycle.length : Multiset ℕ) = parts p.x p.y p.z + extra

instance (p : ClosedTile) (extra : Multiset ℕ) (n : ℕ) [NeZero n] (S : Finset ℕ) (o : ℕ → ℕ) :
    Decidable (p.CheckedMod extra n S o) := by unfold ClosedTile.CheckedMod; infer_instance

theorem ClosedTile.packMod {n : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    {p : ClosedTile} {extra : Multiset ℕ} (hs : Short n S) (h : p.CheckedMod extra n S o) :
    Pack n S o p.cells (parts p.x p.y p.z + extra) := by
  intro a _
  let f : Fin n ↪ Fin n := (Equiv.addLeft (a : Fin n)).toEmbedding
  have shift (i d : ℕ) : f.sym2Map (cell n o i d) = cell n o (a+i) d := by
    change s((a:Fin n)+((i+o d:ℕ):Fin n), (a:Fin n)+(((i+o d:ℕ):Fin n)+(d:Fin n))) = _
    simp only [cell,stepEdge,Nat.cast_add,add_assoc]
  have edge (e) : e ∈ (rawBlock n S o p.cells).edgeSet ↔
      ∃ i < p.cells, ∃ d ∈ S, e = cell n o i d := by
    induction e using Sym2.ind with
    | h x y =>
      change (_ ∧ _) ↔ _
      simp only [Finset.mem_range]
      apply and_iff_right_of_imp
      rintro ⟨i,hi,d,hd,eq⟩
      have he := (circulant_edge_iff hs s(x,y)).mpr ⟨d,hd,_,eq⟩
      exact (Circulant n S).ne_of_adj he
  have eq : (rawBlock n S o p.cells).map f = block n S o a p.cells := by
    apply edgeSet_inj.mp
    ext e
    rw [edgeSet_map,Set.mem_image,mem_block hs]
    simp only [edge]
    constructor
    · rintro ⟨_,⟨i,hi,d,hd,rfl⟩,rfl⟩
      exact ⟨a+i,d,by omega,by omega,hd,shift i d⟩
    · rintro ⟨i,d,lo,hi,hd,rfl⟩
      refine ⟨_,⟨i-a,by omega,d,hd,rfl⟩,?_⟩
      rw [shift,show a+(i-a)=i by omega]
  apply eq ▸ realizes_map f (Table.realizes _ (p.vertices n) _ _ h.2)
  intro u v adj
  obtain ⟨_,i,hi,d,hd,e⟩ := adj
  have hit : Fast.key s(u,v) ∈ blockKeys n S o p.cells := by
    apply Multiset.mem_dedup.mpr
    apply Multiset.mem_bind.mpr
    exact ⟨i, Multiset.mem_range.mpr (Finset.mem_range.mp hi),Multiset.mem_map.mpr ⟨d,hd,congrArg Fast.key e.symm⟩⟩
  have cnt : (blockKeys n S o p.cells).count (Fast.key s(u,v)) = 1 := Multiset.count_eq_one_of_mem (Multiset.nodup_dedup _) hit
  rw [← h.1,Multiset.count_map_eq_count' _ _ Fast.key_inj] at cnt
  simpa only [Fast.count_family, Multiset.filter_coe, Multiset.coe_card] using cnt

end TwoHams.JGraph
end

/- JGraph8 -/
section
open SimpleGraph

namespace TwoHams.JGraph.Width8

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev S : Finset ℕ := {1,2,3,4,5,6,7,8}
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
def o : ℕ → ℕ
  | 1 => 7
  | 2 => 5
  | 3 => 5
  | 4 => 5
  | 6 => 1
  | 8 => 1
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private def tiles : List ClosedTile := [
  ⟨1,0,2,0,
    [[0,5,8,7], [5,9,1,7]]⟩,
  ⟨1,1,0,1,
    [[0,5,7], [7,1,9,5,8]]⟩,
  ⟨2,4,1,0,
    [[0,5,7], [1,6,9], [7,1,8], [6,10,2,8], [5,9,8]]⟩,
  ⟨3,0,1,4,
    [[0,5,9,8,7], [1,8,6,9], [1,6,10,2,7], [5,8,2,9,7], [9,3,11,7,10]]⟩,
  ⟨4,9,0,1,
    [[0,5,7], [1,6,9], [6,10,4,12,8], [7,11,10], [7,1,8], [2,8,10], [2,7,9], [3,8,11], [9,3,10], [5,9,8]]⟩,
  ⟨5,0,0,8,
    [[0,5,9,8,7], [1,8,10,6,9], [5,8,6,1,7], [2,8,3,9,10], [2,7,11,4,9], [7,10,3,11,9], [10,4,12,8,11], [11,5,13,9,12]]⟩,
  ⟨5,12,1,0,
    [[0,5,7], [1,6,8], [5,13,9], [6,10,4,9], [7,11,10], [7,2,8], [1,7,9], [8,12,9], [4,11,12], [5,11,8], [3,9,11], [3,8,10], [2,9,10]]⟩,
  ⟨6,16,0,0,
    [[0,5,7], [1,6,8], [5,13,9], [6,12,9], [3,9,11], [8,2,9], [1,7,9], [9,4,10], [6,14,10], [5,12,8], [7,11,8], [2,7,10], [3,8,10], [10,5,11], [4,11,12], [10,13,12]]⟩,
  ⟨9,24,0,0,
    [[0,5,7], [1,6,9], [7,1,8], [8,2,9], [2,7,10], [9,17,13], [4,10,12], [4,9,11], [3,8,11], [9,3,10], [10,5,11], [5,13,8], [5,12,9], [12,16,13], [8,15,16], [13,15,14], [7,13,11], [6,13,10], [7,15,9], [7,12,14], [6,12,8], [8,14,10], [6,11,14], [11,15,12]]⟩]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
abbrev Good (x y z : ℕ) : Prop :=
  x ≠ 8 ∨ y ≠ 0 ∨ z ≠ 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ p ∈ tiles, p.Checked 8 8 S o := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem peel (x y z : ℕ) (ok : Good x y z) (pos : 0 < x+y+z)
    (eq : (3*x+4*y+5*z)%8=0) : ∃ p ∈ tiles, p.Usable Good x y z := by
  by_cases large : 25 ≤ x
  · refine ⟨tiles[7],by decide,?_⟩
    change 16 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ Good (x-16) (y-0) (z-0)
    unfold Good at *
    omega
  by_cases large : 3 ≤ y
  · refine ⟨tiles[0],by decide,?_⟩
    change 0 ≤ x ∧ 2 ≤ y ∧ 0 ≤ z ∧ Good (x-0) (y-2) (z-0)
    unfold Good at *
    omega
  by_cases large : 9 ≤ z
  · refine ⟨tiles[5],by decide,?_⟩
    change 0 ≤ x ∧ 0 ≤ y ∧ 8 ≤ z ∧ Good (x-0) (y-0) (z-8)
    unfold Good at *
    omega
  have finite : ∀ i : Fin 25, ∀ j : Fin 3, ∀ k : Fin 9, Good i j k →
      0 < i.val+j.val+k.val → (3*i.val+4*j.val+5*k.val)%8=0 →
      ∃ p ∈ tiles, p.Usable Good i j k := by decide +kernel
  exact finite ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨z,by omega⟩ ok pos eq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem wrapped : ∀ q ∈ tiles, 17<q.cells+8+1 → q.CheckedMod 0 17 S o := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem pack345 {n : ℕ} [NeZero n] (hn : 17 ≤ n) (t x y z : ℕ)
    (total : 3*x+4*y+5*z=8*t) (ok : x ≠ 8 ∨ y ≠ 0 ∨ z ≠ 0) : Pack n S o t (parts x y z) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fits : ∀ p ∈ tiles, p.cells+8+1 ≤ 18 := by decide
  apply pack_available hs (by decide) tiles Good checked _ peel t x y z total ok
  intro p hp
  by_cases room : p.cells+8+1 ≤ n
  · simpa using ClosedTile.packWith hs (by decide) room (checked p hp)
  have lim := fits p hp
  obtain rfl : n=17 := by omega
  simpa using ClosedTile.packMod hs (wrapped p hp (by omega))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem closed345 {n : ℕ} [NeZero n] (hn : 17 ≤ n) (x y z : ℕ)
    (total : 3*x+4*y+5*z=8*n) (ok : x ≠ 8 ∨ y ≠ 0 ∨ z ≠ 0) : Realizes (Circulant n (jumps 8)) (parts x y z) := by
  rw [show jumps 8 = S by decide]
  apply (pack345 hn n x y z total ok).finish
  intro d hd
  simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
  omega

end TwoHams.JGraph.Width8
end

/- JGraph8Rows -/
section
namespace TwoHams.JGraph.Width8

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
def baseRows : ℕ → List ClosedTile
  | 6 => [
    
    ⟨2,0,0,2,[[0,5,8,9,1,7],[1,6,10,2,8],[5,7,8,6,9]]⟩,
    ⟨3,6,0,0,[[7,11,3,9,5,8],[0,5,7],[1,7,9],[1,6,8],[2,7,10],[6,10,9],[8,2,9]]⟩,
    ⟨3,1,0,3,[[7,11,3,9,5,8],[0,5,7],[1,7,2,10,9],[1,6,9,2,8],[6,10,7,9,8]]⟩,
    ⟨3,3,1,1,[[7,11,3,9,5,8],[0,5,7],[1,7,2,8,9],[1,6,8],[6,10,2,9],[7,10,9]]⟩,
    ⟨3,0,2,2,[[5,8,9,3,11,7],[0,5,9,1,7],[1,6,9,2,8],[2,7,9,10],[7,10,6,8]]⟩,
    ⟨3,2,3,0,[[7,11,3,9,5,8],[0,5,7],[1,7,2,9],[1,6,8],[6,10,7,9],[8,2,10,9]]⟩,
    ⟨5,0,1,6,[[7,10,6,9,5,8],[1,8,9,11,7],[1,6,8,10,9],[2,9,3,10],[0,5,13,9,7],[3,8,12,4,11],[5,11,8,2,7],[10,4,9,12,11]]⟩,
    ⟨6,14,0,0,[[7,11,12,13,10,8],[1,7,9],[2,7,10],[0,5,7],[3,8,11],[10,5,11],[4,9,11],[5,13,9],[6,12,9],[1,6,8],[9,3,10],[8,2,9],[6,14,10],[5,12,8],[4,10,12]]⟩,
    ⟨3,6,0,0,[[7,11,3,9,5,8],[0,5,7],[1,7,9],[1,6,8],[2,7,10],[6,10,9],[8,2,9]]⟩,
    ⟨3,1,0,3,[[7,11,3,9,5,8],[0,5,7],[1,7,2,10,9],[1,6,9,2,8],[6,10,7,9,8]]⟩,
    ⟨3,3,1,1,[[7,11,3,9,5,8],[0,5,7],[1,7,2,8,9],[1,6,8],[6,10,2,9],[7,10,9]]⟩,
    ⟨3,0,2,2,[[5,8,9,3,11,7],[0,5,9,1,7],[1,6,9,2,8],[2,7,9,10],[7,10,6,8]]⟩,
    ⟨3,2,3,0,[[7,11,3,9,5,8],[0,5,7],[1,7,2,9],[1,6,8],[6,10,7,9],[8,2,10,9]]⟩,
    ⟨5,0,1,6,[[7,10,6,9,5,8],[1,8,9,11,7],[1,6,8,10,9],[2,9,3,10],[0,5,13,9,7],[3,8,12,4,11],[5,11,8,2,7],[10,4,9,12,11]]⟩,
    ⟨6,14,0,0,[[7,11,12,13,10,8],[1,7,9],[2,7,10],[0,5,7],[3,8,11],[10,5,11],[4,9,11],[5,13,9],[6,12,9],[1,6,8],[9,3,10],[8,2,9],[6,14,10],[5,12,8],[4,10,12]]⟩]
  | 7 => [
    ⟨3,4,0,1,[[6,10,7,11,3,9,8],[0,5,7],[5,9,6,1,8],[1,7,9],[7,2,8],[2,9,10]]⟩,
    ⟨3,1,1,2,[[6,10,7,11,3,9,8],[0,5,7],[1,6,9,2,7],[7,9,10,2,8],[5,9,1,8]]⟩,
    ⟨3,3,2,0,[[6,10,7,11,3,9,8],[0,5,7],[1,6,9,7],[2,9,10],[5,9,1,8],[7,2,8]]⟩,
    ⟨3,0,3,1,[[6,10,7,11,3,9,8],[0,5,8,7],[1,8,2,10,9],[1,6,9,7],[5,9,2,7]]⟩,
    ⟨4,0,0,5,[[7,9,6,10,4,12,8],[0,5,8,1,7],[1,6,8,2,9],[5,9,10,2,7],[7,11,8,3,10],[8,10,11,3,9]]⟩,
    ⟨4,7,1,0,[[5,9,6,10,4,12,8],[0,5,7],[1,6,8,9],[2,7,9],[2,8,10],[7,1,8],[3,8,11],[7,11,10],[9,3,10]]⟩,
    ⟨5,11,0,0,[[7,11,10,6,9,12,8],[1,6,8],[2,7,10],[1,7,9],[0,5,7],[3,8,10],[9,4,10],[4,11,12],[8,2,9],[5,11,8],[3,9,11],[5,13,9]]⟩,
    ⟨3,4,0,1,[[6,10,7,11,3,9,8],[0,5,7],[5,9,6,1,8],[1,7,9],[7,2,8],[2,9,10]]⟩,
    ⟨3,1,1,2,[[6,10,7,11,3,9,8],[0,5,7],[1,6,9,2,7],[7,9,10,2,8],[5,9,1,8]]⟩,
    ⟨3,3,2,0,[[6,10,7,11,3,9,8],[0,5,7],[1,6,9,7],[2,9,10],[5,9,1,8],[7,2,8]]⟩,
    ⟨3,0,3,1,[[6,10,7,11,3,9,8],[0,5,8,7],[1,8,2,10,9],[1,6,9,7],[5,9,2,7]]⟩,
    ⟨4,0,0,5,[[7,9,6,10,4,12,8],[0,5,8,1,7],[1,6,8,2,9],[5,9,10,2,7],[7,11,8,3,10],[8,10,11,3,9]]⟩,
    ⟨4,7,1,0,[[5,9,6,10,4,12,8],[0,5,7],[1,6,8,9],[2,7,9],[2,8,10],[7,1,8],[3,8,11],[7,11,10],[9,3,10]]⟩,
    ⟨5,11,0,0,[[7,11,10,6,9,12,8],[1,6,8],[2,7,10],[1,7,9],[0,5,7],[3,8,10],[9,4,10],[4,11,12],[8,2,9],[5,11,8],[3,9,11],[5,13,9]]⟩]
  | 8 => [
    ⟨3,2,0,2,[[5,9,3,11,7,10,6,8],[0,5,7],[1,7,2,8,9],[7,9,6,1,8],[2,9,10]]⟩,
    ⟨3,4,1,0,[[5,9,3,11,7,10,6,8],[0,5,7],[1,8,9],[1,6,9,7],[7,2,8],[2,9,10]]⟩,
    ⟨3,1,2,1,[[5,9,3,11,7,10,6,8],[0,5,7],[7,1,9,8],[1,6,9,2,8],[2,7,9,10]]⟩,
    ⟨3,0,4,0,[[5,8,6,10,9,3,11,7],[0,5,9,7],[1,7,2,9],[1,6,9,8],[7,10,2,8]]⟩,
    ⟨4,8,0,0,[[5,9,7,11,10,4,12,8],[0,5,7],[1,6,9],[2,7,10],[7,1,8],[8,2,9],[3,8,11],[9,3,10],[6,10,8]]⟩,
    ⟨4,0,1,4,[[5,9,6,10,4,12,8,7],[0,5,8,1,7],[1,6,8,2,9],[2,7,9,10],[7,11,8,3,10],[8,10,11,3,9]]⟩,
    ⟨6,0,0,8,[[7,11,12,13,10,9,6,8],[0,5,8,1,7],[5,10,11,3,9],[1,6,10,2,9],[4,9,13,5,12],[5,11,8,9,7],[2,7,10,3,8],[4,11,9,12,10],[8,12,6,14,10]]⟩,
    ⟨7,16,0,0,[[7,15,11,12,13,14,10,8],[0,5,7],[6,13,9],[8,2,9],[9,3,10],[4,9,12],[1,7,9],[5,11,9],[1,6,8],[6,11,14],[2,7,10],[3,8,11],[6,12,10],[5,12,8],[5,10,13],[10,4,11],[7,13,11]]⟩]
  | 9 => [
    ⟨4,0,2,3,[[5,9,6,10,4,12,8,11,7],[0,5,8,1,7],[1,6,8,2,9],[7,2,10,9,8],[3,8,10,11],[7,10,3,9]]⟩,
    ⟨4,1,0,4,[[5,9,6,10,4,12,8,11,7],[0,5,8,1,7],[1,6,8,2,9],[7,2,10,9,8],[7,10,8,3,9],[3,10,11]]⟩,
    ⟨4,1,5,0,[[5,9,6,10,4,12,8,11,7],[0,5,8,7],[1,7,2,9],[1,6,8],[8,2,10,9],[3,8,10,11],[7,10,3,9]]⟩,
    ⟨4,2,3,1,[[5,9,6,10,4,12,8,11,7],[0,5,8,1,7],[1,6,8,9],[2,9,7,10],[9,3,11,10],[3,8,10],[7,2,8]]⟩,
    ⟨4,3,1,2,[[5,9,6,10,4,12,8,11,7],[0,5,8,1,7],[1,6,8,2,9],[2,7,9,10],[3,10,11],[7,10,8],[8,3,9]]⟩,
    ⟨4,5,2,0,[[5,9,6,10,4,12,8,11,7],[0,5,8,7],[1,7,2,9],[1,6,8],[2,8,10],[3,10,11],[8,3,9],[7,10,9]]⟩,
    ⟨4,6,0,1,[[5,9,6,10,4,12,8,11,7],[0,5,8,2,7],[1,6,8],[1,7,9],[2,9,10],[3,10,11],[7,10,8],[8,3,9]]⟩,
    ⟨5,9,1,0,[[5,13,9,6,10,7,11,12,8],[0,5,7],[1,6,8,9],[2,8,10],[10,4,11],[9,3,10],[4,9,12],[5,11,9],[7,1,8],[2,7,9],[3,8,11]]⟩,
    ⟨6,0,1,7,[[6,14,10,7,11,8,12,13,9],[0,5,9,8,7],[1,8,10,2,9],[5,8,6,1,7],[2,7,9,3,8],[9,4,11,3,10],[4,10,5,11,12],[6,12,5,13,10],[10,12,9,11]]⟩,
    ⟨6,13,0,0,[[6,14,10,7,11,8,12,13,9],[0,5,7],[1,6,8],[3,9,11],[11,5,12],[10,4,11],[5,10,13],[7,2,8],[1,7,9],[3,8,10],[5,9,8],[6,12,10],[2,9,10],[4,9,12]]⟩,
    ⟨8,0,0,11,[[8,16,12,11,15,14,10,13,9],[0,5,11,8,7],[5,9,1,6,8],[1,8,2,9,7],[7,11,3,8,10],[5,12,10,2,7],[9,12,13,5,10],[3,10,11,4,9],[6,14,12,4,10],[6,13,14,11,9],[8,14,7,15,12],[6,11,13,7,12]]⟩,
    ⟨9,21,0,0,[[9,17,13,12,16,15,11,14,10],[0,5,7],[1,6,9],[7,1,8],[8,13,16],[7,15,9],[8,2,9],[3,8,10],[5,13,9],[4,9,12],[3,9,11],[2,7,10],[6,13,10],[10,4,11],[5,10,12],[5,11,8],[13,15,14],[8,15,12],[6,14,8],[7,13,11],[11,6,12],[7,12,14]]⟩]
  | 10 => [
    ⟨4,0,3,2,[[5,9,6,10,4,12,8,3,11,7],[0,5,8,1,7],[1,6,8,2,9],[2,7,9,10],[7,10,11,8],[8,10,3,9]]⟩,
    ⟨4,1,1,3,[[5,9,6,10,4,12,8,3,11,7],[0,5,8,1,7],[1,6,8,2,9],[7,2,10,9,8],[7,10,3,9],[8,11,10]]⟩,
    ⟨4,2,4,0,[[5,9,6,10,4,12,8,3,11,7],[0,5,8,7],[1,7,2,9],[1,6,8],[8,2,10,9],[7,10,3,9],[8,11,10]]⟩,
    ⟨4,3,2,1,[[5,9,6,10,4,12,8,3,11,7],[0,5,8,1,7],[1,6,8,9],[2,9,7,10],[7,2,8],[9,3,10],[8,11,10]]⟩,
    ⟨4,4,0,2,[[5,9,6,10,4,12,8,3,11,7],[0,5,8,1,7],[1,6,8,2,9],[2,7,10],[7,9,8],[9,3,10],[8,11,10]]⟩,
    ⟨4,6,1,0,[[5,9,6,10,4,12,8,3,11,7],[0,5,8,7],[1,7,9],[1,6,8],[2,7,10],[9,3,10],[8,2,9],[8,11,10]]⟩,
    ⟨5,0,0,6,[[5,13,9,6,10,7,11,4,12,8],[0,5,9,8,7],[1,8,10,2,9],[1,6,8,2,7],[3,9,4,10,11],[9,11,8,3,10],[5,11,12,9,7]]⟩,
    ⟨5,10,0,0,[[6,10,7,11,5,13,9,4,12,8],[0,5,7],[1,6,9],[7,1,8],[5,9,8],[2,8,10],[10,4,11],[2,7,9],[9,3,10],[9,12,11],[3,8,11]]⟩,
    ⟨8,0,1,10,[[7,15,11,12,16,8,14,10,13,9],[0,5,9,8,7],[1,7,10,6,9],[1,6,14,11,8],[2,8,3,9,10],[2,7,11,4,9],[5,11,3,10,8],[5,13,12,14,7],[9,12,6,13,11],[6,11,10,12,8],[4,10,5,12],[13,7,12,15,14]]⟩,
    ⟨8,18,0,0,[[7,15,11,12,16,8,14,10,13,9],[0,5,7],[1,6,9],[8,2,9],[9,3,10],[4,9,11],[5,12,9],[5,11,13],[6,11,10],[3,8,11],[5,10,8],[7,1,8],[4,10,12],[2,7,10],[7,14,11],[6,12,8],[12,7,13],[6,13,14],[12,15,14]]⟩]
  | 11 => [
    ⟨5,0,1,5,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,9,8,7],[1,6,8,2,9],[5,11,9,10,8],[2,7,9,4,10],[3,9,12,11],[1,8,11,10,7]]⟩,
    ⟨5,0,6,1,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,11,8,7],[1,6,8,9],[2,9,11,10],[3,9,12,11],[7,10,4,9],[1,8,2,7],[5,9,10,8]]⟩,
    ⟨5,1,4,2,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,9,8,7],[1,6,8,2,9],[2,7,9,10],[1,8,10,7],[3,9,12,11],[10,4,9,11],[5,11,8]]⟩,
    ⟨5,2,2,3,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,9,12,11],[10,4,9,11],[5,11,8]]⟩,
    ⟨5,3,0,4,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,9,4,10,11],[5,11,8],[9,12,11]]⟩,
    ⟨5,3,5,0,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,8,7],[1,7,2,9],[1,6,8],[8,2,10,9],[3,9,11],[5,11,12,9],[7,10,4,9],[8,11,10]]⟩,
    ⟨5,4,3,1,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,9,8,7],[1,7,2,9],[1,6,8],[2,8,10],[9,3,11,10],[5,11,8],[7,10,4,9],[9,12,11]]⟩,
    ⟨5,5,1,2,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,9,8,7],[1,7,2,9],[1,6,8],[3,9,4,10,11],[5,11,8],[2,8,10],[7,10,9],[9,12,11]]⟩,
    ⟨5,7,2,0,[[5,13,9,6,10,3,8,12,4,11,7],[0,5,8,7],[1,7,9],[1,6,8],[5,11,12,9],[9,4,10],[3,9,11],[8,2,9],[2,7,10],[8,11,10]]⟩,
    ⟨5,8,0,1,[[5,13,9,3,10,6,8,12,4,11,7],[7,1,8],[1,6,9],[0,5,11,10,7],[9,4,10],[2,8,10],[5,9,8],[3,8,11],[2,7,9],[9,12,11]]⟩,
    ⟨6,11,1,0,[[6,14,10,7,11,5,13,9,4,12,8],[7,1,8],[0,5,7],[2,7,9],[5,9,8],[2,8,10],[1,6,9],[9,3,10],[3,8,11],[10,4,11],[9,12,11],[5,10,13,12],[6,12,10]]⟩,
    ⟨7,0,0,9,[[5,13,9,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[6,11,12,4,10],[5,11,7,10,8],[3,8,11,4,9],[5,10,13,6,12],[7,13,14,11,9],[3,10,12,13,11]]⟩,
    ⟨7,15,0,0,[[5,11,15,7,13,9,6,14,10,12,8],[5,10,9],[0,5,7],[3,9,11],[11,6,12],[5,12,13],[4,9,12],[1,7,9],[8,2,9],[1,6,8],[3,8,10],[2,7,10],[10,4,11],[6,13,10],[7,11,8],[11,14,13]]⟩,
    ⟨10,23,0,0,[[8,12,16,9,17,13,15,11,14,18,10],[0,5,7],[1,7,9],[1,6,8],[11,6,12],[4,9,11],[10,5,11],[7,13,11],[3,8,11],[2,7,10],[8,2,9],[9,3,10],[6,13,9],[5,13,8],[14,9,15],[4,10,12],[6,14,10],[5,12,9],[7,12,15],[8,15,16],[10,16,13],[12,14,13],[7,14,8],[14,17,16]]⟩]
  | 12 => [
    ⟨7,0,1,8,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,11,9,3,8],[6,12,9,7,10],[8,11,12,5,10],[4,11,6,13,10],[7,13,14,11],[3,10,12,13,11]]⟩,
    ⟨7,0,6,4,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,11,9,3,8],[6,11,3,10],[7,10,12,9],[8,11,4,10],[5,10,13,12],[11,13,6,12],[7,13,14,11]]⟩,
    ⟨7,0,11,0,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,8,7],[1,7,2,9],[1,6,9,8],[2,8,3,10],[5,11,7,9],[3,9,12,11],[6,12,5,10],[7,13,12,10],[9,11,8,10],[4,11,13,10],[6,11,14,13]]⟩,
    ⟨7,1,4,5,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,11,9,3,8],[6,12,11,7,10],[3,10,8,11],[4,11,13,10],[5,10,12],[6,11,14,13],[7,13,12,9]]⟩,
    ⟨7,1,9,1,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,9],[1,6,10,8],[2,8,3,10],[5,12,11,8],[6,13,10,9],[4,11,5,10],[9,12,6,11],[7,11,3,9],[7,13,12,10],[11,14,13]]⟩,
    ⟨7,2,2,6,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,11,9,3,8],[6,12,11,7,10],[3,10,8,11],[4,11,6,13,10],[5,10,12],[7,13,12,9],[11,14,13]]⟩,
    ⟨7,2,7,2,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,10,8],[5,11,3,8],[2,9,11,8],[6,13,7,9],[3,10,12,9],[7,11,4,10],[5,10,13,12],[11,6,12],[11,14,13]]⟩,
    ⟨7,3,0,7,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,11,3,10,8],[5,10,12],[6,11,9,7,10],[3,8,11,12,9],[7,13,10,4,11],[12,6,13],[11,14,13]]⟩,
    ⟨7,3,5,3,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,11,3,8],[6,13,7,10],[3,10,12,9],[7,11,9],[8,11,4,10],[5,10,13,12],[11,6,12],[11,14,13]]⟩,
    ⟨7,4,3,4,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,11,9,3,8],[6,11,3,10],[7,11,12,9],[12,6,13],[5,10,12],[8,11,4,10],[7,13,10],[11,14,13]]⟩,
    ⟨7,4,8,0,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,8,7],[1,7,2,9],[1,6,9,8],[2,8,3,10],[5,11,7,9],[3,9,11],[6,12,9,10],[7,13,10],[5,10,12],[8,11,4,10],[6,11,14,13],[11,13,12]]⟩,
    ⟨7,5,1,5,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,11,6,10,8],[3,8,11,4,10],[5,10,12],[3,9,12,11],[12,6,13],[7,11,9],[7,13,10],[11,14,13]]⟩,
    ⟨7,5,6,1,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,9],[1,6,10,8],[2,8,3,10],[5,12,11,8],[6,11,7,9],[9,12,10],[3,9,11],[4,11,5,10],[7,13,10],[12,6,13],[11,14,13]]⟩,
    ⟨7,6,4,2,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,10,8],[5,11,8],[2,9,3,8],[6,11,12,9],[7,11,9],[12,6,13],[7,13,10],[3,10,4,11],[5,10,12],[11,14,13]]⟩,
    ⟨7,7,2,3,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,10,8],[6,11,4,10],[12,6,13],[3,8,11],[3,10,12,9],[7,11,9],[11,5,12],[7,13,10],[11,14,13]]⟩,
    ⟨7,8,0,4,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,8,2,9,7],[3,8,11,4,10],[5,10,8],[1,6,9],[6,11,7,2,10],[3,9,11],[7,13,10],[11,5,12],[11,14,13],[12,6,13],[9,12,10]]⟩,
    ⟨7,8,5,0,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,8,7],[1,7,2,9],[1,6,9,8],[2,8,10],[6,11,4,10],[7,11,9],[3,8,11],[3,10,12,9],[5,10,9],[7,13,10],[11,5,12],[12,6,13],[11,14,13]]⟩,
    ⟨7,9,3,1,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[1,8,2,7],[7,11,4,10],[2,9,10],[5,11,8],[1,6,9],[7,13,12,9],[3,9,11],[3,8,10],[5,10,12],[6,13,10],[11,6,12],[11,14,13]]⟩,
    ⟨7,10,1,2,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,9,8,7],[5,11,7,1,8],[3,8,11],[2,8,10],[6,11,4,10],[1,6,9],[5,10,12],[9,3,10],[2,7,9],[7,13,10],[11,14,13],[9,12,11],[12,6,13]]⟩,
    ⟨7,12,2,0,[[5,13,9,4,12,8,6,14,10,11,15,7],[0,5,11,7],[7,1,8],[6,11,4,10],[9,3,10],[1,6,9],[2,8,10],[2,7,9],[3,8,11],[5,9,8],[5,10,12],[9,12,11],[12,6,13],[7,13,10],[11,14,13]]⟩,
    ⟨7,13,0,1,[[5,8,12,6,9,13,14,10,4,11,15,7],[0,5,12,13,7],[6,13,10],[5,11,13],[1,7,9],[1,6,8],[5,10,9],[8,2,9],[2,7,10],[6,11,14],[7,11,8],[3,8,10],[3,9,11],[10,12,11],[4,9,12]]⟩,
    ⟨8,16,1,0,[[5,9,13,6,10,14,8,16,12,11,15,7],[5,10,8],[0,5,12,7],[3,8,11],[7,1,8],[1,6,9],[8,2,9],[4,9,12],[2,7,10],[9,3,10],[10,4,11],[7,11,9],[5,11,13],[6,12,8],[10,13,12],[13,7,14],[6,11,14],[12,15,14]]⟩,
    ⟨9,0,0,12,[[7,10,14,6,11,15,9,17,13,12,16,8],[0,5,8,1,7],[1,6,8,2,9],[5,9,10,2,7],[8,3,10,6,9],[7,13,11,3,9],[8,12,4,9,11],[7,15,12,10,11],[4,11,12,5,10],[5,11,14,8,13],[8,15,16,13,10],[9,13,14,7,12],[6,13,15,14,12]]⟩,
    ⟨9,20,0,0,[[7,15,11,14,10,6,9,17,13,12,16,8],[9,3,10],[0,5,7],[6,11,13],[1,6,8],[7,12,11],[4,9,11],[3,8,11],[10,5,11],[1,7,9],[8,2,9],[2,7,10],[5,12,8],[4,10,12],[8,13,10],[5,13,9],[6,12,14],[13,7,14],[14,8,15],[9,15,12],[13,16,15]]⟩,
    ⟨12,28,0,0,[[10,12,20,16,13,17,9,14,18,19,15,11],[0,5,7],[1,6,9],[7,1,8],[2,7,10],[8,2,9],[3,8,10],[3,9,11],[9,4,10],[4,11,12],[6,11,13],[5,12,9],[5,11,8],[5,10,13],[6,12,8],[6,14,10],[12,18,16],[7,14,11],[7,13,9],[8,13,15],[7,12,15],[12,14,13],[10,15,18],[17,11,18],[14,17,15],[16,10,17],[8,14,16],[15,9,16],[11,16,19]]⟩]
  | 13 => [
    ⟨7,0,2,7,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[10,12,13,5,11],[6,10,3,8],[7,13,11,4,9],[7,11,12,5,10],[9,12,6,11],[8,11,14,13,10]]⟩,
    ⟨7,0,7,3,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,9,2,8],[5,10,12,13],[6,10,3,8],[4,9,12,11],[5,12,6,11],[7,13,11,9],[7,11,8,10],[10,13,14,11]]⟩,
    ⟨7,1,0,8,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[6,10,8,2,9],[7,11,8,3,10],[10,12,13,5,11],[4,9,12,6,11],[11,13,10,5,12],[7,13,14,11,9]]⟩,
    ⟨7,1,5,4,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[6,10,8,2,9],[7,11,8,3,10],[5,10,12,13],[4,9,12,11],[5,12,6,11],[7,13,11,9],[10,13,14,11]]⟩,
    ⟨7,1,10,0,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,7],[7,1,9,8],[1,6,8],[2,8,3,10],[2,7,10,9],[11,5,13,12],[6,11,4,9],[6,12,5,10],[7,13,14,11],[8,11,13,10],[10,12,9,11]]⟩,
    ⟨7,2,3,5,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[6,10,8,2,9],[7,11,8,3,10],[5,11,6,12,13],[7,13,11,9],[4,9,12,11],[5,10,12],[10,13,14,11]]⟩,
    ⟨7,2,8,1,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,9],[1,6,8],[2,8,3,10],[11,5,13,12],[6,10,7,9],[7,13,14,11],[5,10,12],[9,12,6,11],[9,4,11,10],[8,11,13,10]]⟩,
    ⟨7,3,1,6,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[6,10,8,2,9],[7,11,8,3,10],[9,12,13,5,11],[7,13,11,4,9],[5,10,12],[11,6,12],[10,13,14,11]]⟩,
    ⟨7,3,6,2,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[2,9,11,8],[3,8,10],[11,5,13,12],[6,11,4,9],[7,10,12,9],[6,12,5,10],[10,13,11],[7,13,14,11]]⟩,
    ⟨7,4,4,3,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[6,10,8,2,9],[3,8,11,10],[11,5,13,12],[7,11,4,9],[7,13,10],[5,10,12],[9,12,6,11],[11,14,13]]⟩,
    ⟨7,5,2,4,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[6,10,8,2,9],[7,11,8,3,10],[10,13,5,11],[4,9,11],[5,10,12],[11,6,12],[7,13,12,9],[11,14,13]]⟩,
    ⟨7,5,7,0,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,7],[7,1,9,8],[1,6,8],[2,8,3,10],[2,7,10,9],[11,5,13,12],[6,12,9],[4,9,11],[5,10,12],[10,13,14,11],[7,13,11],[6,11,8,10]]⟩,
    ⟨7,6,0,5,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[6,10,8,2,9],[7,11,8,3,10],[5,12,13],[7,13,10,12,9],[4,9,11],[10,5,11],[11,6,12],[11,14,13]]⟩,
    ⟨7,6,5,1,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,9],[1,6,8],[2,8,3,10],[11,5,13,12],[6,11,7,9],[4,9,11],[6,12,10],[9,12,5,10],[8,11,10],[7,13,10],[11,14,13]]⟩,
    ⟨7,7,3,2,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[2,9,11,8],[3,8,10],[11,5,13,12],[6,12,9],[5,10,12],[7,11,4,9],[7,13,10],[6,11,10],[11,14,13]]⟩,
    ⟨7,8,1,3,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,7,2,10,9],[1,6,8],[2,9,4,11,8],[3,8,10],[11,6,12],[6,10,12,9],[7,11,9],[5,12,13],[10,5,11],[7,13,10],[11,14,13]]⟩,
    ⟨7,9,4,0,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,7],[7,1,9,8],[1,6,8],[2,7,11,8],[3,8,10],[6,11,12,9],[4,9,11],[2,9,10],[6,12,10],[5,12,13],[10,5,11],[7,13,10],[11,14,13]]⟩,
    ⟨7,10,2,1,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,9,8,7],[1,8,2,7],[7,11,4,9],[3,8,10],[1,6,9],[6,11,8],[2,9,10],[6,12,10],[9,12,11],[5,12,13],[10,5,11],[7,13,10],[11,14,13]]⟩,
    ⟨7,11,0,2,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,11,8,7],[8,2,9],[1,6,8],[1,7,9],[2,7,11,12,10],[3,8,10],[5,10,9],[4,9,11],[6,12,9],[6,11,10],[5,12,13],[7,13,10],[11,14,13]]⟩,
    ⟨7,13,1,0,[[5,8,12,4,10,14,6,13,9,3,11,15,7],[0,5,13,7],[1,6,8],[1,7,9],[2,7,10],[7,11,8],[8,2,9],[3,8,10],[4,9,11],[6,12,9],[5,10,9],[6,11,10],[11,5,12],[10,13,12],[11,14,13]]⟩,
    ⟨8,17,0,0,[[5,11,15,7,13,9,6,14,10,4,12,16,8],[0,5,7],[5,12,9],[1,7,9],[8,2,9],[4,9,11],[9,3,10],[1,6,8],[2,7,10],[5,10,13],[6,11,10],[8,12,10],[3,8,11],[12,6,13],[11,14,13],[7,12,11],[7,14,8],[12,15,14]]⟩,
    ⟨9,0,1,11,[[5,13,17,9,12,16,15,11,14,10,6,8,7],[0,5,8,1,7],[1,6,14,8,9],[2,8,3,9,10],[5,10,7,2,9],[3,10,8,12,11],[10,4,12,5,11],[6,12,13,7,9],[8,13,9,4,11],[7,12,10,13,11],[13,16,8,15,14],[9,15,13,6,11],[7,14,12,15]]⟩,
    ⟨11,0,0,15,[[7,15,19,11,14,18,17,13,16,12,10,9,8],[0,5,8,1,7],[1,6,8,2,9],[7,11,3,8,10],[5,13,10,2,7],[5,11,10,6,9],[3,10,4,11,9],[8,14,10,5,12],[4,9,13,11,12],[6,12,7,13,14],[7,14,12,15,9],[8,15,13,6,11],[9,16,8,13,12],[14,9,17,16,15],[11,17,10,18,15],[14,17,15,10,16]]⟩,
    ⟨11,25,0,0,[[7,15,19,11,8,12,16,10,13,17,18,14,9],[0,5,7],[7,1,8],[2,7,10],[8,2,9],[1,6,9],[9,4,10],[3,9,11],[3,8,10],[11,17,15],[7,14,11],[4,11,12],[6,11,13],[10,5,11],[5,13,8],[5,12,9],[6,12,10],[6,14,8],[12,7,13],[8,15,16],[13,16,14],[9,16,17],[10,17,14],[9,15,13],[10,15,18],[12,15,14]]⟩]
  | 14 => [
    ⟨8,0,0,10,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[5,10,6,1,8],[2,7,9,10,8],[3,10,11,4,9],[6,12,9,11,8],[7,14,8,12,11],[13,7,12,15,14],[5,12,10,13,11],[12,14,11,6,13]]⟩,
    ⟨8,0,5,6,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[5,10,6,1,8],[2,7,9,10,8],[3,10,11,4,9],[6,12,9,11,8],[7,14,12,11],[6,11,14,13],[8,14,15,12],[10,13,7,12],[5,12,13,11]]⟩,
    ⟨8,0,10,2,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,10,8],[2,7,11,8],[5,11,6,8],[7,12,10,9],[4,9,12,11],[5,10,13,12],[6,13,14,12],[8,14,15,12],[3,10,11,9],[11,14,7,13]]⟩,
    ⟨8,1,3,7,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,4,9],[5,12,9,11,8],[6,12,11,5,10],[7,14,13,6,11],[8,14,15,12],[10,13,7,12],[12,14,11,13]]⟩,
    ⟨8,1,8,3,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,9],[4,9,12,11],[5,10,12,8],[5,12,14,11],[6,11,13,10],[6,13,7,12],[7,14,8,11],[12,15,14,13]]⟩,
    ⟨8,2,1,8,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,4,9],[5,12,9,11,8],[6,12,11,5,10],[7,14,13,6,11],[8,14,11,13,12],[10,13,7,12],[12,15,14]]⟩,
    ⟨8,2,6,4,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,4,9],[5,12,11,8],[6,11,5,10],[7,12,9,11],[8,14,13,12],[10,13,6,12],[11,14,7,13],[12,15,14]]⟩,
    ⟨8,2,11,0,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,8,7],[1,7,2,9],[1,6,8],[5,11,8,9],[2,8,10],[6,12,9,10],[7,11,4,9],[8,14,15,12],[3,10,11,9],[11,14,7,13],[11,6,13,12],[7,12,5,10],[10,13,14,12]]⟩,
    ⟨8,3,4,5,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,4,9],[5,12,9,11,8],[6,11,5,10],[7,13,12,11],[8,14,7,12],[10,13,6,12],[11,14,13],[12,15,14]]⟩,
    ⟨8,3,9,1,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,2,9],[1,6,8],[5,10,2,8],[6,12,9,10],[7,10,3,9],[4,9,11],[7,13,10,11],[8,12,11],[6,11,14,13],[5,12,13,11],[7,12,15,14],[8,14,12,10]]⟩,
    ⟨8,4,2,6,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,4,9],[5,12,9,11,8],[6,12,11,5,10],[7,13,6,11],[8,14,7,12],[10,13,12],[11,14,13],[12,15,14]]⟩,
    ⟨8,4,7,2,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,11,8],[5,11,10,8],[4,9,11],[6,12,5,10],[3,10,12,9],[7,13,10,9],[8,14,11,12],[6,11,13],[12,7,14,13],[12,15,14]]⟩,
    ⟨8,5,0,7,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,4,9],[5,12,9,11,8],[6,12,11,5,10],[7,12,15,14,11],[6,11,13],[8,14,12],[13,7,14],[10,13,12]]⟩,
    ⟨8,5,5,3,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,9],[4,9,12,11],[5,11,8],[6,12,5,10],[7,13,6,11],[8,14,7,12],[10,13,12],[11,14,13],[12,15,14]]⟩,
    ⟨8,6,3,4,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,4,9],[5,11,8],[5,10,12],[6,11,13,10],[7,12,9,11],[12,6,13],[13,7,14],[8,14,15,12],[11,14,12]]⟩,
    ⟨8,6,8,0,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,8,7],[1,7,2,9],[1,6,8],[5,11,8,9],[2,8,10],[6,12,9,10],[7,10,3,9],[4,9,11],[7,13,10,11],[5,10,12],[8,14,11,12],[6,11,13],[12,7,14,13],[12,15,14]]⟩,
    ⟨8,7,1,5,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,11,4,9],[5,11,8],[6,12,7,13,10],[5,10,12],[9,12,11],[6,11,13],[7,14,11],[12,15,14,13],[8,14,12]]⟩,
    ⟨8,7,6,1,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,2,9],[1,6,8],[5,10,2,8],[6,12,9,10],[7,10,3,9],[4,9,11],[7,13,10,11],[8,12,10],[7,12,15,14],[11,5,12],[12,14,13],[6,11,13],[8,14,11]]⟩,
    ⟨8,8,4,2,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,11,8],[5,11,10,8],[4,9,11],[6,12,5,10],[9,3,10],[7,12,9],[6,11,13],[13,7,14],[10,13,12],[11,14,15,12],[8,14,12]]⟩,
    ⟨8,9,2,3,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[3,10,12,9],[4,9,11],[6,11,5,10],[5,12,8],[12,6,13],[7,12,11],[13,7,14],[8,14,11],[10,13,11],[12,15,14]]⟩,
    ⟨8,10,0,4,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,10,2,9],[1,6,8],[2,7,9,10,8],[6,12,9,3,10],[4,9,11],[5,12,8],[10,5,11],[6,11,13],[10,13,12],[13,7,14],[7,12,11],[8,14,11],[12,15,14]]⟩,
    ⟨8,10,5,0,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,8,7],[1,7,2,9],[1,6,8],[5,11,8,9],[2,8,10],[6,13,7,10],[4,9,11],[7,12,9],[9,3,10],[5,10,12],[11,6,12],[10,13,11],[7,14,11],[12,15,14,13],[8,14,12]]⟩,
    ⟨8,11,3,1,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,7,2,9],[1,6,8],[5,10,2,8],[6,11,7,10],[9,3,10],[4,9,11],[8,14,11],[10,13,11],[13,7,14],[11,5,12],[12,6,13],[7,12,9],[8,12,10],[12,15,14]]⟩,
    ⟨8,12,1,2,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,8,7],[1,6,10,2,9],[1,8,2,7],[5,10,8],[9,3,10],[4,9,11],[6,11,13],[6,12,8],[7,12,9],[11,5,12],[10,13,12],[7,11,10],[13,7,14],[8,14,11],[12,15,14]]⟩,
    ⟨8,14,2,0,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,8,7],[1,7,9],[8,2,9],[1,6,12,8],[2,7,10],[6,10,8],[9,3,10],[4,9,11],[10,5,11],[5,12,9],[10,13,12],[7,12,11],[6,11,13],[8,14,11],[13,7,14],[12,15,14]]⟩,
    ⟨8,15,0,1,[[5,13,9,6,14,10,4,12,16,8,3,11,15,7],[0,5,9,1,7],[9,3,10],[1,6,8],[2,7,9],[4,9,11],[2,8,10],[6,13,10],[11,6,12],[8,12,9],[5,10,12],[5,11,8],[7,11,10],[11,14,13],[12,7,13],[7,14,8],[12,15,14]]⟩,
    ⟨9,18,1,0,[[5,13,17,9,4,10,14,6,12,16,15,11,8,7],[0,5,11,7],[1,7,9],[1,6,8],[5,12,8],[8,13,16],[3,9,11],[2,7,10],[8,2,9],[3,8,10],[5,10,9],[6,11,10],[6,13,9],[4,11,12],[10,13,12],[9,15,12],[11,14,13],[7,13,15],[7,12,14],[14,8,15]]⟩,
    ⟨10,22,0,0,[[5,12,16,17,13,9,15,11,7,10,18,14,6,8],[0,5,7],[7,1,8],[1,6,9],[2,7,9],[2,8,10],[10,16,14],[5,10,13],[6,12,10],[10,4,11],[9,3,10],[3,8,11],[5,11,9],[4,9,12],[6,11,13],[8,13,12],[9,14,17],[8,16,9],[11,14,12],[13,7,14],[7,12,15],[14,8,15],[13,16,15]]⟩,
    ⟨11,0,1,14,[[7,15,19,11,14,18,17,13,16,12,10,9,6,8],[0,5,8,1,7],[5,10,6,1,9],[8,2,10,7,9],[2,7,11,3,9],[3,8,12,11,10],[4,10,13,9,12],[4,9,17,15,11],[5,13,12,14,7],[5,12,6,13,11],[13,7,12,15,14],[8,11,9,14,10],[6,11,17,16,14],[8,15,10,17,14],[8,13,15,9,16],[15,18,10,16]]⟩,
    ⟨13,30,0,0,[[8,12,16,20,19,15,10,18,14,11,13,21,17,9],[0,5,7],[7,1,8],[1,6,9],[2,8,10],[3,8,11],[2,7,9],[9,3,10],[10,4,11],[4,9,12],[5,11,9],[5,10,12],[5,13,8],[6,13,10],[6,14,8],[11,6,12],[7,15,11],[12,7,13],[7,14,10],[8,15,16],[9,14,16],[9,15,13],[12,17,20],[13,17,14],[12,15,14],[11,17,19],[16,10,17],[18,12,19],[13,19,16],[15,18,17],[11,16,18]]⟩]
  | _ => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem base_checked (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 14) :
    ∀ r∈baseRows k, r.CheckedWith {k} 8 8 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrap17 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 14) :
    ∀ r∈baseRows k, 17 < r.cells+9 → r.cells ≤ 17 → r.CheckedMod {k} 17 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrap18 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 14) :
    ∀ r∈baseRows k, 18 < r.cells+9 → r.cells ≤ 18 → r.CheckedMod {k} 18 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrap19 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 14) :
    ∀ r∈baseRows k, 19 < r.cells+9 → r.cells ≤ 19 → r.CheckedMod {k} 19 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrap20 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 14) :
    ∀ r∈baseRows k, 20 < r.cells+9 → r.cells ≤ 20 → r.CheckedMod {k} 20 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem wrap21 (k : ℕ) (lo : 6 ≤ k) (hi : k ≤ 14) :
    ∀ r∈baseRows k, 21 < r.cells+9 → r.cells ≤ 21 → r.CheckedMod {k} 21 S o := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem base_pack {n k : ℕ} [NeZero n] (hn : 17 ≤ n) (lo : 6 ≤ k) (hi : k ≤ 14)
    (r : ClosedTile) (hr : r∈baseRows k) (lower : r.cells ≤ n) :
    Pack n S o r.cells (parts r.x r.y r.z+{k}) := by
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  by_cases room : r.cells+9 ≤ n
  · exact ClosedTile.packWith hs (by decide) room (base_checked k lo hi r hr)
  have all : ∀ p∈baseRows k, p.cells+9 ≤ 22 := by interval_cases k <;> decide
  have lim := all r hr
  have upper : n < 22 := by omega
  apply ClosedTile.packMod hs
  interval_cases n
  · exact wrap17 k lo hi r hr (by omega) lower
  · exact wrap18 k lo hi r hr (by omega) lower
  · exact wrap19 k lo hi r hr (by omega) lower
  · exact wrap20 k lo hi r hr (by omega) lower
  · exact wrap21 k lo hi r hr (by omega) lower

end TwoHams.JGraph.Width8
end

/- JGraphMiddle -/
section
namespace TwoHams.JGraph

def ClosedTile.Fits (p : ClosedTile) (x y z : ℕ) :=
  p.x ≤ x ∧ p.y ≤ y ∧ p.z ≤ z

instance (p : ClosedTile) (x y z : ℕ) : Decidable (p.Fits x y z) := by
  unfold ClosedTile.Fits; infer_instance

theorem choose_middle {w k X Y Z : ℕ} (B : List ClosedTile)
    (bounds : ∀ n x y z : ℕ, 3*x+4*y+5*z+k=w*n →
      (n<k+5 ∨ (x<w ∧ y<w ∧ z<w)) → x<X ∧ y<Y ∧ z<Z)
    (finite : ∀ i : Fin X, ∀ j : Fin Y, ∀ l : Fin Z,
      let s := 3*i.val+4*j.val+5*l.val+k
      w*k ≤ s → s%w=0 → ∃ p ∈ B, p.Fits i j l)
    (n x y z : ℕ) (kn : k≤n) (total : 3*x+4*y+5*z+k=w*n) :
    ∃ p ∈ B, p.Fits x y z := by
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_cases base : n<k+5 ∨ (x<w ∧ y<w ∧ z<w)
    · obtain ⟨hx,hy,hz⟩ := bounds n x y z total base
      exact finite ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ (by
        change w*k ≤ 3*x+4*y+5*z+k; rw [total]; exact Nat.mul_le_mul_left w kn)
        (by change (3*x+4*y+5*z+k)%w=0; simp [total])
    by_cases hx : w ≤ x
    · obtain ⟨p,hp,px,py,pz⟩ := ih (n-3) (by omega) (x-w) y z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 3]; omega)
      exact ⟨p,hp,by omega,py,pz⟩
    by_cases hy : w ≤ y
    · obtain ⟨p,hp,px,py,pz⟩ := ih (n-4) (by omega) x (y-w) z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 4]; omega)
      exact ⟨p,hp,px,by omega,pz⟩
    obtain ⟨p,hp,px,py,pz⟩ := ih (n-5) (by omega) x y (z-w) (by omega) (by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 5]; omega)
    exact ⟨p,hp,px,py,by omega⟩

end TwoHams.JGraph
end

/- JGraphMiddleSelect -/
section
namespace TwoHams.JGraph

theorem choose_with_span {w k floor U : ℕ} (B : List ClosedTile)
    (P : ℕ → ℕ → ℕ → Prop)
    (extend : ∀ a b c, P a b c →
      P (a+2*w) b c ∧ P a (b+2*w) c ∧ P a b (c+2*w))
    (bounds : ∀ n x y z, 3*x+4*y+5*z+k=w*n →
      (n<floor+10 ∨ (x<2*w ∧ y<2*w ∧ z<2*w)) → n ≤ U)
    (finite : ∀ j : Fin (U+1-floor),
      let n := floor+j.val
      ∀ x : Fin ((w*n-k)/3+1), ∀ y : Fin ((w*n-k-3*x.val)/4+1),
      let d := w*n-k-3*x.val-4*y.val
      d%5=0 → ∃ p∈B, p.Usable P x y (d/5))
    (n x y z : ℕ) (kn : floor ≤ n) (wt : 3*x+4*y+5*z+k=w*n) :
    ∃ p∈B, p.Usable P x y z := by
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    by_cases small : n<floor+10 ∨ (x<2*w ∧ y<2*w ∧ z<2*w)
    · have top := bounds n x y z wt small
      let j : Fin (U+1-floor) := ⟨n-floor,by omega⟩
      have eq : floor+j.val=n := by dsimp [j]; omega
      have pick := finite j
      dsimp only at pick
      rw [eq] at pick
      have sx : x < (w*n-k)/3+1 := by omega
      have sy : y < (w*n-k-3*x)/4+1 := by omega
      have rem : w*n-k-3*x-4*y=5*z := by omega
      have get := pick ⟨x,sx⟩ ⟨y,sy⟩
      dsimp only at get
      rw [rem] at get
      simpa using get (by omega)
    by_cases big : 2*w ≤ x
    · obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-6) (by omega) (x-2*w) y z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 6]; omega)
      exact ⟨p,hp,by omega,hy,hz,by
        simpa only [show x-2*w-p.x+2*w=x-p.x by omega] using (extend _ _ _ hP).1⟩
    by_cases big : 2*w ≤ y
    · obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-8) (by omega) x (y-2*w) z (by omega) (by
        rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 8]; omega)
      exact ⟨p,hp,hx,by omega,hz,by
        simpa only [show y-2*w-p.y+2*w=y-p.y by omega] using (extend _ _ _ hP).2.1⟩
    obtain ⟨p,hp,hx,hy,hz,hP⟩ := ih (n-10) (by omega) x y (z-2*w) (by omega) (by
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm w 10]; omega)
    exact ⟨p,hp,hx,hy,by omega,by
      simpa only [show z-2*w-p.z+2*w=z-p.z by omega] using (extend _ _ _ hP).2.2⟩

theorem fill_remainder {n x y z k : ℕ} [NeZero n] {S : Finset ℕ} {o : ℕ → ℕ}
    {p : ClosedTile} (hs : Short n S) (lower : p.cells ≤ n)
    (row : Pack n S o p.cells (parts p.x p.y p.z+{k}))
    (hx : p.x ≤ x) (hy : p.y ≤ y) (hz : p.z ≤ z)
    (rest : Pack n S o (n-p.cells) (parts (x-p.x) (y-p.y) (z-p.z))) :
    Realizes (Circulant n S) (parts x y z+{k}) := by
  have both := rest.add row hs
  rw [Nat.sub_add_cancel lower,←add_assoc,←parts_add,Nat.sub_add_cancel hx,
    Nat.sub_add_cancel hy,Nat.sub_add_cancel hz] at both
  exact both.finish hs

end TwoHams.JGraph
end

/- JGraph8Middle -/
section
namespace TwoHams.JGraph.Width8

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem choose_base {k t x y z : ℕ} (lo : 6 ≤ k) (hi : k ≤ 14) (kt : k ≤ t)
    (small : k ≤ 8 → 17 ≤ t) (wt : 3*x+4*y+5*z+k=8*t) : ∃ r∈baseRows k, r.Usable Good x y z := by
  let f := if k ≤ 8 then 17 else k
  have floor_le : f ≤ t := by dsimp [f]; split <;> omega
  apply choose_with_span (floor:=f) (U:=max (f+9) 30) (baseRows k) Good _ _ _ t x y z floor_le wt
  · intro a b c h
    unfold Good at *
    omega
  · intro n a b c eq small
    rcases small with below|⟨_,_,_⟩
    · exact le_trans (by omega : n ≤ f+9) (le_max_left _ _)
    · exact le_trans (by omega : n ≤ 30) (le_max_right _ _)
  · have cases : k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem middle345 {n : ℕ} [NeZero n] (hn : 17 ≤ n) (k x y z : ℕ)
    (lo : 6 ≤ k) (hi : k ≤ 14) (kn : k ≤ n) (wt : 3*x+4*y+5*z+k=8*n) :
    Realizes (Circulant n (jumps 8)) (parts x y z+{k}) := by
  rw [show jumps 8=S by decide]
  obtain ⟨r,hr,hx,hy,hz,rest⟩ := choose_base lo hi kn (fun _ => hn) wt
  have eq : 3*r.x+4*r.y+5*r.z+k=8*r.cells := by simpa using (base_checked k lo hi r hr).2.2.2
  have lower : r.cells ≤ n := by omega
  have hs : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  apply fill_remainder hs lower (base_pack hn lo hi r hr lower) hx hy hz
  apply pack345 hn _ _ _ _ _ rest
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
  omega

end TwoHams.JGraph.Width8
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H3_R1_H4_R1.H1]
  intro n ev hn inst w x y z l E limit width room room7 hl card bounds ok total
  obtain rfl : w=8 := by omega
  change (TwoHams.smallList n x y z l E).sum=8*n at total
  change Realizes (Circulant n (jumps 8)) (TwoHams.smallList n x y z l E)
  rcases hl with rfl | ⟨hw,rfl⟩
  · exact by
      by_cases empty : E=0
      · subst E
        have eq : 3*x+4*y+5*z=8*n := by simpa [TwoHams.smallList,rep,Nat.mul_comm] using total
        simpa [TwoHams.smallList,rep] using JGraph.Width8.closed345 (by omega) x y z eq (by omega)
      · obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card=1 by have nz : E.card≠0 := fun h => empty (Multiset.card_eq_zero.mp h); omega)
        obtain ⟨kl,ku⟩ := bounds k (by simp)
        have eq : 3*x+4*y+5*z+k=8*n := by simpa [TwoHams.smallList,rep] using total
        simpa [TwoHams.smallList,rep] using JGraph.Width8.middle345 (by omega) k x y z kl (limit k (by simp)) ku.le eq
  · omega
