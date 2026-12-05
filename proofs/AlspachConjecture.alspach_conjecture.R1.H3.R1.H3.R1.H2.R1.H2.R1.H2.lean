import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Even-order cycle decompositions. -/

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

@[simp] theorem sum_parts (x y z : ℕ) : (parts x y z).sum = 3*x + 4*y + 5*z := by
  simp [parts, rep, Nat.mul_comm]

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

end TwoHams
end

/- EvenPartition -/
section
namespace TwoHams

theorem even_edge_budget {n : ℕ} (even : Even n) :
    n.choose 2 - n/2 = n * (n/2-1) := by
  obtain ⟨k,rfl⟩ := even
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.choose_two_right]
    have h : k+1+(k+1) = 2*(k+1) := by omega
    rw [h, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have e : 2*(k+1)-1 = 2*k+1 := by omega
    rw [e, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]
    ring

end TwoHams
end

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

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- MatchingCoordinates -/
section
namespace BHP
open SimpleGraph

end BHP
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

/- EvenMatching -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def MatchedRealizes (n : ℕ) (a : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Realizes (completeGraph (Fin n) \ J.spanningCoe) a

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

theorem ExtendsCirculant.join_small {n w : ℕ} [NeZero n] {a b : Multiset ℕ}
    (bulkPart : ExtendsCirculant n w b) (small : Realizes (Circulant n (jumps w)) a) :
    MatchedRealizes n (a+b) := by
  obtain ⟨J,hJ,sub,rest⟩ := bulkPart
  refine ⟨J,hJ,join sub sdiff_le ?_ small rest⟩
  intro e he
  induction e using Sym2.ind with
  | h x y => exact and_iff_right he

end TwoHams
end

/- CycleAssembly -/
section
namespace BHP
open SimpleGraph AlspachConjecture
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def liftCycle (f : G →g H) (hf : Function.Injective f) (c : Cycle G) : Cycle H where
  base := f c.base
  walk := c.walk.map f
  isCycle := (Walk.isCycle_map_iff_of_injective hf).mpr c.isCycle

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

end BHP
end

/- CycleRemoval -/
section
namespace BHP
open SimpleGraph AlspachConjecture

variable {V : Type*} {G : SimpleGraph V}

def cyclicVertex (c : Cycle G) {m : ℕ} (hm : c.length = m) : Fin m ↪ V where
  toFun i := c.walk.getVert i
  inj' := by
    intro i j h
    apply Fin.ext
    have hl : c.walk.length = m := hm
    apply c.isCycle.getVert_injOn' _ _ h <;> simp only [Set.mem_ofPred_eq] <;> omega

private theorem cyclic_succ (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m)
    (i : Fin m) :
    cyclicVertex c hm (i + 1) = c.walk.getVert (i.val+1) := by
  change c.walk.getVert ((i + 1 : Fin m).val) = _
  have hl : c.walk.length = m := hm
  have h3 := c.isCycle.three_le_length
  have hone : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt (show 1 < m by omega)
  rw [Fin.val_add, hone]
  by_cases h : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt h]
  · have hi : i.val+1 = m := by omega
    rw [hi, Nat.mod_self, ← hl, Walk.getVert_zero, Walk.getVert_length]

theorem cyclic_edges (c : Cycle G) {m : ℕ} [NeZero m] (hm : c.length = m) (e : Sym2 V) :
    e ∈ c.edges ↔ ∃ i : Fin m, s(cyclicVertex c hm i, cyclicVertex c hm (i+1)) = e := by
  induction e using Sym2.ind with
  | h u v =>
    change s(u,v) ∈ c.walk.edges ↔ _
    rw [Walk.mk_mem_edges_iff_exists]
    have hl : c.walk.length = m := hm
    constructor
    · rintro ⟨j,hj,he⟩
      exact ⟨⟨j,hl ▸ hj⟩,by rwa [cyclic_succ]⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hl ▸ i.isLt,by rwa [cyclic_succ] at hi⟩

end BHP
end

/- OrderedPolygon -/
section
namespace BHP
open SimpleGraph AlspachConjecture

theorem ordered_polygon {m : ℕ} [NeZero m] (hm : 3 ≤ m) {V : Type*} (f : Fin m ↪ V) :
    ∃ c : Cycle (completeGraph V), c.length = m ∧
      ∀ e, e ∈ c.edges ↔ ∃ i, s(f i,f (i+1)) = e := by
  obtain ⟨c,hl⟩ : ∃ c : Cycle (cycleGraph m), c.length = m := by
    obtain ⟨k,rfl⟩ : ∃ k, m = k+3 := ⟨m-3,by omega⟩
    exact ⟨⟨0,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩,cycleGraph.length_cycle⟩
  let q := Equiv.ofBijective (cyclicVertex c hl)
    (Finite.injective_iff_bijective.mp (cyclicVertex c hl).injective)
  let g : cycleGraph m →g completeGraph V := ⟨fun x => f (q.symm x),
    fun h => f.injective.ne (q.symm.injective.ne h.ne)⟩
  have hg : Function.Injective g := f.injective.comp q.symm.injective
  refine ⟨liftCycle g hg c,(Walk.length_map ..).trans hl,fun e => ?_⟩
  change e ∈ (c.walk.map g).edges ↔ _
  rw [Walk.edges_map,List.mem_map]
  have apply_q (i : Fin m) : g (cyclicVertex c hl i) = f i := by
    change f (q.symm (q i)) = f i
    simp
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨i,rfl⟩ := (cyclic_edges c hl d).mp hd
    exact ⟨i,by simp [apply_q]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,(cyclic_edges c hl _).mpr ⟨i,rfl⟩,by simp [apply_q]⟩

end BHP
end

/- StartRings -/
section
namespace BHP.StartRings
open SimpleGraph

abbrev V (d : ℕ) := Fin (2*d+2)

private def zig (d j : ℕ) : ℕ :=
  if j = 0 then 2*d+1 else if j % 2 = 0 then j/2 else if j = 1 then 0 else 2*d+1-j/2

private def shift (d i x : ℕ) : ℕ :=
  if x = 2*d+1 then x else if x+i < 2*d+1 then x+i else x+i-(2*d+1)

private theorem zig_lt {d j : ℕ} (hj : j < 2*d+2) : zig d j < 2*d+2 := by
  unfold zig
  split_ifs <;> omega

def vertex {d : ℕ} (i : Fin d) (j : V d) : V d :=
  ⟨shift d i (zig d j), by
    have h := zig_lt j.isLt
    have := i.isLt
    unfold shift
    split_ifs <;> omega⟩

theorem vertex_injective {d : ℕ} (i : Fin d) : Function.Injective (vertex i) := by
  intro j k eq
  have h := congrArg Fin.val eq
  change shift d i (zig d j) = shift d i (zig d k) at h
  have hj := zig_lt j.isLt
  have hk := zig_lt k.isLt
  have hi := i.isLt
  have eq' : zig d j = zig d k := by unfold shift at h; split_ifs at h <;> omega
  apply Fin.ext
  have := j.isLt
  have := k.isLt
  unfold zig at eq'
  split_ifs at eq' <;> omega

def color (d i x y : ℕ) : Prop :=
  (x = 2*d+1 ∧ (y = i ∨ y = i+d+1)) ∨
  (y = 2*d+1 ∧ (x = i ∨ x = i+d+1)) ∨
  (x < 2*d+1 ∧ y < 2*d+1 ∧
    (x+y = 2*i ∨ x+y = 2*i+1 ∨ x+y = 2*i+(2*d+1) ∨ x+y = 2*i+1+(2*d+1)))

theorem color_symm {d i x y} : color d i x y → color d i y x := by
  unfold color
  omega

private theorem succ_val {d : ℕ} (j : V d) :
    (j+1 : V d).val = if j.val+1 = 2*d+2 then 0 else j.val+1 := by
  rw [Fin.val_add]
  have h : (1 : V d).val = 1 := Nat.mod_eq_of_lt (show 1 < 2*d+2 by omega)
  rw [h]
  split_ifs with eq
  · rw [eq,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by have := j.isLt; omega)

set_option maxHeartbeats 2000000 in
theorem vertex_color {d : ℕ} (i : Fin d) (j : V d) :
    color d i (vertex i j) (vertex i (j+1)) := by
  have hj := j.isLt
  have hi := i.isLt
  change color d i (shift d i (zig d j)) (shift d i (zig d (j+1 : V d).val))
  rw [succ_val]
  by_cases last : j.val+1 = 2*d+2
  · rw [if_pos last]
    have jodd : j.val % 2 = 1 := by omega
    simp only [zig,show j.val ≠ 0 by omega,if_false,jodd,show (1 : ℕ) ≠ 0 by decide,
      show j.val ≠ 1 by omega,if_true]
    unfold shift color
    split_ifs <;> omega
  · rw [if_neg last]
    by_cases zero : j.val = 0
    · rw [zero]
      simp only [zig,if_true,Nat.zero_add,show 1 % 2 = 1 by decide,one_ne_zero,if_false]
      unfold shift color
      split_ifs <;> norm_num at *
      omega
    · by_cases one : j.val = 1
      · rw [one]
        norm_num [zig,shift,color]
        split_ifs <;> omega
      · have mid (j : ℕ) (lo : 2 ≤ j) (hi : j < 2*d+2) : zig d j < 2*d+1 := by
          unfold zig
          split_ifs <;> omega
        have ha := mid j.val (by omega) hj
        have hb := mid (j.val+1) (by omega) (by omega)
        have sums : zig d j + zig d (j.val+1) = 2*d+1 ∨ zig d j + zig d (j.val+1) = 2*d+2 := by
          by_cases parity : j.val % 2 = 0
          · left
            have hn : (j.val+1)%2 ≠ 0 := by omega
            simp [zig,zero,parity,hn]
            omega
          · right
            have he : (j.val+1)%2 = 0 := by omega
            simp [zig,zero,one,parity,he]
            omega
        apply Or.inr
        apply Or.inr
        generalize zig d j.val = a at ha sums ⊢
        generalize zig d (j.val+1) = b at hb sums ⊢
        unfold shift
        split_ifs <;> omega

theorem unique_color {d : ℕ} {i j : Fin d} {x y : ℕ}
    (h : color d i x y) (h' : color d j x y) : i = j := by
  have := i.isLt
  have := j.isLt
  unfold color at *
  apply Fin.ext
  omega

def mate {d : ℕ} (x : V d) : V d :=
  ⟨if x.val = 2*d+1 then d else if x.val = d then 2*d+1 else 2*d-x.val, by
    have := x.isLt
    split_ifs <;> omega⟩

def matching (d : ℕ) : (completeGraph (V d)).Subgraph where
  verts := Set.univ
  Adj x y := y = mate x
  adj_sub := by
    intro x y eq
    subst y
    intro eq
    have h := congrArg Fin.val eq
    change x.val = (if x.val = 2*d+1 then d else if x.val = d then 2*d+1 else 2*d-x.val) at h
    have := x.isLt
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y eq
    subst y
    apply Fin.ext
    have := x.isLt
    dsimp [mate]
    split_ifs <;> omega⟩

theorem matching_perfect (d : ℕ) : (matching d).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨mate x,rfl,fun _ h => h⟩

theorem color_not_matched {d : ℕ} {i : Fin d} {x y : V d} (h : color d i x y) :
    ¬ (matching d).Adj x y := by
  rintro rfl
  have := i.isLt
  have := x.isLt
  unfold color at h
  dsimp [mate] at h
  split_ifs at h <;> omega

theorem ring_packing {d : ℕ} (hd : 1 ≤ d) :
    ∃ H : Fin d → Cycle (completeGraph (V d)),
      (∀ i, (H i).length = 2*d+2) ∧
      (∀ i e, e ∈ (H i).edges ↔ ∃ j : V d, s(vertex i j,vertex i (j+1)) = e) ∧
      (∀ i j, i ≠ j → List.Disjoint (H i).edges (H j).edges) ∧
      ∀ i (x y : V d), s(x,y) ∈ (H i).edges → ¬ (matching d).Adj x y := by
  classical
  choose H hl he using fun i : Fin d =>
    ordered_polygon (show 3 ≤ 2*d+2 by omega) ⟨vertex i,vertex_injective i⟩
  have col (i : Fin d) (x y : V d) (h : s(x,y) ∈ (H i).edges) : color d i x y := by
    obtain ⟨j,eq⟩ := (he i _).mp h
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact vertex_color i j
    · exact color_symm (vertex_color i j)
  refine ⟨H,hl,he,?_,fun i x y hm => color_not_matched (col i x y hm)⟩
  intro i j h e hi hj
  induction e using Sym2.ind with
  | h x y => exact h (unique_color (col i x y hi) (col j x y hj))

end BHP.StartRings
end

/- EvenAllHamilton -/
section
open SimpleGraph AlspachConjecture BHP.StartRings
open scoped Classical
namespace TwoHams

private theorem disjoint_cycles {n k l : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (c : Fin k → Cycle G) 
    (len : ∀ i, (c i).length = l)
    (unique : ∀ {i j e}, e ∈ (c i).edges → e ∈ (c j).edges → i=j)
    (edgeCount : G.edgeFinset.card = k*l) :
    ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧
      lengths C = Multiset.replicate k l := by
  classical
  let edges (i : Fin k) := (c i).edges.toFinset
  have disj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint edges := by
    intro i _ j _ ne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun e hi hj => ne (unique (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))
  have included : Finset.univ.biUnion edges ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    exact mem_edgeFinset.mpr (Walk.edges_subset_edgeSet _ (List.mem_toFinset.mp hi))
  have size (i : Fin k) : (edges i).card = l := by
    dsimp only [edges]
    have nodup : (c i).edges.Nodup := (c i).isCycle.edges_nodup
    rw [List.toFinset_card_of_nodup nodup,
      SimpleGraph.Cycle.edges, Walk.length_edges]
    exact len i
  have unionSize : (Finset.univ.biUnion edges).card = k*l := by
    rw [Finset.card_biUnion disj]
    simp [size]
  have allEdges := Finset.eq_of_subset_of_card_le included (by rw [unionSize,edgeCount])
  refine ⟨(Finset.univ : Finset (Fin k)).val.map c, ?_, ?_⟩
  · intro e he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (allEdges.symm ▸ he : e ∈ Finset.univ.biUnion edges)
    have hit := List.mem_toFinset.mp hi
    rw [Multiset.filter_map,Multiset.card_map,Multiset.card_eq_one]
    refine ⟨i,?_⟩
    rw [Multiset.Nodup.ext (Multiset.Nodup.filter _ Finset.univ.nodup) (Multiset.nodup_singleton _)]
    intro j
    simp only [Multiset.mem_filter,Finset.mem_val,Finset.mem_univ,true_and,
      Multiset.mem_singleton,Function.comp]
    exact ⟨fun hj => unique hj hit, fun hj => hj ▸ hit⟩
  · rw [lengths,Multiset.map_map]
    have eq : (SimpleGraph.Cycle.length ∘ c) = fun _ => l := funext len
    rw [eq,Multiset.map_const']
    simp

private theorem complement_card (k : Nat) (I : (completeGraph (Fin (2*k+2))).Subgraph)
    (hI : I.IsPerfectMatching) :
    (completeGraph (Fin (2*k+2)) \ I.spanningCoe).edgeFinset.card = k*(2*k+2) := by
  classical
  let D := completeGraph (Fin (2*k+2)) \ I.spanningCoe
  have graph : D = I.spanningCoeᶜ := top_sdiff
  have eqE : D.edgeFinset = I.spanningCoeᶜ.edgeFinset := by
    ext e
    simp only [mem_edgeFinset]
    rw [graph]
  change D.edgeFinset.card = _
  rw [eqE]
  have deg (v : Fin (2*k+2)) : I.spanningCoeᶜ.degree v = 2*k := by
    rw [degree_compl,Subgraph.degree_spanningCoe,Subgraph.isPerfectMatching_iff_forall_degree.mp hI v,
      Fintype.card_fin]
    omega
  have sum := I.spanningCoeᶜ.sum_degrees_eq_twice_card_edges
  simp only [deg,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  change (2*k+2)*(2*k) = 2*I.spanningCoeᶜ.edgeFinset.card at sum
  rw [show (2*k+2)*(2*k) = 2*(k*(2*k+2)) by ac_rfl] at sum
  omega

theorem all_hamilton_even {n : ℕ} (even : Even n) (hn : 4 ≤ n) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Realizes (completeGraph (Fin n) \ J.spanningCoe) (Multiset.replicate (n/2-1) n) := by
  classical
  obtain ⟨k,hk⟩ := even
  let d := k-1
  have eq : n=2*d+2 := by dsimp [d]; omega
  rw [eq]
  obtain ⟨C,hl,_,disjoint,avoid⟩ := ring_packing (by dsimp [d]; omega : 1≤d)
  let J := matching d
  let G := completeGraph (V d) \ J.spanningCoe
  have incl (i) (e) (mem : e ∈ (C i).edges) : e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h x y => exact ⟨(C i).walk.edges_subset_edgeSet mem,avoid i x y mem⟩
  let H (i : Fin d) : Cycle G :=
    ⟨(C i).base,(C i).walk.transfer G (incl i),(C i).isCycle.transfer _⟩
  have edges (i) : (H i).edges = (C i).edges := Walk.edges_transfer ..
  have size (i) : (H i).length = 2*d+2 := (Walk.length_transfer ..).trans (hl i)
  obtain ⟨F,hF,sz⟩ := disjoint_cycles G H size (fun {i j e} hi hj => by
    by_contra h
    exact disjoint i j h (edges i ▸ hi) (edges j ▸ hj)) (by
      convert complement_card d J (matching_perfect d) using 2; congr!)
  refine ⟨J,matching_perfect d,F,?_,?_⟩
  · exact BHP.change_decomposition_instances hF
  · simpa only [show (2*d+2)/2-1=d by omega] using sz

end TwoHams
end

/- BlockLayout -/
section
namespace TwoHams

abbrev Tile := ℕ × ℕ

def Tile.contains (z : Tile) (p : ℕ) : Prop := z.1 ≤ p ∧ p < z.1+z.2

theorem lay_blocks (m : Multiset ℕ) (lo : ∀ k ∈ m, 3 ≤ k) (b : ℕ) :
    ∃ B : Finset Tile, B.val.map Prod.snd = m ∧
      (∀ z ∈ B, b ≤ z.1 ∧ 3 ≤ z.2 ∧ z.1+z.2 ≤ b+m.sum) ∧
      ∀ p, b ≤ p → p < b+m.sum → ∃! z, z ∈ B ∧ z.contains p := by
  induction m using Multiset.induction_on generalizing b with
  | empty => exact ⟨∅,rfl,by simp,by simp⟩
  | cons k m ih =>
    have hk := lo k (Multiset.mem_cons_self ..)
    obtain ⟨B, lengths, bounds, cover⟩ :=
      ih (fun j hj => lo j (Multiset.mem_cons_of_mem hj)) (b+k)
    have fresh : (b,k) ∉ B := fun h => by have := (bounds _ h).1; dsimp at this; omega
    refine ⟨insert (b,k) B,?_,?_,?_⟩
    · rw [Finset.insert_val_of_notMem fresh,Multiset.map_cons,lengths]
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · simp [hk]
      · obtain ⟨a,c,d⟩ := bounds z hz
        simp only [Multiset.sum_cons]
        omega
    · intro p hp hp'
      simp only [Multiset.sum_cons] at hp'
      by_cases lt : p < b+k
      · refine ⟨(b,k),⟨Finset.mem_insert_self ..,hp,lt⟩,?_⟩
        rintro z ⟨hz,inside⟩
        rcases Finset.mem_insert.mp hz with h|hz
        · exact h
        · have := (bounds z hz).1
          have := inside.1
          omega
      · obtain ⟨z,⟨hz,he⟩,unique⟩ := cover p (by omega) (by omega)
        refine ⟨z,⟨Finset.mem_insert_of_mem hz,he⟩,?_⟩
        rintro u ⟨hu,inside⟩
        rcases Finset.mem_insert.mp hu with rfl|hu
        · exact (lt inside.2).elim
        · exact unique u ⟨hu,inside⟩

end TwoHams
end

/- BlockBoundaries -/
section
namespace TwoHams

structure Tiling (n : ℕ) where
  tiles : Finset Tile
  bounds : ∀ z ∈ tiles, 3 ≤ z.2 ∧ z.1+z.2 ≤ n
  cover : ∀ p < n, ∃! z, z ∈ tiles ∧ z.contains p

namespace Tiling

variable {n : ℕ} [NeZero n] (T : Tiling n)

def cut (p : Fin n) := ∃ z ∈ T.tiles, z.1 = p.val

omit [NeZero n] in
theorem cut_iff {z : Tile} (hz : z ∈ T.tiles) {p : Fin n} (hp : z.contains p.val) :
    T.cut p ↔ z.1 = p.val := by
  refine ⟨?_,fun h => ⟨z,hz,h⟩⟩
  rintro ⟨w,hw,eq⟩
  have wb := T.bounds w hw
  have inside : w.contains p.val := by unfold Tile.contains; omega
  have same := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨hw,inside⟩) ⟨hz,hp⟩
  exact same ▸ eq

private theorem next_val (hn : 3 ≤ n) (p : Fin n) :
    (p+1).val = if p.val+1 < n then p.val+1 else 0 := by
  have one : (1 : Fin n).val = 1 := by
    change 1%n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add_eq_ite,one]
  split_ifs <;> have := p.isLt <;> omega

theorem cut_next (hn : 3 ≤ n) {z : Tile} (hz : z ∈ T.tiles) {p : Fin n}
    (hp : z.contains p.val) : T.cut (p+1) ↔ p.val+1 = z.1+z.2 := by
  have zb := T.bounds z hz
  obtain ⟨l,r⟩ := hp
  by_cases inner : p.val+1 < z.1+z.2
  · have v : (p+1).val = p.val+1 := by rw [next_val hn,if_pos (by omega)]
    rw [T.cut_iff hz (show z.contains (p+1).val from ⟨by omega,by omega⟩),v]
    omega
  · have last : p.val+1 = z.1+z.2 := by omega
    refine iff_of_true ?_ last
    obtain ⟨w,⟨hw,wl,wr⟩,_⟩ := T.cover (p+1).val (p+1).isLt
    refine ⟨w,hw,?_⟩
    rw [next_val hn] at wl wr ⊢
    split_ifs at wl wr ⊢ with h
    · by_contra ne
      have both : w.contains p.val := ⟨by omega,by omega⟩
      have same := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨hw,both⟩)
        (show z ∈ T.tiles ∧ z.contains p.val from ⟨hz,l,r⟩)
      subst w
      omega
    · omega

theorem cut_two (hn : 3 ≤ n) {z : Tile} (hz : z ∈ T.tiles) {p : Fin n}
    (hp : z.contains p.val) : T.cut (p+1+1) ↔ p.val+2 = z.1+z.2 := by
  have zb := T.bounds z hz
  have l := hp.1
  have r := hp.2
  by_cases inner : p.val+1 < z.1+z.2
  · have v : (p+1).val = p.val+1 := by rw [next_val hn,if_pos (by omega)]
    rw [T.cut_next hn hz (show z.contains (p+1).val from ⟨by omega,by omega⟩),v]
  · have cut1 := (T.cut_next hn hz hp).mpr (by omega)
    obtain ⟨w,hw,eq⟩ := cut1
    have wb := T.bounds w hw
    have inside : w.contains (p+1).val := ⟨by omega,by omega⟩
    rw [T.cut_next hn hw inside]
    omega

theorem apart (hn : 3 ≤ n) (p : Fin n) (cut : T.cut p) : ¬ T.cut (p+1) ∧ ¬ T.cut (p+1+1) := by
  obtain ⟨z,⟨hz,inside⟩,_⟩ := T.cover p.val p.isLt
  have c := (T.cut_iff hz inside).mp cut
  have b := T.bounds z hz
  rw [T.cut_next hn hz inside,T.cut_two hn hz inside]
  omega

end Tiling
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

/- TileCycles -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n]

private def tileVertex (z : Tile) (i : Fin z.2) : Fin n := ↑(z.1+i.val)

private theorem tile_val {z : Tile} (room : z.1+z.2 ≤ n) (i : Fin z.2) :
    (tileVertex z i : Fin n).val = z.1+i.val :=
  Nat.mod_eq_of_lt (by have := i.isLt; omega)

private def embedding (z : Tile) (room : z.1+z.2 ≤ n) : Fin z.2 ↪ Fin n where
  toFun := tileVertex z
  inj' i j h := by
    have eq := congrArg Fin.val h
    rw [tile_val room,tile_val room] at eq
    exact Fin.ext (Nat.add_left_cancel eq)

private def tileGraph (n : ℕ) [NeZero n] (z : Tile) := (blockGraph z.2).map (tileVertex (n := n) z)

def Tile.uses (z : Tile) (p d : ℕ) : Prop :=
  z.contains p ∧ ((d = 1 ∧ (p = z.1 ∨ p+2 = z.1+z.2)) ∨ (d = 2 ∧ p+2 < z.1+z.2))

private theorem tile_edges {z : Tile} (sz : 3 ≤ z.2) (room : z.1+z.2 ≤ n) (e : Sym2 (Fin n)) :
    e ∈ (tileGraph n z).edgeSet ↔ ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
  let f := embedding z room
  change e ∈ ((blockGraph z.2).map f).edgeSet ↔ _
  rw [edgeSet_map,Set.mem_image]
  have v (i : Fin z.2) : (f i).val = z.1+i.val := tile_val room i
  have next (i j : Fin z.2) (d : ℕ) (eq : i.val+d = j.val) :
      s(f i,f j) = stepEdge (f i) d := by
    change s(tileVertex z i,tileVertex z j) = s(tileVertex z i,tileVertex z i + (d : Fin n))
    unfold tileVertex
    rw [← eq,← Nat.add_assoc,Nat.cast_add (z.1+i.val) d]
  have forward (i j : Fin z.2) (h : blockStep z.2 i.val j.val) :
      ∃ p d, s(f i,f j) = stepEdge p d ∧ z.uses p.val d := by
    have ii := i.isLt
    have jj := j.isLt
    rcases h with eq|⟨eq,ends⟩
    · refine ⟨f i,2,next i j 2 eq,?_,Or.inr ⟨rfl,?_⟩⟩
      · change z.1 ≤ (f i).val ∧ (f i).val < z.1+z.2
        rw [v]; omega
      · rw [v]; omega
    · refine ⟨f i,1,next i j 1 eq,?_,Or.inl ⟨rfl,?_⟩⟩
      · change z.1 ≤ (f i).val ∧ (f i).val < z.1+z.2
        rw [v]; omega
      · rw [v]; omega
  constructor
  · rintro ⟨u,hu,rfl⟩
    induction u using Sym2.ind with
    | h i j =>
      change blockStep z.2 i.val j.val ∨ blockStep z.2 j.val i.val at hu
      change ∃ p d, s(f i,f j) = stepEdge p d ∧ _
      rcases hu with h|h
      · exact forward i j h
      · rw [Sym2.eq_swap]; exact forward j i h
  · rintro ⟨p,d,rfl,⟨⟨lo,hi⟩,use⟩⟩
    let i : Fin z.2 := ⟨p.val-z.1,by omega⟩
    have bound : i.val+d < z.2 := by dsimp [i]; rcases use with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega
    let j : Fin z.2 := ⟨i.val+d,bound⟩
    have eq : f i = p := Fin.ext (by rw [v]; dsimp [i]; omega)
    refine ⟨s(i,j),?_,(next i j d rfl).trans (by rw [eq])⟩
    change blockStep z.2 i.val j.val ∨ _
    left
    dsimp [blockStep,j,i]
    rcases use with ⟨rfl,h⟩|⟨rfl,h⟩ <;> omega

theorem tile_cycles (hn : 5 ≤ n) (T : Tiling n) :
    ∃ G : SimpleGraph (Fin n), Realizes G (T.tiles.val.map Prod.snd) ∧
      ∀ e, e ∈ G.edgeSet ↔ ∃ z ∈ T.tiles, ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
  classical
  have general (B : Finset Tile) (sub : B ⊆ T.tiles) :
      ∃ G : SimpleGraph (Fin n), Realizes G (B.val.map Prod.snd) ∧
        ∀ e, e ∈ G.edgeSet ↔ ∃ z ∈ B, ∃ p d, e = stepEdge p d ∧ z.uses p.val d := by
    induction B using Finset.induction_on with
    | empty =>
      refine ⟨⊥,⟨0,?_,rfl⟩,by simp⟩
      intro e he
      simp at he
    | @insert z B fresh ih =>
      have hz := sub (Finset.mem_insert_self ..)
      obtain ⟨sz,room⟩ := T.bounds z hz
      obtain ⟨G,real,edges⟩ := ih (fun _ h => sub (Finset.mem_insert_of_mem h))
      let H := tileGraph n z
      have hreal : Realizes H {z.2} := realizes_map (embedding z room) (folded_block_cycle z.2 sz)
      have hmem (e) : e ∈ H.edgeSet ↔ _ := tile_edges sz room e
      have separate (e) (he : e ∈ H.edgeSet) (ge : e ∈ G.edgeSet) : False := by
        obtain ⟨p,d,eq,inside,use⟩ := (hmem _).mp he
        obtain ⟨w,hw,q,b,eq',inside',use'⟩ := (edges _).mp ge
        have short (d : ℕ) (h : d = 1 ∨ d = 2) : 0 < d ∧ 2*d < n := by omega
        have pe := (step_unique (short d (by tauto)) (short b (by tauto)) (eq.symm.trans eq')).1
        subst q
        have wz := (T.cover _ p.isLt).unique (show w ∈ T.tiles ∧ w.contains p.val from ⟨sub (Finset.mem_insert_of_mem hw),inside'⟩) ⟨hz,inside⟩
        exact fresh (wz ▸ hw)
      refine ⟨H ⊔ G,?_,?_⟩
      · rw [Finset.insert_val_of_notMem fresh,Multiset.map_cons,← Multiset.singleton_add]
        apply join le_sup_left le_sup_right _ hreal real
        intro e he
        rw [edgeSet_sup] at he
        change e ∈ H.edgeSet ∨ e ∈ G.edgeSet at he
        exact ⟨fun hg hh => separate _ hh hg,he.resolve_left⟩
      · intro e
        rw [edgeSet_sup]
        change (e ∈ H.edgeSet ∨ e ∈ G.edgeSet) ↔ _
        rw [hmem,edges]
        simp only [Finset.mem_insert]
        grind
  exact general _ Finset.Subset.rfl

end TwoHams
end

/- BoundaryHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem boundary_hamilton {n : ℕ} [NeZero n] (hn : 5 ≤ n) (cut : Fin n → Prop)
    (apart : ∀ p, cut p → ¬ cut (p+1) ∧ ¬ cut (p+1+1)) :
    ∃ G : SimpleGraph (Fin n), Realizes G {n} ∧ ∀ e, e ∈ G.edgeSet ↔
      (∃ p, e = stepEdge p 1 ∧ ¬ cut p ∧ ¬ cut (p+1+1)) ∨
      (∃ p, e = stepEdge p 2 ∧ (cut (p+1) ∨ cut (p+1+1))) := by
  classical
  let f (p : Fin n) := if cut p then p-1 else if cut (p+1) then p+1 else p
  have invol : Function.Involutive f := by
    intro p
    by_cases c : cut p
    · have prev : ¬ cut (p-1) := fun h => (apart _ h).1 (by simpa using c)
      simp [f,c,prev]
    · by_cases s : cut (p+1) <;> simp [f,c,s]
  let F := invol.toPerm f
  let J := Circulant n {1}
  let G := J.map F
  have sh : Short n {1} := by
    intro d hd
    obtain rfl := Finset.mem_singleton.mp hd
    omega
  have edge (p : Fin n) : F.toEmbedding.sym2Map (stepEdge p 1) =
      if cut p then stepEdge (p-1) 2 else if cut (p+1+1) then stepEdge p 2 else stepEdge p 1 := by
    change s(f p,f (p+1)) = _
    have left (p : Fin n) : p-1+2 = p+1 := by rw [← one_add_one_eq_two,← add_assoc,sub_add_cancel]
    have right (p : Fin n) : p+1+1 = p+2 := by rw [add_assoc,one_add_one_eq_two]
    by_cases c : cut p
    · obtain ⟨s,t⟩ := apart _ c
      simp [f,stepEdge,c,s,t,left]
    · by_cases s : cut (p+1)
      · have t := (apart _ s).1
        simp [f,stepEdge,c,s,t]
      · by_cases t : cut (p+1+1)
        · simp [f,stepEdge,c,s,t]
          exact Or.inl (right p)
        · simp [f,stepEdge,c,s,t]
  refine ⟨G,relabel (Iso.map F J) (single_ham (by omega : 0 < 1 ∧ 2*1 < n) (Nat.coprime_one_left n)),?_⟩
  intro e
  change e ∈ (J.map F.toEmbedding).edgeSet ↔ _
  rw [edgeSet_map,Set.mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff sh _).mp hu
    obtain rfl := Finset.mem_singleton.mp hd
    rw [edge]
    split_ifs with c t
    · exact Or.inr ⟨p-1,rfl,Or.inl (by simpa using c)⟩
    · exact Or.inr ⟨p,rfl,Or.inr t⟩
    · exact Or.inl ⟨p,rfl,c,t⟩
  · have source (p : Fin n) : stepEdge p 1 ∈ J.edgeSet :=
      (circulant_edge_iff sh _).mpr ⟨1,by simp,p,rfl⟩
    rintro (⟨p,rfl,c,t⟩ | ⟨p,rfl,s|t⟩)
    · exact ⟨_,source p,by simp [edge,c,t]⟩
    · exact ⟨_,source (p+1),by simp [edge,s]⟩
    · have c : ¬ cut p := fun h => (apart _ h).2 t
      exact ⟨_,source p,by simp [edge,c,t]⟩

end TwoHams
end

/- SizeTwo -/
section
open SimpleGraph

namespace TwoHams

theorem size_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) (m : Multiset ℕ)
    (bounds : ∀ k ∈ m, 3 ≤ k ∧ k ≤ n) (total : m.sum = n) :
    Realizes (Circulant n (jumps 2)) (m+{n}) := by
  classical
  obtain ⟨B,lengths,bb,bc⟩ := lay_blocks m (fun k h => (bounds k h).1) 0
  let T : Tiling n := {
    tiles := B
    bounds z h := by simpa only [Nat.zero_add,total] using (bb z h).2
    cover p hp := bc p (Nat.zero_le _) (by simpa only [Nat.zero_add,total] using hp) }
  obtain ⟨G,gr,ge⟩ := tile_cycles hn T
  obtain ⟨H,hr,he⟩ := boundary_hamilton hn T.cut (T.apart (by omega))
  let F (p : Fin n) (d : ℕ) := (d = 1 ∧ (T.cut p ∨ T.cut (p+1+1))) ∨
    (d = 2 ∧ ¬ T.cut (p+1) ∧ ¬ T.cut (p+1+1))
  have test {z : Tile} (hz : z ∈ T.tiles) (p : Fin n) (hp : z.contains p.val) (d) :
      z.uses p.val d ↔ F p d := by
    dsimp only [F,Tile.uses]
    rw [T.cut_iff hz hp,T.cut_next (by omega) hz hp,T.cut_two (by omega) hz hp]
    have := hp.2
    grind
  have gf (e) : e ∈ G.edgeSet ↔ ∃ p d, e = stepEdge p d ∧ F p d := by
    rw [ge]
    constructor
    · rintro ⟨z,hz,p,d,rfl,h⟩
      exact ⟨p,d,rfl,(test hz p h.1 d).mp h⟩
    · rintro ⟨p,d,rfl,h⟩
      obtain ⟨z,⟨hz,hp⟩,_⟩ := T.cover _ p.isLt
      exact ⟨z,hz,p,d,rfl,(test hz p hp d).mpr h⟩
  let S : Finset ℕ := {1,2}
  have hS : jumps 2 = S := by decide
  rw [hS]
  have short : Short n S := by
    intro d hd
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
    omega
  have fd (p d) (h : F p d) : d ∈ S := by
    simp only [S,Finset.mem_insert,Finset.mem_singleton]
    dsimp only [F] at h
    tauto
  have decideH (p : Fin n) (d : ℕ) (hd : d ∈ S) :
      stepEdge p d ∈ H.edgeSet ↔ ¬ F p d := by
    rw [he]
    constructor
    · rintro (⟨q,eq,c,t⟩|⟨q,eq,h⟩)
      · obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short 1 (by decide)) eq
        simp [F,c,t]
      · obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short 2 (by decide)) eq
        dsimp only [F]
        tauto
    · intro h
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl|rfl
      · exact Or.inl ⟨p,rfl,fun c => h (Or.inl ⟨rfl,Or.inl c⟩),fun c => h (Or.inl ⟨rfl,Or.inr c⟩)⟩
      · refine Or.inr ⟨p,rfl,?_⟩
        by_contra! no
        exact h (Or.inr ⟨rfl,no⟩)
  have gl : G ≤ Circulant n S := edgeSet_subset_edgeSet.mp fun e eg => by
    obtain ⟨p,d,rfl,h⟩ := (gf e).mp eg
    exact (circulant_edge_iff short _).mpr ⟨d,fd p d h,p,rfl⟩
  have hl : H ≤ Circulant n S := edgeSet_subset_edgeSet.mp fun e eh => by
    rcases (he e).mp eh with ⟨p,rfl,_⟩|⟨p,rfl,_⟩
    · exact (circulant_edge_iff short _).mpr ⟨1,by decide,p,rfl⟩
    · exact (circulant_edge_iff short _).mpr ⟨2,by decide,p,rfl⟩
  apply join gl hl _ (lengths ▸ gr) hr
  intro e ee
  obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short _).mp ee
  rw [decideH p d hd,gf]
  apply not_congr
  constructor
  · exact fun h => ⟨p,d,rfl,h⟩
  · rintro ⟨q,b,eq,h⟩
    obtain ⟨rfl,rfl⟩ := step_unique (short d hd) (short b (fd q b h)) eq
    exact h

end TwoHams
end

/- EvenPure -/
section
namespace TwoHams

def SmallEven (n : ℕ) [NeZero n] : Prop :=
  ∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) →
    (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) →
    (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → (smallList n x y z l E).sum=w*n →
    Realizes (Circulant n (jumps w)) (smallList n x y z l E)

theorem triangles_hams_of_even_complements {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n)
    (sm : SmallEven n)
    (tail : ∀ w h, 2 ≤ w → w ≤ 3 → 1 ≤ h → w+h=n/2-1 → ExtendsCirculant n w (rep h n))
    (comp : ∀ w t h, 4 ≤ w → w ≤ 6 → 2 ≤ h → w+3*t+h=n/2-1 →
      ExtendsCirculant n w (bulk n t 0 0 h))
    (x h : ℕ) (hh : 2 ≤ h) (total : 3*x+h*n=n.choose 2-n/2) :
    MatchedRealizes n (rep x 3+rep h n) := by
  rw [even_edge_budget even] at total
  let s := n/2-1-h
  have upper : h ≤ n/2-1 := by
    by_contra! e
    have := Nat.mul_le_mul_right n (show n/2-1+1 ≤ h by omega)
    nlinarith
  have eq : s+h=n/2-1 := by dsimp [s]; omega
  have weight : 3*x=s*n := by rw [←eq] at total; nlinarith only [total]
  by_cases zero : s=0
  · have xx : x=0 := by rw [zero,Nat.zero_mul] at weight; omega
    simpa [xx,rep,show h=n/2-1 by omega,MatchedRealizes] using all_hamilton_even even (by omega)
  have merge {w l : ℕ} (W : w=2 ∨ w=3)
      (small : Realizes (Circulant n (jumps w)) (rep x 3 + rep l n))
      (sz : w=s+l) (low : l < h) : MatchedRealizes n (rep x 3+rep h n) := by
    have all := (tail w (h-l) (by omega) (by omega) (by omega) (by omega)).join_small small
    simpa only [add_assoc,rep,←Multiset.replicate_add,show l+(h-l)=h by omega] using all
  by_cases one : s=1
  · have small := size_two (n:=n) (by omega) (rep x 3)
      (by intro k hk; obtain ⟨_,rfl⟩ := Multiset.mem_replicate.mp hk; omega)
      (by simp only [rep,Multiset.sum_replicate,smul_eq_mul]; rw [one,Nat.one_mul] at weight; omega)
    apply merge (w:=2) (l:=1) (Or.inl rfl) _ (by omega) (by omega)
    simpa [rep] using small
  by_cases two : s=2
  · have small := sm 3 x 0 0 1 0 (by decide) (by omega) (by omega) (.inr ⟨rfl,rfl⟩) (by simp) (by simp) (by omega) (by simp only [smallList,sum_parts,Multiset.sum_add,Multiset.sum_zero,rep,Multiset.sum_replicate,smul_eq_mul]; rw [two] at weight; omega)
    apply merge (w:=3) (l:=1) (Or.inr rfl) _ (by omega) (by omega)
    simpa [smallList,parts,rep] using small
  by_cases three : s=3
  · have small := sm 3 x 0 0 0 0 (by decide) (by omega) (by omega) (.inl rfl) (by simp) (by simp) (by omega) (by simp [smallList,rep]; rw [three] at weight; omega)
    apply merge (w:=3) (l:=0) (Or.inr rfl) _ (by omega) (by omega)
    simpa [smallList,parts,rep] using small
  let t := (s-4)/3
  let w := s-3*t
  have range : 4 ≤ w ∧ w ≤ 6 ∧ s=w+3*t := by dsimp [w,t]; omega
  have mass : 3*x=w*n+3*(t*n) := by rw [weight,range.2.2,add_mul]; ring
  let y := x-t*n
  have sz : 3*y=w*n := by dsimp [y]; omega
  have small : Realizes (Circulant n (jumps w)) (rep y 3) := by
    obtain ⟨k,hk⟩ := even
    have q := sm w y 0 0 0 0 ⟨by omega,by omega⟩ (by omega) (by omega) (.inl rfl) (by simp) (by simp)
      (by intro hw _; rw [hw] at sz; omega) (by simpa [smallList,rep,Nat.mul_comm] using sz)
    simpa [smallList,parts,rep] using q
  have all := (comp w t h range.1 range.2.1 hh (by omega)).join_small small
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,add_zero,←add_assoc,
    ←Multiset.replicate_add,show y+t*n=x by dsimp [y]; omega] using all

end TwoHams
end

namespace TwoHams
open SimpleGraph AlspachConjecture
variable {V : Type*} {G : SimpleGraph V}
theorem cover_matching {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h
end TwoHams

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2]
  intro n ev hn inst sm bulk
  apply triangles_hams_of_even_complements ev hn sm
  · intro w h lo hi hh eq
    obtain ⟨J,hJ,sub,C,cover,size⟩ := bulk w 0 0 0 h ⟨lo,by omega⟩ (by omega)
      (Or.inl ⟨hi,rfl,rfl,rfl,hh⟩) (by omega)
    refine ⟨J,hJ,sub,C,cover_matching cover,?_⟩
    exact size.trans (by simp [rep])
  · intro w t h lo hi hh eq
    exact bulk w t 0 0 h ⟨by omega,by omega⟩ (by omega) (.inr ⟨lo,hh,.inl ⟨rfl,by omega⟩⟩) (by omega)
