import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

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

theorem residual_width_even {n : ℕ} {a : Multiset ℕ} (even : Even n) (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2 - n/2)
    (anc : Ancestor n a) :
    ∃ w : ℕ, 3 * (a.count 3 % n) + 4 * (a.count 4 % n) + 5 * (a.count 5 % n) +
      (middle n a).sum = w * n ∧ w ≤ 8 ∧ (a.count 5 ≤ 2 → w ≤ 7) := by
  have h := congrArg Multiset.sum (normal_form hn bounds)
  simp only [Multiset.sum_add, sum_parts, rep, Multiset.sum_replicate, smul_eq_mul,
    total, even_edge_budget even] at h
  let c := fun i => a.count i
  change n * (n / 2 - 1) = 3*c 3 + 4*c 4 + 5*c 5 + (middle n a).sum + c n*n at h
  let e := 3*(c 3 % n) + 4*(c 4 % n) + 5*(c 5 % n) + (middle n a).sum
  let b := 3*(c 3 / n) + 4*(c 4 / n) + 5*(c 5 / n) + c n
  have splitSum : n * (n / 2 - 1) = e + n*b := by
    rw [h]
    dsimp [e, b]
    have h3 := Nat.mod_add_div (c 3) n
    have h4 := Nat.mod_add_div (c 4) n
    have h5 := Nat.mod_add_div (c 5) n
    nlinarith only [h3, h4, h5]
  have hdvd : n ∣ e := (Nat.dvd_add_iff_left (Nat.dvd_mul_right n b)).mpr
    (splitSum ▸ Nat.dvd_mul_right n (n / 2 - 1))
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

theorem msLemma_even {n : ℕ} {a : Multiset ℕ} (even : Even n) (hn : 15 ≤ n)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2 - n/2)
    (hams : 2 ≤ a.count n) (anc : Ancestor n a)
    (nonpure : ¬ ∃ x d, a = rep x 3 + rep d n) : Nonempty (Partition n a) := by
  let c := fun i => a.count i
  let E := middle n a
  let other := 0 < c 4 % n + c 5 % n + E.sum
  have posN : 0 < n := by omega
  obtain ⟨w, hw, hwidth, hfew⟩ := residual_width_even even hn bounds total anc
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

/- EvenReduction -/
section
open SimpleGraph
namespace TwoHams

def SmallEven (n : ℕ) [NeZero n] : Prop :=
  ∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) →
    (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) →
    (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → (smallList n x y z l E).sum=w*n →
    Realizes (Circulant n (jumps w)) (smallList n x y z l E)

def WidthFiveException (n w x y z : ℕ) (E : Multiset ℕ) : Prop :=
  w=5 ∧ E=0 ∧ y=0 ∧ z=1 ∧ n%6=4 ∧ 3*x+5=5*n

structure EvenConstructions (n : ℕ) [NeZero n] : Prop where
  triangles (x h : ℕ) : 2 ≤ h → 3*x+h*n=n.choose 2 - n/2 → MatchedRealizes n (rep x 3+rep h n)
  tail (w h : ℕ) : 2 ≤ w → w ≤ 3 → 1 ≤ h → w+h=n/2-1 → ExtendsCirculant n w (rep h n)
  mixed (w t q r h : ℕ) : 4 ≤ w → w ≤ 8 → 2 ≤ h → w+3*t+4*q+5*r+h=n/2-1 →
    (r=0 ∧ w ≤ 7 ∨ t=0 ∧ q=0) → ¬ (n=26 ∧ w=7 ∧ t=1 ∧ h=2) →
    ExtendsCirculant n w (bulk n t q r h)

theorem partition_budget {n : ℕ} {a : Multiset ℕ} (even : Even n) (hn : 0 < n)
    (total : a.sum=n.choose 2 - n/2) (s : Partition n a) :
    s.w+3*s.t+4*s.q+5*s.r+s.h=n/2-1 := by
  have eq := congrArg Multiset.sum s.split
  simp only [Multiset.sum_add, s.sum_small, bulk, sum_parts, rep, Multiset.sum_replicate,
    smul_eq_mul, total, even_edge_budget even] at eq
  apply Nat.eq_of_mul_eq_mul_right hn
  nlinarith only [eq]

theorem matched_of_even_constructions {n : ℕ} [NeZero n] (even : Even n) (hn : 16 ≤ n)
    (sm : SmallEven n)
    (five : ∀ x b, n%6=4 → 3*x+5=5*n → ExtendsCirculant n 5 b → MatchedRealizes n ((rep x 3+{5})+b))
    (special : n=26 → ∀ x y z E, z≤2 → E.card≤1 → (∀ k∈E, 6≤k ∧ k<n) →
      (smallList n x y z 0 E).sum=7*n → MatchedRealizes n (smallList n x y z 0 E + bulk n 1 0 0 2))
    (build : EvenConstructions n) (a : Multiset ℕ)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2 - n/2)
    (hams : 2 ≤ a.count n) (anc : Ancestor n a) : MatchedRealizes n a := by
  by_cases pure : ∃ x d, a = rep x 3 + rep d n
  · obtain ⟨x,d,rfl⟩ := pure
    apply build.triangles
    · simpa [rep, Multiset.count_replicate, show 3 ≠ n by omega] using hams
    · simpa [rep, Nat.mul_comm] using total
  obtain ⟨s⟩ := msLemma_even even (by omega) bounds total hams anc pure
  have he : ∀ k ∈ middle n a, 6 ≤ k ∧ k < n := fun _ hk => (Multiset.mem_filter.mp hk).2
  have budget := partition_budget even (by omega) total s
  have wr := s.widths
  have wt := s.sum_small
  by_cases tiny : s.w ≤ 3
  · obtain ⟨t,q,r,hh,ll⟩ := s.tiny tiny
    have tail := build.tail s.w s.h wr.1 tiny hh (by omega)
    rw [s.split]
    simp only [bulk,t,q,r,Nat.zero_mul,parts,rep,Multiset.replicate_zero,zero_add]
    apply tail.join_small
    by_cases two : s.w=2
    · have l := s.two two
      simp only [two,l,smallList,rep,Multiset.replicate_one] at wt ⊢
      apply size_two (by omega)
      · intro k hk
        simp only [parts,rep,Multiset.mem_add,Multiset.mem_replicate] at hk
        grind
      · simp only [Multiset.sum_add,Multiset.sum_singleton] at wt ⊢
        omega
    · have three : s.w=3 := by omega
      rw [three] at wt ⊢
      rcases (show s.l=0 ∨ s.l=1 by omega) with l|l <;> rw [l] at wt ⊢
      · exact sm 3 _ _ _ 0 _ (by decide) (by omega) (by omega) (.inl rfl) anc.1 he (by omega) wt
      · exact sm 3 _ _ _ 1 _ (by decide) (by omega) (by omega) (.inr ⟨rfl,rfl⟩) anc.1 he (by omega) wt
  have large : 4 ≤ s.w := by omega
  obtain ⟨hh,l⟩ := s.large large
  have types : s.r=0 ∧ s.w ≤ 7 ∨ s.t=0 ∧ s.q=0 := by
    by_cases few : a.count 5 ≤ 2
    · exact Or.inl ⟨s.types.1 few,s.few_width few⟩
    · exact Or.inr (s.types.2 few)
  by_cases bad26 : n=26 ∧ s.w=7 ∧ s.t=1 ∧ s.h=2
  · obtain ⟨hn26,w7,t1,h2⟩ := bad26
    subst n
    have q0 : s.q=0 := by omega
    have r0 : s.r=0 := by omega
    have few : a.count 5 ≤ 2 := by by_contra! h; have := s.types.2 (by omega); omega
    have count := congrArg (Multiset.count 5) s.split
    simp only [smallList,bulk,parts,rep,Multiset.count_add,Multiset.count_replicate,
      ↓reduceIte] at count
    have special := special rfl s.x s.y s.z (middle 26 a)
      (by omega) anc.1 he (by simpa [w7,l] using wt)
    rw [s.split,l,t1,h2,q0,r0]
    exact special
  have bulkPart := build.mixed _ _ _ _ _ large wr.2 hh budget types bad26
  by_cases bad5 : WidthFiveException n s.w s.x s.y s.z (middle n a)
  · obtain ⟨w5,empty,y0,z1,mod,weight⟩ := bad5
    rw [w5] at bulkPart
    rw [s.split,l,empty,y0,z1]
    simpa [smallList,parts,rep] using five _ _ mod weight bulkPart
  rw [s.split,l]
  apply bulkPart.join_small
  rw [l] at wt
  apply sm _ _ _ _ 0 _ ⟨by omega,wr.2⟩ (by omega) (by omega) (.inl rfl) anc.1 he _ wt
  intro hw empty
  by_contra! h
  have nontri := s.exception hw
  simp only [empty, Multiset.sum_zero, add_zero] at nontri
  simp only [smallList,rep,Multiset.sum_add,sum_parts,Multiset.sum_replicate,smul_eq_mul,
    empty,Nat.zero_mul,add_zero,hw] at wt
  exact bad5 ⟨hw,empty,by omega,by omega,by omega,by omega⟩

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

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1]
  intro n ev hn inst sm bulk pure five special a bounds total hams anc
  apply matched_of_even_constructions ev hn sm five (fun eq x y z E hz hc hb wt => by
    obtain ⟨J,hJ,C,cover,size⟩ := special eq x y z E hz hc hb wt
    refine ⟨J,hJ,C,cover_matching cover,?_⟩
    simpa only [TwoHams.smallList,TwoHams.bulk,parts,rep,Nat.one_mul,Nat.zero_mul] using size)
    _ a bounds total hams anc
  refine ⟨pure,?_,?_⟩
  · intro w h lo hi hh eq
    obtain ⟨J,hJ,sub,C,cover,size⟩ := bulk w 0 0 0 h ⟨lo,by omega⟩ (by omega)
      (Or.inl ⟨hi,rfl,rfl,rfl,hh⟩) (by omega)
    refine ⟨J,hJ,sub,C,cover_matching cover,?_⟩
    exact size.trans (by simp [rep])
  · intro w t q s h lo hi hh eq mode exc
    exact bulk w t q s h ⟨by omega,hi⟩ eq (.inr ⟨lo,hh,mode⟩) exc
