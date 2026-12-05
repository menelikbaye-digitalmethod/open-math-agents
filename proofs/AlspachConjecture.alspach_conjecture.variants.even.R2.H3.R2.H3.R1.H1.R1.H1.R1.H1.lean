import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H1_R1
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


private def graphKeys {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Multiset ℕ :=
  ((Finset.univ : Finset (Fin n)).val.bind fun i =>
    ((Finset.univ : Finset (Fin n)).val.filter (fun j => G.Adj i j)).map
      (fun j => key s(i,j))).dedup

theorem realizes_of_keys {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (rows : List (List (Fin n))) (m : Multiset ℕ)
    (coverage : (family (G:=G) (Table.cycles G rows)).map key = graphKeys G)
    (sizes : ((Table.cycles G rows).map SimpleGraph.Cycle.length : Multiset ℕ) = m) :
    Realizes G m := by
  apply Table.realizes G rows m _ sizes
  intro i j adj
  have hit : key s(i,j) ∈ graphKeys G := by
    apply Multiset.mem_dedup.mpr
    apply Multiset.mem_bind.mpr
    exact ⟨i,by simp,Multiset.mem_map.mpr
      ⟨j,Multiset.mem_filter.mpr ⟨by simp,adj⟩,rfl⟩⟩
  have cnt : (graphKeys G).count (key s(i,j)) = 1 := Multiset.count_eq_one_of_mem (Multiset.nodup_dedup _) hit
  rw [← coverage, Multiset.count_map_eq_count' _ _ key_inj] at cnt
  simpa only [count_family, Multiset.filter_coe, Multiset.coe_card] using cnt

end TwoHams.JGraph.Fast

/- ExceptionalPacking -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private noncomputable def multiplier {n : ℕ} [NeZero n] (S T : Finset ℕ) (k : Fin n)
    (inj : ∀ x y : Fin n, k*x = k*y → x = y)
    (adj : ∀ x y, (Circulant n T).Adj (k*x) (k*y) ↔ (Circulant n S).Adj x y) :
    Circulant n S ≃g Circulant n T where
  toEquiv := Equiv.ofBijective (k*·) (Finite.injective_iff_bijective.mp fun _ _ => inj _ _)
  map_rel_iff' := adj _ _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem pack {n : ℕ} {A B : SimpleGraph (Fin n)} {a b c : Multiset ℕ}
    (disj : ∀ x y, A.Adj x y → ¬ B.Adj x y)
    (ha : Realizes A a) (hb : Realizes B b) (hc : Realizes (A ⊔ B)ᶜ c) :
    Realizes (completeGraph (Fin n)) (a+b+c) := by
  apply join_complement _ hc
  refine join le_sup_left le_sup_right ?_ ha hb
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change A.Adj x y ∨ B.Adj x y at he
    exact ⟨fun hb ha => disj _ _ ha hb, he.resolve_left⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def rows25 : List (List (Fin 25)) :=
  (List.finRange 25).map (fun x => [x,x+3,x+13]) ++
  [[0,11,6,17,22,2,13,24,4,9,14,19,8,3,23,18,7,12,1,21,16,5,10,15,20],
   [0,5,19,24,10,21,7,2,16,11,22,8,13,18,4,15,1,6,20,9,23,12,17,3,14]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private def rows31 : List (List (Fin 31)) :=
  (List.finRange 31).map (fun x => [x,x+5,x+11]) ++
  (List.finRange 31).map (fun x => [x,x+7,x+17]) ++
  [(List.finRange 31).map (9*·), (List.finRange 31).map (13*·)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pack25 {a b : Multiset ℕ}
    (ha : Realizes (Circulant 25 {1,2,3}) a) (hb : Realizes (Circulant 25 {1,2,3,4}) b) :
    Realizes (completeGraph (Fin 25))
      (a+b+(Multiset.replicate 25 3 + Multiset.replicate 2 25)) := by
  let A := Circulant 25 {2,4,6}
  let B := Circulant 25 {1,7,8,9}
  apply pack (A := A) (B := B)
  · dsimp only [A,B]; decide
  · change Realizes (Circulant 25 {2,4,6}) a
    exact relabel (multiplier {1,2,3} {2,4,6} (2 : Fin 25) (by decide) (by decide)) ha
  · change Realizes (Circulant 25 {1,7,8,9}) b
    exact relabel (multiplier {1,2,3,4} {1,7,8,9} (8 : Fin 25) (by decide) (by decide)) hb
  · dsimp only [A,B]
    apply JGraph.Fast.realizes_of_keys _ rows25
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem pack31 {a b : Multiset ℕ}
    (ha : Realizes (Circulant 31 {1,2,3}) a) (hb : Realizes (Circulant 31 {1,2,3,4}) b) :
    Realizes (completeGraph (Fin 31))
      (a+b+(Multiset.replicate 62 3 + Multiset.replicate 2 31)) := by
  let A := Circulant 31 {1,2,3}
  let B := Circulant 31 {4,8,12,15}
  apply pack (A := A) (B := B)
  · dsimp only [A,B]; decide
  · exact ha
  · change Realizes (Circulant 31 {4,8,12,15}) b
    exact relabel (multiplier {1,2,3,4} {4,8,12,15} (4 : Fin 31) (by decide) (by decide)) hb
  · dsimp only [A,B]
    apply JGraph.Fast.realizes_of_keys _ rows31
    · decide +kernel
    · decide +kernel

end TwoHams
end

/- ExceptionalLists -/
section
open SimpleGraph

namespace TwoHams

private theorem sum_lt_of_optional {n : ℕ} {E : Multiset ℕ} (hn : 0 < n)
    (hc : E.card ≤ 1) (hb : ∀ k ∈ E, 6 ≤ k ∧ k < n) : E.sum < n := by
  by_cases hz : E = 0
  · simpa [hz] using hn
  · have hc' : E.card ≠ 0 := by simpa using hz
    obtain ⟨k,rfl⟩ := Multiset.card_eq_one.mp (show E.card = 1 by omega)
    simpa using (hb k (by simp)).2

private theorem peel {n x y z i j w v : ℕ} [NeZero n] (small : SmallConstruction n)
    (hn : 15 ≤ n) (ww : (w = 3 ∧ v = 4) ∨ (w = 4 ∧ v = 3))
    (E : Multiset ℕ) (hc : E.card ≤ 1) (hb : ∀ k ∈ E, 6 ≤ k ∧ k < n)
    (hi : i ≤ x) (hj : j ≤ y) (one : 3*i+4*j = w*n)
    (tot : (smallList n x y z 0 E).sum = 7*n) :
    ∃ a b, smallList n x y z 0 E = a+b ∧
      Realizes (Circulant n (jumps w)) a ∧ Realizes (Circulant n (jumps v)) b := by
  let A := smallList n i j 0 0 0
  let B := smallList n (x-i) (y-j) z 0 E
  have split : smallList n x y z 0 E = A+B := by
    dsimp [A,B,smallList,parts,rep]
    nth_rw 1 [show x = i+(x-i) by omega]
    nth_rw 1 [show y = j+(y-j) by omega]
    simp only [Multiset.replicate_add]
    abel
  have sA : A.sum = w*n := by simpa [A,smallList] using one
  refine ⟨A,B,split,small _ _ _ _ _ (by omega) (by omega) (by omega) (by simp)
    (by simp) (by omega) sA,small _ _ _ _ _ (by omega) (by omega) (by omega) hc hb (by omega) ?_⟩
  rw [split, Multiset.sum_add, sA] at tot
  change B.sum = v*n
  rcases ww with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

private theorem partition_seven {n x y z : ℕ} [NeZero n] (small : SmallConstruction n)
    (order : n = 25 ∨ n = 31) (E : Multiset ℕ) (hz : z ≤ 2)
    (hc : E.card ≤ 1) (hb : ∀ k ∈ E, 6 ≤ k ∧ k < n)
    (tot : (smallList n x y z 0 E).sum = 7*n) :
    ∃ a b, smallList n x y z 0 E = a+b ∧
      Realizes (Circulant n (jumps 3)) a ∧ Realizes (Circulant n (jumps 4)) b := by
  have hn : 15 ≤ n := by omega
  by_cases hx : n ≤ x
  · exact peel small hn (Or.inl ⟨rfl,rfl⟩) E hc hb hx (Nat.zero_le y) (by omega) tot
  by_cases hy : n ≤ y
  · obtain ⟨a,b,hs,ha,hb'⟩ := peel small hn (Or.inr ⟨rfl,rfl⟩) E hc hb
      (Nat.zero_le x) hy (by omega) tot
    exact ⟨b,a,hs.trans (add_comm ..),hb',ha⟩
  have e := sum_lt_of_optional (show 0 < n by omega) hc hb
  have total := tot
  simp [smallList] at total
  rcases order with rfl|rfl
  · exact peel (i := 1) (j := 18) small hn (Or.inl ⟨rfl,rfl⟩) E hc hb
      (by omega) (by omega) (by decide) tot
  · exact peel (i := 3) (j := 21) small hn (Or.inl ⟨rfl,rfl⟩) E hc hb
      (by omega) (by omega) (by decide) tot

theorem specialcase2 {n x y z t : ℕ} [NeZero n] (small : SmallConstruction n)
    (order : (n = 25 ∧ t = 1) ∨ (n = 31 ∧ t = 2)) (E : Multiset ℕ)
    (hz : z ≤ 2) (hc : E.card ≤ 1) (hb : ∀ k ∈ E, 6 ≤ k ∧ k < n)
    (tot : (smallList n x y z 0 E).sum = 7*n) :
    Realizes (completeGraph (Fin n)) (smallList n x y z 0 E + bulk n t 0 0 2) := by
  obtain ⟨a,b,hs,ha,hr⟩ := partition_seven small (by tauto) E hz hc hb tot
  rw [hs]
  have h3 : jumps 3 = {1,2,3} := by decide
  have h4 : jumps 4 = {1,2,3,4} := by decide
  rw [h3] at ha
  rw [h4] at hr
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa [bulk, parts, rep] using pack25 ha hr
  · simpa [bulk, parts, rep] using pack31 ha hr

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

/- TrianglePacking -/
section
open SimpleGraph

namespace TwoHams

private def low (t d : ℕ) : ℕ :=
  if d%2 = 1 then t+(t+1)/2-d/2 else t+2*((t+1)/2)+t/2+1-d/2

private def triple (t d : ℕ) : Finset ℕ := {d,low t d,d+low t d}

private theorem low_bounds {t d : ℕ} (hd : 1 ≤ d ∧ d ≤ t) :
    t < low t d ∧ d+low t d ≤ 3*t+1 := by unfold low; split <;> omega

private theorem triple_disjoint {t i j : ℕ} (hi : 1 ≤ i ∧ i ≤ t) (hj : 1 ≤ j ∧ j ≤ t)
    (hne : i ≠ j) : Disjoint (triple t i) (triple t j) := by
  rw [Finset.disjoint_left]
  intro d h1 h2
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at h1 h2
  by_cases pi : i%2 = 1 <;> by_cases pj : j%2 = 1 <;>
    simp only [low,pi,pj,↓reduceIte] at h1 h2 <;> omega

private theorem triangle_packing {n : ℕ} [NeZero n] (t : ℕ) (room : 2*(3*t+1) < n)
    (i : ℕ) (hi : i ≤ t) :
    ∃ S : Finset ℕ, S.card = 3*i ∧
      (∀ d ∈ S, ∃ j, 1 ≤ j ∧ j ≤ i ∧ d ∈ triple t j) ∧
      Realizes (Circulant n S) (Multiset.replicate (i*n) 3) := by
  induction i with
  | zero =>
    refine ⟨∅,by simp,by simp,?_⟩
    simpa using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ i ih =>
    obtain ⟨S,card,mem,real⟩ := ih (by omega)
    let j := i+1
    have jpos : 1 ≤ j := by dsimp [j]; omega
    have bd := low_bounds ⟨jpos,hi⟩
    have hb (k : ℕ) (kh : 1 ≤ k ∧ k ≤ t) (d : ℕ) (dh : d ∈ triple t k) :
        0 < d ∧ d ≤ 3*t+1 := by
      have := low_bounds kh
      simp only [triple,Finset.mem_insert,Finset.mem_singleton] at dh
      omega
    have disj : Disjoint S (triple t j) := by
      rw [Finset.disjoint_left]
      intro d ds dj
      obtain ⟨k,kpos,ki,dk⟩ := mem d ds
      exact Finset.disjoint_left.mp (triple_disjoint ⟨kpos,by omega⟩ ⟨jpos,hi⟩ (by dsimp [j]; omega)) dk dj
    have short : Short n (S ∪ triple t j) := by
      intro d hd
      rcases Finset.mem_union.mp hd with ds|dj
      · obtain ⟨k,kpos,ki,dk⟩ := mem d ds
        have := hb k ⟨kpos,by omega⟩ d dk
        omega
      · have := hb j ⟨jpos,hi⟩ d dj
        omega
    have one : Realizes (Circulant n (triple t j)) (Multiset.replicate n 3) :=
      additive_triple jpos (by omega) (by omega) (by omega)
    refine ⟨S ∪ triple t j,?_,?_,?_⟩
    · rw [Finset.card_union_of_disjoint disj,card]
      have hcard : (triple t j).card = 3 := by
        unfold triple
        rw [Finset.card_insert_of_notMem,Finset.card_pair (by omega : low t j ≠ j+low t j)]
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      omega
    · intro d hd
      rcases Finset.mem_union.mp hd with ds|dj
      · obtain ⟨k,kpos,ki,dk⟩ := mem d ds
        exact ⟨k,kpos,by omega,dk⟩
      · exact ⟨j,jpos,le_rfl,dj⟩
    · rw [Nat.succ_mul,Multiset.replicate_add]
      exact join_jumps short disj real one

theorem triangles_hams_prime {n : ℕ} [NeZero n] (odd : Odd n) (hp : Nat.Prime n) (hn : 15 ≤ n)
    (x h : ℕ) (hh : 2 ≤ h) (total : 3*x+h*n = n.choose 2) :
    Realizes (completeGraph (Fin n)) (rep x 3 + rep h n) := by
  rw [choose_two_odd odd] at total
  have hdvd : n ∣ 3*x := (Nat.dvd_add_iff_left (dvd_mul_left n h)).mpr
    (total ▸ dvd_mul_right n (n/2))
  have dx := (hp.dvd_mul.mp hdvd).resolve_left (fun hd => by have := Nat.le_of_dvd (by decide) hd; omega)
  obtain ⟨t,rfl⟩ := dx
  have balance : 3*t+h = n/2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < n by omega)
    nlinarith only [total]
  obtain ⟨k,hk⟩ := odd
  obtain ⟨S,card,mem,tri⟩ := triangle_packing (n := n) t (by omega) t le_rfl
  have sub : S ⊆ Finset.Icc 1 (n/2) := by
    intro d ds
    obtain ⟨j,jpos,jt,dj⟩ := mem d ds
    have := low_bounds ⟨jpos,jt⟩
    simp only [triple,Finset.mem_insert,Finset.mem_singleton] at dj
    apply Finset.mem_Icc.mpr
    omega
  have full := complete_by_units (n := n) ⟨k,hk⟩ S sub (fun d hd => by
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    exact (Nat.coprime_of_lt_prime (by omega) (by omega) hp).symm) tri
  rwa [card,show n/2-3*t = h by omega,Nat.mul_comm t n] at full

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

/- Round1Reduction -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Exceptional (n w t h : ℕ) : Prop :=
  w = 7 ∧ h = 2 ∧ ((n = 25 ∧ t = 1) ∨ (n = 31 ∧ t = 2))

structure Constructions (n : ℕ) [NeZero n] : Prop where
  triangles : ¬ n.Prime → ∀ (x h : ℕ), 2 ≤ h → 3*x+h*n = n.choose 2 →
    Realizes (completeGraph (Fin n)) (rep x 3 + rep h n)
  sizeTwo (m : Multiset ℕ) : (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → m.sum = n →
    Realizes (Circulant n (jumps 2)) (m + {n})
  sizeThreeHam (x y z : ℕ) (E : Multiset ℕ) :
    E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) →
    (smallList n x y z 1 E).sum = 3*n →
    Realizes (Circulant n (jumps 3)) (smallList n x y z 1 E)
  small : SmallConstruction n
  pairs : ¬ n.Prime → ConsecutivePairs n
  threesFours (w t q h : ℕ) : 4 ≤ w → w ≤ 7 → 2 ≤ h →
    w+3*t+4*q+h = n/2 → (0 < t ∨ ¬ n.Prime) → ¬ Exceptional n w t h →
    Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h)
  fives (w r h : ℕ) : 4 ≤ w → w ≤ 8 → 2 ≤ h → w+5*r+h = n/2 → (0 < r ∨ ¬ n.Prime) →
    Realizes (Circulant n (jumps w))ᶜ (bulk n 0 0 r h)

private theorem small_bounds {n x y z : ℕ} {E : Multiset ℕ} (hn : 15 ≤ n)
    (he : ∀ k ∈ E, 6 ≤ k ∧ k < n) :
    ∀ k ∈ parts x y z + E, 3 ≤ k ∧ k ≤ n := by
  intro k hk
  simp only [parts, rep, Multiset.mem_add, Multiset.mem_replicate] at hk
  grind

set_option maxHeartbeats 1000000 in
theorem of_constructions (n : ℕ) (odd : Odd n) (hn : 15 ≤ n)
    (build : ∀ [NeZero n], Constructions n) (a : Multiset ℕ)
    (bounds : ∀ x ∈ a, 3 ≤ x ∧ x ≤ n) (total : a.sum = n.choose 2)
    (hams : 2 ≤ a.count n) (anc : Ancestor n a) :
    ∃ C : Multiset (Cycle (completeGraph (Fin n))),
      IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a := by
  let : NeZero n := ⟨by omega⟩
  suffices H : Realizes (completeGraph (Fin n)) a by
    unfold Realizes at H
    convert H using 0
    congr!
  by_cases pure : ∃ x d, a = rep x 3 + rep d n
  · obtain ⟨x,d,rfl⟩ := pure
    have solve : 2 ≤ d → 3*x+d*n = n.choose 2 →
        Realizes (completeGraph (Fin n)) (rep x 3 + rep d n) := by
      by_cases hp : n.Prime
      · exact triangles_hams_prime odd hp hn x d
      · exact build.triangles hp x d
    apply solve
    · simpa [rep, Multiset.count_replicate, show 3 ≠ n by omega] using hams
    · simpa [rep, Nat.mul_comm] using total
  obtain ⟨s⟩ := msLemma odd hn bounds total hams anc pure
  have he : ∀ k ∈ middle n a, 6 ≤ k ∧ k < n := fun _ hk => (Multiset.mem_filter.mp hk).2
  have widthEq : s.w + 3*s.t + 4*s.q + 5*s.r + s.h = n/2 := by
    have eq := congrArg Multiset.sum s.split
    simp only [Multiset.sum_add, s.sum_small, bulk, sum_parts, rep, Multiset.sum_replicate,
      smul_eq_mul, total, choose_two_odd odd] at eq
    apply Nat.eq_of_mul_eq_mul_right (show 0 < n by omega)
    nlinarith only [eq]
  have wr := s.widths
  have sizeN : 2*s.w+1 ≤ n := by obtain ⟨k,hk⟩ := odd; omega
  have target := s.sum_small
  refine s.split.symm ▸ ?_
  by_cases tiny : s.w ≤ 3
  · obtain ⟨t,q,r,hh,ll⟩ := s.tiny tiny
    apply join_complement (G := Circulant n (jumps s.w))
    · by_cases two : s.w = 2
      · have l := s.two two
        simp only [two, l, smallList, rep, Multiset.replicate_one] at target ⊢
        apply build.sizeTwo _ (small_bounds hn he)
        simpa using (show (parts s.x s.y s.z + middle n a).sum = n by
          simp only [Multiset.sum_add, Multiset.sum_singleton] at target ⊢; omega)
      · have three : s.w = 3 := by omega
        rw [three] at target ⊢
        rcases (show s.l = 0 ∨ s.l = 1 by omega) with l|l <;> rw [l] at target ⊢
        · exact build.small _ _ _ _ _ (by decide) (by decide) (by omega) anc.1 he (by omega) target
        · exact build.sizeThreeHam _ _ _ _ anc.1 he target
    · simp only [bulk, t, q, r, Nat.zero_mul, parts, rep, Multiset.replicate_zero, zero_add]
      have smallJumps : jumps s.w = Finset.Icc 1 s.w := if_neg (by omega)
      rw [smallJumps]
      by_cases hp : n.Prime
      · exact hamTail_prime odd hp (by omega)
      · exact hamTail_of_pairs odd (build.pairs hp) (by omega)
  · have large : 4 ≤ s.w := by omega
    obtain ⟨hh,l⟩ := s.large large
    rw [l] at target ⊢
    have small := build.small _ _ _ _ _ (by omega) wr.2 sizeN anc.1 he s.exception target
    by_cases few : a.count 5 ≤ 2
    · have r := s.types.1 few
      rw [r]
      by_cases exc : Exceptional n s.w s.t s.h
      · obtain ⟨w,h,nt⟩ := exc
        have q : s.q = 0 := by rcases nt with ⟨hn',ht⟩|⟨hn',ht⟩ <;> omega
        rw [q,h]
        refine specialcase2 build.small nt _ ?_ anc.1 he (by simpa [w] using target)
        · have hit := congrArg (Multiset.count 5) s.split
          simp only [smallList, bulk, parts, rep, Multiset.count_add, Multiset.count_replicate,
            ↓reduceIte] at hit
          omega
      · apply join_complement small
        by_cases known : s.t = 0 ∧ n.Prime
        · obtain ⟨t,hp⟩ := known
          rw [t]
          exact prime_square_complement odd hp large hh (by omega)
        · exact build.threesFours _ _ _ _ large (s.few_width few) hh (by omega)
            (by by_cases hp : n.Prime; exact Or.inl (Nat.pos_of_ne_zero fun hz => known ⟨hz,hp⟩); exact Or.inr hp) exc
    · obtain ⟨t,q⟩ := s.types.2 few
      rw [t,q]
      apply join_complement small
      by_cases known : s.r = 0 ∧ n.Prime
      · obtain ⟨r,hp⟩ := known
        rw [r]
        exact prime_square_complement odd hp large hh (by omega)
      · exact build.fives _ _ _ large wr.2 hh (by omega)
          (by by_cases hp : n.Prime; exact Or.inl (Nat.pos_of_ne_zero fun hz => known ⟨hz,hp⟩); exact Or.inr hp)

theorem alspach_ancestor_two_hams_of_constructions
    (remaining : ∀ n, Odd n → 15 ≤ n → ∀ [NeZero n], Constructions n) :
    ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ a : Multiset ℕ,
      (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 → 2 ≤ a.count n →
      ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
      ∃ C : Multiset (Cycle (completeGraph (Fin n))),
        IsCycleDecomposition (completeGraph (Fin n)) C ∧ lengths C = a :=
  fun n ho hn => of_constructions n ho hn (remaining n ho hn)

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


open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H1_R1.H1]
  intro n odd hn inst mix fives small pairs triangles a ha ht hh anc
  apply of_constructions n odd hn ?_ a ha ht hh anc
  intro _
  exact {
    pairs := fun _ => pairs
    small := fun w x y z E lo hi room => small w x y z 0 E ⟨lo,hi⟩ room (.inl rfl)
    sizeThreeHam := fun x y z E hc hb ht =>
      small 3 x y z 1 E ⟨by decide,by decide⟩ (by omega) (.inr ⟨rfl,rfl⟩) hc hb (by omega) ht
    sizeTwo := size_two (by omega)
    threesFours := fun w t q h lo hi hh eq _ ex =>
      mix (pairs) w t q h lo (by omega) hh eq ex (by omega)
    fives := fun w r h lo hi hh eq _ => fives (pairs) w r h lo hi hh eq
    triangles := fun _ => triangles }

