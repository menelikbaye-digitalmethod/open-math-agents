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
namespace TwoHams
def Exceptional (n w t h : ℕ) : Prop :=
  w = 7 ∧ h = 2 ∧ ((n = 25 ∧ t = 1) ∨ (n = 31 ∧ t = 2))
end TwoHams
end

/- VertexTriangles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

structure VertexTriple (V : Type*) where
  a : V
  b : V
  c : V

namespace VertexTriple

variable {V : Type*} [DecidableEq V]

def edges (r : VertexTriple V) : List (Sym2 V) := [s(r.a,r.b),s(r.b,r.c),s(r.c,r.a)]

def valid (G : SimpleGraph V) (r : VertexTriple V) := G.Adj r.a r.b ∧ G.Adj r.b r.c ∧ G.Adj r.c r.a

instance (G : SimpleGraph V) [DecidableRel G.Adj] (r : VertexTriple V) : Decidable (valid G r) := by
  unfold valid; infer_instance

private def cycle {G : SimpleGraph V} (r : VertexTriple V) (h : valid G r) : Cycle G where
  base := r.a
  walk := .cons h.1 (.cons h.2.1 (.cons h.2.2 .nil))
  isCycle := by
    have a := h.1.ne
    have b := h.2.1.ne
    have c := h.2.2.ne
    rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
    change [r.b,r.c,r.a].Nodup ∧ 3≤3
    simp_all [ne_comm]

theorem realizes [Fintype V] (G : SimpleGraph V) (L : List (VertexTriple V))
    (good : ∀ r ∈ L, valid G r)
    (cover : ∀ x y, G.Adj x y → (L.countP fun r => s(x,y) ∈ r.edges) = 1) :
    Realizes G (rep L.length 3) := by
  classical
  have assemble (R : List (VertexTriple V)) (hr : ∀ r ∈ R, valid G r) :
      ∃ C : Multiset (Cycle G), lengths C = rep R.length 3 ∧ ∀ e : Sym2 V,
      (C.filter fun c => e ∈ c.edges).card = R.countP (fun r => e ∈ r.edges) := by
    induction R with
    | nil => exact ⟨0,rfl,by simp⟩
    | cons r R ih =>
      obtain ⟨C,size,counts⟩ := ih (fun v hv => hr v (List.mem_cons_of_mem _ hv))
      let c := r.cycle (hr _ List.mem_cons_self)
      refine ⟨c ::ₘ C,?_,?_⟩
      · rw [lengths,Multiset.map_cons]
        change c.length ::ₘ lengths C = _
        rw [size,List.length_cons]
        unfold rep
        rw [Multiset.replicate_succ]
        rfl
      · intro e
        have eq : c.edges=r.edges := rfl
        by_cases hit : e ∈ r.edges <;> simp [eq,hit,counts]
  obtain ⟨C,size,counts⟩ := assemble L good
  refine ⟨C,?_,size⟩
  intro e he
  rw [counts]
  induction e using Sym2.ind with
  | h x y => exact cover x y (mem_edgeFinset.mp he)

end VertexTriple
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

/- VertexMasks -/
section
open SimpleGraph

namespace TwoHams.VertexTriple

private def code {n : ℕ} (p : Fin n × Fin n) := p.1.val*n+p.2.val

private theorem code_inj {n : ℕ} : Function.Injective (@code n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change a.val*n+b.val=c.val*n+d.val at h
  have eq := congrArg (· % n) h
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt b.isLt,Nat.mod_eq_of_lt d.isLt] at eq
  have bv : b=d := Fin.ext eq
  subst d
  have av : a=c := Fin.ext (Nat.eq_of_mul_eq_mul_right (by have := a.isLt; omega) (Nat.add_right_cancel h))
  exact Prod.ext av rfl

private def edgeCode {n : ℕ} (e : Sym2 (Fin n)) := code (e.inf,e.sup)

private theorem edge_inj {n : ℕ} : Function.Injective (@edgeCode n) := by
  intro a b h
  have eq := code_inj h
  exact Sym2.inf_eq_inf_and_sup_eq_sup.mp ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩

def targets {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  (((List.finRange n).product (List.finRange n)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).map code

def codes {n : ℕ} (r : VertexTriple (Fin n)) := r.edges.map edgeCode

private theorem count_covered {α : Type*} (f : α → List ℕ) (R : List α)
    (nd : (R.flatMap f).Nodup) (e : ℕ) (hit : e ∈ R.flatMap f) :
    (R.countP fun r => e ∈ f r) = 1 := by
  induction R with
  | nil => simp at hit
  | cons r R ih =>
    rw [List.flatMap_cons,List.nodup_append'] at nd
    rw [List.flatMap_cons,List.mem_append] at hit
    by_cases yes : e ∈ f r
    · have none : ∀ a ∈ R, e ∉ f a := fun a ha h => nd.2.2 yes (List.mem_flatMap.mpr ⟨a,ha,h⟩)
      simp [yes,List.countP_eq_zero.mpr (by simpa using none : ∀ a ∈ R, ¬ decide (e ∈ f a) = true)]
    · simp [yes,ih nd.2.1 (hit.resolve_left yes)]

theorem realizes_checked {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : List (VertexTriple (Fin n))) (good : ∀ r ∈ R, valid G r)
    (test : sameLabels (R.flatMap codes) (targets G)) : Realizes G (rep R.length 3) := by
  let E := targets G
  have nd : E.Nodup := ((List.nodup_finRange n).product (List.nodup_finRange n)).filter _ |>.map code_inj
  have equal : (R.flatMap codes).toFinset = E.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,E]
  have card : (R.flatMap codes).toFinset.card = (R.flatMap codes).length := by
    rw [equal,List.toFinset_card_of_nodup nd,test.2]
  have nodup : (R.flatMap codes).Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp card
  apply realizes G R good
  intro u v h
  have ordered (x y : Fin n) (xy : x<y) (a : G.Adj x y) : edgeCode s(x,y) ∈ E := by
    apply List.mem_map.mpr
    refine ⟨(x,y),?_,?_⟩
    · simp [List.mem_filter,xy,a]
    · simp [edgeCode,inf_eq_left.mpr xy.le,sup_eq_right.mpr xy.le]
  have target : edgeCode s(u,v) ∈ E := by
    rcases lt_or_gt_of_ne h.ne with lt|lt
    · exact ordered u v lt h
    · rw [Sym2.eq_swap]; exact ordered v u lt h.symm
  have hit : edgeCode s(u,v) ∈ R.flatMap codes :=
    List.mem_toFinset.mp (equal ▸ List.mem_toFinset.mpr target)
  have eq (r : VertexTriple (Fin n)) : edgeCode s(u,v) ∈ codes r ↔ s(u,v) ∈ r.edges := by
    simp [codes,edge_inj.eq_iff]
  simpa only [eq] using count_covered codes R nodup _ hit

end TwoHams.VertexTriple
end

/- DenseTables -/
section
open SimpleGraph
namespace TwoHams

local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem dense15 : Realizes (completeGraph (Fin 15)) (rep 25 3 + rep 2 15) := by
  let rows : List (VertexTriple (Fin 15)) := [
    ⟨0,3,9⟩, ⟨0,4,8⟩, ⟨0,5,10⟩, ⟨0,6,12⟩, ⟨0,7,11⟩, ⟨1,4,9⟩,
    ⟨1,5,12⟩, ⟨1,6,13⟩, ⟨1,7,10⟩, ⟨1,8,11⟩, ⟨2,5,11⟩, ⟨2,6,10⟩,
    ⟨2,7,14⟩, ⟨2,8,13⟩, ⟨2,9,12⟩, ⟨3,6,11⟩, ⟨3,7,13⟩, ⟨3,8,12⟩,
    ⟨3,10,14⟩, ⟨4,7,12⟩, ⟨4,10,13⟩, ⟨4,11,14⟩, ⟨5,8,14⟩, ⟨5,9,13⟩,
    ⟨6,9,14⟩]
  have base := VertexTriple.realizes_checked (Circulant 15 (Finset.Icc 3 (15/2))) rows (by decide +kernel) (by decide +kernel)
  have two := coprime_hams (n:=15) (Finset.Icc 1 2) (by unfold Short; decide) (by decide)
  rw [complement_interval 2 (by decide)] at base
  have both := join_complement two base
  simpa only [show rows.length=25 by decide,show (Finset.Icc 1 2).card=2 by decide,rep,add_comm] using both

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem dense27 : Realizes (completeGraph (Fin 27)) (rep 99 3 + rep 2 27) := by
  let rows : List (VertexTriple (Fin 27)) := [
    ⟨0,3,9⟩, ⟨0,4,10⟩, ⟨0,5,12⟩, ⟨0,6,19⟩, ⟨0,7,22⟩, ⟨0,8,14⟩,
    ⟨0,11,24⟩, ⟨0,13,16⟩, ⟨0,15,23⟩, ⟨0,17,20⟩, ⟨0,18,21⟩, ⟨1,4,14⟩,
    ⟨1,5,17⟩, ⟨1,6,25⟩, ⟨1,7,24⟩, ⟨1,8,13⟩, ⟨1,9,15⟩, ⟨1,10,19⟩,
    ⟨1,11,23⟩, ⟨1,12,20⟩, ⟨1,16,21⟩, ⟨1,18,22⟩, ⟨2,5,8⟩, ⟨2,6,23⟩,
    ⟨2,7,16⟩, ⟨2,9,26⟩, ⟨2,10,21⟩, ⟨2,11,20⟩, ⟨2,12,22⟩, ⟨2,13,24⟩,
    ⟨2,14,19⟩, ⟨2,15,18⟩, ⟨2,17,25⟩, ⟨3,6,24⟩, ⟨3,7,21⟩, ⟨3,8,17⟩,
    ⟨3,10,25⟩, ⟨3,11,19⟩, ⟨3,12,16⟩, ⟨3,13,20⟩, ⟨3,14,22⟩, ⟨3,15,26⟩,
    ⟨3,18,23⟩, ⟨4,7,18⟩, ⟨4,8,25⟩, ⟨4,9,16⟩, ⟨4,11,21⟩, ⟨4,12,23⟩,
    ⟨4,13,22⟩, ⟨4,15,20⟩, ⟨4,17,24⟩, ⟨4,19,26⟩, ⟨5,9,24⟩, ⟨5,10,20⟩,
    ⟨5,11,15⟩, ⟨5,13,21⟩, ⟨5,14,25⟩, ⟨5,16,23⟩, ⟨5,18,26⟩, ⟨5,19,22⟩,
    ⟨6,9,20⟩, ⟨6,10,16⟩, ⟨6,11,22⟩, ⟨6,12,15⟩, ⟨6,13,26⟩, ⟨6,14,18⟩,
    ⟨6,17,21⟩, ⟨7,10,15⟩, ⟨7,11,26⟩, ⟨7,12,19⟩, ⟨7,13,17⟩, ⟨7,14,23⟩,
    ⟨7,20,25⟩, ⟨8,11,18⟩, ⟨8,12,24⟩, ⟨8,15,22⟩, ⟨8,16,20⟩, ⟨8,19,23⟩,
    ⟨8,21,26⟩, ⟨9,12,18⟩, ⟨9,13,19⟩, ⟨9,14,21⟩, ⟨9,17,23⟩, ⟨9,22,25⟩,
    ⟨10,13,23⟩, ⟨10,14,26⟩, ⟨10,17,22⟩, ⟨10,18,24⟩, ⟨11,14,17⟩, ⟨11,16,25⟩,
    ⟨12,17,26⟩, ⟨12,21,25⟩, ⟨13,18,25⟩, ⟨14,20,24⟩, ⟨15,19,25⟩, ⟨15,21,24⟩,
    ⟨16,19,24⟩, ⟨16,22,26⟩, ⟨20,23,26⟩]
  have base := VertexTriple.realizes_checked (Circulant 27 (Finset.Icc 3 (27/2))) rows (by decide +kernel) (by decide +kernel)
  have two := coprime_hams (n:=27) (Finset.Icc 1 2) (by unfold Short; decide) (by decide)
  rw [complement_interval 2 (by decide)] at base
  have both := join_complement two base
  simpa only [show rows.length=99 by decide,show (Finset.Icc 1 2).card=2 by decide,rep,add_comm] using both

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem dense33 : Realizes (completeGraph (Fin 33)) (rep 154 3 + rep 2 33) := by
  let rows : List (VertexTriple (Fin 33)) := [
    ⟨0,3,21⟩, ⟨0,4,12⟩, ⟨0,5,17⟩, ⟨0,6,9⟩, ⟨0,7,24⟩, ⟨0,8,28⟩,
    ⟨0,10,14⟩, ⟨0,11,22⟩, ⟨0,13,20⟩, ⟨0,15,27⟩, ⟨0,16,19⟩, ⟨0,18,25⟩,
    ⟨0,23,30⟩, ⟨0,26,29⟩, ⟨1,4,29⟩, ⟨1,5,24⟩, ⟨1,6,14⟩, ⟨1,7,31⟩,
    ⟨1,8,11⟩, ⟨1,9,25⟩, ⟨1,10,17⟩, ⟨1,12,27⟩, ⟨1,13,18⟩, ⟨1,15,21⟩,
    ⟨1,16,23⟩, ⟨1,19,28⟩, ⟨1,20,30⟩, ⟨1,22,26⟩, ⟨2,5,14⟩, ⟨2,6,29⟩,
    ⟨2,7,23⟩, ⟨2,8,21⟩, ⟨2,9,22⟩, ⟨2,10,26⟩, ⟨2,11,18⟩, ⟨2,12,16⟩,
    ⟨2,13,30⟩, ⟨2,15,31⟩, ⟨2,17,32⟩, ⟨2,19,24⟩, ⟨2,20,27⟩, ⟨2,25,28⟩,
    ⟨3,6,13⟩, ⟨3,7,16⟩, ⟨3,8,18⟩, ⟨3,9,31⟩, ⟨3,10,15⟩, ⟨3,11,29⟩,
    ⟨3,12,20⟩, ⟨3,14,25⟩, ⟨3,17,26⟩, ⟨3,19,30⟩, ⟨3,22,32⟩, ⟨3,23,28⟩,
    ⟨3,24,27⟩, ⟨4,7,11⟩, ⟨4,8,27⟩, ⟨4,9,17⟩, ⟨4,10,23⟩, ⟨4,13,21⟩,
    ⟨4,14,28⟩, ⟨4,15,30⟩, ⟨4,16,22⟩, ⟨4,18,31⟩, ⟨4,19,26⟩, ⟨4,20,24⟩,
    ⟨4,25,32⟩, ⟨5,8,22⟩, ⟨5,9,28⟩, ⟨5,10,20⟩, ⟨5,11,26⟩, ⟨5,12,23⟩,
    ⟨5,13,31⟩, ⟨5,15,19⟩, ⟨5,16,27⟩, ⟨5,18,30⟩, ⟨5,21,32⟩, ⟨5,25,29⟩,
    ⟨6,10,18⟩, ⟨6,11,19⟩, ⟨6,12,30⟩, ⟨6,15,25⟩, ⟨6,16,20⟩, ⟨6,17,28⟩,
    ⟨6,21,24⟩, ⟨6,22,27⟩, ⟨6,23,32⟩, ⟨6,26,31⟩, ⟨7,10,29⟩, ⟨7,12,15⟩,
    ⟨7,13,17⟩, ⟨7,14,22⟩, ⟨7,18,21⟩, ⟨7,19,27⟩, ⟨7,20,26⟩, ⟨7,25,30⟩,
    ⟨7,28,32⟩, ⟨8,12,31⟩, ⟨8,13,24⟩, ⟨8,14,30⟩, ⟨8,15,26⟩, ⟨8,16,29⟩,
    ⟨8,17,23⟩, ⟨8,19,25⟩, ⟨8,20,32⟩, ⟨9,12,18⟩, ⟨9,13,26⟩, ⟨9,14,20⟩,
    ⟨9,15,29⟩, ⟨9,16,24⟩, ⟨9,19,23⟩, ⟨9,21,30⟩, ⟨9,27,32⟩, ⟨10,13,28⟩,
    ⟨10,16,32⟩, ⟨10,19,31⟩, ⟨10,21,27⟩, ⟨10,22,25⟩, ⟨10,24,30⟩, ⟨11,14,32⟩,
    ⟨11,15,23⟩, ⟨11,16,28⟩, ⟨11,17,20⟩, ⟨11,21,25⟩, ⟨11,24,31⟩, ⟨11,27,30⟩,
    ⟨12,17,25⟩, ⟨12,19,22⟩, ⟨12,21,28⟩, ⟨12,24,29⟩, ⟨12,26,32⟩, ⟨13,16,25⟩,
    ⟨13,19,32⟩, ⟨13,22,29⟩, ⟨13,23,27⟩, ⟨14,17,24⟩, ⟨14,18,27⟩, ⟨14,19,29⟩,
    ⟨14,21,26⟩, ⟨14,23,31⟩, ⟨15,18,22⟩, ⟨15,20,28⟩, ⟨15,24,32⟩, ⟨16,21,31⟩,
    ⟨16,26,30⟩, ⟨17,21,29⟩, ⟨17,22,30⟩, ⟨17,27,31⟩, ⟨18,23,26⟩, ⟨18,24,28⟩,
    ⟨18,29,32⟩, ⟨20,23,29⟩, ⟨20,25,31⟩, ⟨22,28,31⟩]
  have base := VertexTriple.realizes_checked (Circulant 33 (Finset.Icc 3 (33/2))) rows (by decide +kernel) (by decide +kernel)
  have two := coprime_hams (n:=33) (Finset.Icc 1 2) (by unfold Short; decide) (by decide)
  rw [complement_interval 2 (by decide)] at base
  have both := join_complement two base
  simpa only [show rows.length=154 by decide,show (Finset.Icc 1 2).card=2 by decide,rep,add_comm] using both

end TwoHams
end

/- ShortTriangleOrbit -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

theorem short_triangle_orbit {n k : ℕ} [NeZero n] (order : n = 3*k) (hk : 0 < k) :
    Realizes (Circulant n {k}) (rep k 3) := by
  classical
  let v (t : Fin k) (j : ℕ) : Fin n := ↑(t.val+j*k)
  have val (t : Fin k) (j : ℕ) (hj : j < 3) : (v t j).val = t.val+j*k := by
    change (t.val+j*k)%n = _
    apply Nat.mod_eq_of_lt
    have hi := t.isLt
    interval_cases j <;> omega
  have next (t : Fin k) (j : ℕ) : v t (j+1) = v t j + (k : Fin n) := by
    simp [v,Nat.succ_mul,add_assoc]
  have close (t : Fin k) : v t 3 = v t 0 := by
    simp [v,← order]
  have short : Short n {k} := by
    intro d hd
    obtain rfl := Finset.mem_singleton.mp hd
    omega
  have adj (t : Fin k) (j : ℕ) : (Circulant n {k}).Adj (v t j) (v t (j+1)) :=
    (circulant_edge_iff short s(v t j,v t (j+1))).mpr ⟨k,by simp,v t j,by rw [next]; rfl⟩
  let cycle (t : Fin k) : Cycle (Circulant n {k}) := {
    base := v t 0
    walk := .cons (adj t 0) (.cons (adj t 1) (.cons (close t ▸ adj t 2) .nil))
    isCycle := by
      have a := (adj t 0).ne
      have b := (adj t 1).ne
      have c : v t 2 ≠ v t 0 := close t ▸ (adj t 2).ne
      rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
      change [v t 1,v t 2,v t 0].Nodup ∧ 3 ≤ 3
      simp_all [ne_comm] }
  have incident (p : Fin n) (t : Fin k) :
      stepEdge p k ∈ (cycle t).edges ↔ ∃ j < 3, p = v t j := by
    have step (j : ℕ) : s(v t j,v t (j+1)) = stepEdge (v t j) k := by rw [next]; rfl
    have last := step 2
    rw [show 2+1 = 3 by decide,close] at last
    change stepEdge p k ∈ [s(v t 0,v t 1),s(v t 1,v t 2),s(v t 2,v t 0)] ↔ _
    simp only [List.mem_cons,List.not_mem_nil,or_false,step 0,step 1,last]
    have unique (q : Fin n) : stepEdge p k = stepEdge q k ↔ p = q :=
      ⟨fun e => (step_unique (short k (by simp)) (short k (by simp)) e).1,fun e => e ▸ rfl⟩
    simp only [unique]
    constructor
    · rintro (e|e|e)
      · exact ⟨0,by decide,e⟩
      · exact ⟨1,by decide,e⟩
      · exact ⟨2,by decide,e⟩
    · rintro ⟨j,hj,e⟩
      interval_cases j <;> tauto
  refine ⟨Finset.univ.val.map cycle,?_,?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short _).mp (mem_edgeFinset.mp he)
    have eq : d = k := Finset.mem_singleton.mp hd
    subst d
    rw [Multiset.filter_map,Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,incident]
    have bound : p.val/k < 3 := (Nat.div_lt_iff_lt_mul hk).mpr (by simpa only [← order] using p.isLt)
    refine ⟨⟨p.val%k,Nat.mod_lt _ hk⟩,⟨p.val/k,bound,Fin.ext ?_⟩,?_⟩
    · rw [val _ _ bound,Nat.mul_comm (p.val/k),Nat.mod_add_div]
    · rintro u ⟨j,hj,eq⟩
      apply Fin.ext
      rw [eq,val u j hj]
      simp [Nat.mod_eq_of_lt u.isLt]
  · simp [lengths,Function.comp_def,cycle,SimpleGraph.Cycle.length,rep]
    rfl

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

theorem short_triangles_hams_of_pairs {n k : ℕ} [NeZero n] (odd : Odd n)
    (order : n = 3*k) (pairs : ConsecutivePairs n) :
    Realizes (completeGraph (Fin n)) (rep k 3 + rep (n/2-1) n) := by
  obtain ⟨a,ha⟩ := odd
  have hk : 0 < k := by omega
  have first := short_triangle_orbit order hk
  have even := even_interval_hams pairs 0 (k/2) (by omega)
  have union : {k} ∪ Finset.Icc (0+1) (0+2*(k/2)) = Finset.Icc 1 k := by
    ext x
    simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_Icc]
    omega
  have disj : Disjoint {k} (Finset.Icc (0+1) (0+2*(k/2))) := by
    rw [Finset.disjoint_singleton_left,Finset.mem_Icc]; omega
  have short : Short n (Finset.Icc 1 k) := by
    intro x hx
    have := Finset.mem_Icc.mp hx
    omega
  have base := join_jumps (union.symm ▸ short) disj first even
  rw [union] at base
  have tail := hamTail_of_pairs ⟨a,ha⟩ pairs (w := k) (h := n/2-k) (by omega)
  have full := join_complement base tail
  rwa [add_assoc, rep, rep, ← Multiset.replicate_add,
    show 2*(k/2)+(n/2-k) = n/2-1 by omega] at full

theorem triangles_from_complements {n : ℕ} [NeZero n] (odd : Odd n) (hn : 15 ≤ n)
    (pairs : ConsecutivePairs n)
    (base : ∀ w a, (w=4 ∨ w=6) → 3*a=w*n →
      Realizes (Circulant n (jumps w)) (rep a 3 + rep 0 n))
    (three : ∀ x, 3*x+ n = 3*n →
      Realizes (Circulant n (jumps 3)) (rep x 3 + {n}))
    (comp : ∀ w t h, (w=4 ∨ w=6) → 2 ≤ h → w+3*t+h = n/2 →
      Realizes (Circulant n (jumps w))ᶜ (rep (t*n) 3 + rep h n))
    (dense : ∀ x, 3 ∣ n → 3*x+2*n = n.choose 2 →
      Realizes (completeGraph (Fin n)) (rep x 3 + rep 2 n))
    (x h : ℕ) (hh : 2 ≤ h) (total : 3*x+h*n = n.choose 2) :
    Realizes (completeGraph (Fin n)) (rep x 3 + rep h n) := by
  have eq := total
  rw [choose_two_odd odd] at eq
  let s := n/2-h
  have balance : 3*x = s*n := by
    have le : h ≤ n/2 := by by_contra! bad; nlinarith [Nat.mul_le_mul_right n bad]
    dsimp [s]
    rw [Nat.sub_mul,Nat.mul_comm (n/2) n]; omega
  have units : s+h = n/2 := by
    dsimp [s]
    by_cases le : h ≤ n/2
    · omega
    · have z : n/2-h = 0 := by omega
      dsimp [s] at balance
      rw [z, Nat.zero_mul] at balance
      nlinarith
  have append (w a t l : ℕ) (width : w=4 ∨ w=6) (ha : Realizes (Circulant n (jumps w)) (rep a 3 + rep l n))
      (hb : w+3*t+(h-l) = n/2) (hl : 2 ≤ h-l) (split : a+t*n=x) :
      Realizes (completeGraph (Fin n)) (rep x 3 + rep h n) := by
    have both := join_complement ha (comp w t (h-l) width hl hb)
    have hl' : l+(h-l)=h := by omega
    rw [show rep a 3 + rep l n + (rep (t*n) 3 + rep (h-l) n) =
      (rep a 3 + rep (t*n) 3) + (rep l n + rep (h-l) n) by ac_rfl] at both
    simpa only [rep,← Multiset.replicate_add,split,hl'] using both
  by_cases tiny : s = 0 ∨ s = 3
  · rcases tiny with z|z
    · have xx : x=0 := by simpa [z] using balance
      have g : Circulant n (Finset.Icc 1 0) = ⊥ := by ext; simp [Circulant]
      have tail := hamTail_of_pairs odd pairs (w:=0) (h:=h) (by omega)
      rw [g,compl_bot] at tail
      simpa [xx,rep,completeGraph_eq_top] using tail
    · have xx : x=n := by rw [z] at balance; omega
      have a := additive_triple (n:=n) (a:=1) (b:=2) (by decide) (by decide) (by decide) (by omega)
      have same : ({1,2,1+2} : Finset ℕ) = Finset.Icc 1 3 := by decide
      rw [same] at a
      simpa only [xx,rep] using join_complement a (hamTail_of_pairs odd pairs (w:=3) (h:=h) (by omega))
  have div3 (r : ℕ) (hr : r=s%3) : r*n % 3 = 0 := by
    have z := congrArg (· % 3) balance
    subst r
    rw [Nat.mod_mul_mod]
    simpa using z.symm
  let t := s/3
  have modEq : s=3*t+s%3 := by dsimp [t]; omega
  rcases (show s%3=0 ∨ s%3=1 ∨ s%3=2 by omega) with r|r|r
  · have st : s=6+3*(t-2) := by omega
    have mul := congrArg (· * n) st
    have split : 2*n+(t-2)*n=x := by nlinarith only [balance,mul]
    exact append 6 (2*n) (t-2) 0 (Or.inr rfl) (base _ _ (Or.inr rfl) (by ring))
      (by omega) (by omega) split
  · have dn := div3 1 r.symm
    have ord : n=3*(n/3) := by simp at dn; omega
    by_cases one : s=1
    · have xx : x=n/3 := by rw [one,one_mul] at balance; omega
      simpa only [xx,show h=n/2-1 by omega] using short_triangles_hams_of_pairs odd ord pairs
    have st : s=4+3*(t-1) := by omega
    have mul := congrArg (· * n) st
    apply append 4 (4*(n/3)) (t-1) 0 (Or.inl rfl) (base _ _ (Or.inl rfl) (by omega)) (by omega) (by omega)
    nlinarith only [balance,mul,ord]
  · have dn := div3 2 r.symm
    have ord : n=3*(n/3) := by omega
    by_cases low : h=2
    · subst h
      exact dense x ⟨_,ord⟩ total
    have four : 4 ≤ h := by
      obtain ⟨k,hk⟩ := odd
      omega
    have a := three (2*(n/3)) (by omega)
    have single := single_ham (n:=n) (d:=4) (by omega) (by
      have c : Nat.Coprime 2 n := Nat.coprime_two_left.mpr odd
      simpa using c.mul_left c)
    have union : jumps 3 ∪ {4} = jumps 4 := by decide
    have sh : Short n (jumps 4) := by
      intro j hj
      have := Finset.mem_Icc.mp (show j ∈ Finset.Icc 1 4 from hj)
      omega
    have both := join_jumps (union.symm ▸ sh) (by decide) a single
    rw [union] at both
    have init : Realizes (Circulant n (jumps 4)) (rep (2*(n/3)) 3 + rep 2 n) := by
      rw [add_assoc] at both
      exact both
    have st : s=2+3*t := by omega
    have mul := congrArg (· * n) st
    apply append 4 _ t 2 (Or.inl rfl) init (by omega) (by omega)
    nlinarith only [balance,mul,ord]

end TwoHams
end

/- CoveredTriangles -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem circulant_card {n : ℕ} [NeZero n] (S : Finset ℕ) [Fintype (Circulant n S).edgeSet] (short : Short n S) :
    (Circulant n S).edgeFinset.card=n*S.card := by
  classical
  let f (p : Fin n × ℕ) := stepEdge p.1 p.2
  have eq : (Finset.univ ×ˢ S).image f=(Circulant n S).edgeFinset := by
    ext e
    simp only [Finset.mem_image,Finset.mem_product,Finset.mem_univ,true_and,mem_edgeFinset,circulant_edge_iff short]
    constructor
    · rintro ⟨⟨p,d⟩,hd,rfl⟩; exact ⟨d,hd,p,rfl⟩
    · rintro ⟨d,hd,p,rfl⟩; exact ⟨(p,d),hd,rfl⟩
  rw [← eq,Finset.card_image_of_injOn,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  rintro ⟨p,d⟩ hp ⟨q,b⟩ hq e
  have same := step_unique (short d (Finset.mem_product.mp hp).2) (short b (Finset.mem_product.mp hq).2) e
  exact Prod.ext same.1 same.2

private theorem count_once {X Y : Type*} [DecidableEq Y] (f : X → List Y) (L : List X)
    (nd : (L.flatMap f).Nodup) (y : Y) (hit : y ∈ L.flatMap f) :
    (L.countP fun x => y ∈ f x)=1 := by
  induction L with
  | nil => simp at hit
  | cons x R ih =>
    rw [List.flatMap_cons,List.nodup_append'] at nd
    rw [List.flatMap_cons,List.mem_append] at hit
    by_cases yes : y ∈ f x
    · have none : ∀ a ∈ R, y ∉ f a := fun a ha h => nd.2.2 yes (List.mem_flatMap.mpr ⟨a,ha,h⟩)
      simp [yes,List.countP_eq_zero.mpr (by simpa using none : ∀ a ∈ R, ¬ decide (y ∈ f a) = true)]
    · simp [yes,ih nd.2.1 (hit.resolve_left yes)]

theorem covered_triangles {V : Type*} [Fintype V] [DecidableEq V] (K H : SimpleGraph V)
    [Fintype H.edgeSet] [Fintype K.edgeSet] (R : List (VertexTriple V)) {m : Multiset ℕ} (ham : Realizes H m)
    (cover : ∀ e ∈ K.edgeSet, e ∈ R.flatMap VertexTriple.edges ∨ e ∈ H.edgeSet)
    (size : 3*R.length + H.edgeFinset.card=K.edgeFinset.card) : Realizes K (rep R.length 3+m) := by
  classical
  let A := R.flatMap VertexTriple.edges
  let E := A ++ H.edgeFinset.toList
  have length : A.length=3*R.length := by simp [A,List.length_flatMap,VertexTriple.edges,Nat.mul_comm]
  have total : E.length=K.edgeFinset.card := by simpa [E,length] using size
  have eqset : E.toFinset=K.edgeFinset := by
    symm
    apply Finset.eq_of_subset_of_card_le _ ((List.toFinset_card_le _).trans_eq total)
    intro e he
    have hit := cover e (mem_edgeFinset.mp he)
    simpa [E,A] using hit
  have incl (e) (h : e ∈ A) : e ∈ K.edgeSet := by
    apply mem_edgeFinset.mp
    rw [← eqset]
    exact List.mem_toFinset.mpr (List.mem_append_left _ h)
  have sub : H ≤ K := by
    intro x y edge
    apply (show s(x,y) ∈ K.edgeSet → K.Adj x y from id)
    apply mem_edgeFinset.mp
    rw [← eqset]
    exact List.mem_toFinset.mpr (List.mem_append_right _ (Finset.mem_toList.mpr (mem_edgeFinset.mpr edge)))
  have eq : E.toFinset.card=E.length := by rw [eqset,total]
  have nd : E.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp eq
  have disj := List.nodup_append'.mp nd
  let G := K \ H
  have de (r : VertexTriple V) (mem : r ∈ R) (e) (he : e ∈ r.edges) : e ∈ G.edgeSet := by
    have hit := List.mem_flatMap.mpr ⟨r,mem,he⟩
    change e ∈ (K \ H).edgeSet
    rw [edgeSet_sdiff]
    exact ⟨incl e hit,fun eh => disj.2.2 hit (by simpa using eh)⟩
  have tri : Realizes G (rep R.length 3) := by
    apply VertexTriple.realizes
    · intro r hr
      exact ⟨de r hr s(r.a,r.b) (by simp [VertexTriple.edges]),de r hr s(r.b,r.c) (by simp [VertexTriple.edges]),de r hr s(r.c,r.a) (by simp [VertexTriple.edges])⟩
    · intro x y adj
      exact count_once _ R disj.1 _ ((cover _ adj.1).resolve_right adj.2)
  apply join sdiff_le sub _ tri ham
  intro e he
  rw [edgeSet_sdiff]
  change e ∈ H.edgeSet ↔ ¬ (e ∈ K.edgeSet ∧ e ∉ H.edgeSet)
  tauto

end TwoHams
end

/- PeriodicTriangles -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure TriangleTile where
  offset : ℕ
  a : ℕ
  b : ℕ
deriving DecidableEq

namespace TriangleTile

def labels (T : TriangleTile) := [(T.offset,T.a),(T.offset+T.a,T.b),(T.offset,T.a+T.b)]

def build {n : ℕ} [NeZero n] (i : ℕ) (T : TriangleTile) : VertexTriple (Fin n) :=
  let z : Fin n := ((3*i+T.offset : ℕ) : Fin n)
  ⟨z,z+T.a,z+(T.a+T.b : ℕ)⟩

theorem vertex_edges {n : ℕ} [NeZero n] (i : ℕ) (T : TriangleTile) :
    (T.build (n:=n) i).edges = (T.labels.map (fun p => stepEdge ((3*i+p.1 : ℕ) : Fin n) p.2)) := by
  simp [build,labels,VertexTriple.edges,stepEdge,add_assoc,Sym2.eq_swap]

def rows {n : ℕ} [NeZero n] (k : ℕ) (F : ℕ → List TriangleTile) : List (VertexTriple (Fin n)) :=
  (List.range k).flatMap (fun i => (F i).map (build i))

theorem hit {n k i u d : ℕ} [NeZero n] {F : ℕ → List TriangleTile} (hi : i<k)
    (lab : (u,d) ∈ (F i).flatMap labels) :
    stepEdge ((3*i+u : ℕ) : Fin n) d ∈ (rows k F).flatMap VertexTriple.edges := by
  obtain ⟨T,mem,ok⟩ := List.mem_flatMap.mp lab
  apply List.mem_flatMap.mpr
  refine ⟨T.build i,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨T,mem,rfl⟩⟩,?_⟩
  rw [vertex_edges]
  exact List.mem_map.mpr ⟨(u,d),ok,rfl⟩

theorem rows_length {n k : ℕ} [NeZero n] (F : ℕ → List TriangleTile) (w : ℕ) (len : ∀ i, (F i).length=w) :
    (rows (n:=n) k F).length=k*w := by simp [rows,List.length_flatMap,len]

private theorem origin {n k : ℕ} [NeZero n] (order : n=3*k) (p : Fin n) (u : ℕ)
    (eq : p.val%3=u%3) : ∃ i<k, ((3*i+u : ℕ) : Fin n)=p := by
  let v := p-(u : Fin n)
  have dv : 3 ∣ n := ⟨k,order⟩
  have add : v+(u : Fin n)=p := sub_add_cancel ..
  have h := congrArg (fun z : Fin n => z.val%3) add
  simp only [Fin.val_add,Nat.mod_mod_of_dvd _ dv,Fin.val_natCast] at h
  rw [Nat.add_mod,Nat.mod_mod_of_dvd _ dv] at h
  have zero : v.val%3=0 := by omega
  refine ⟨v.val/3,by have := v.isLt; omega,?_⟩
  rw [show 3*(v.val/3)=v.val by omega,Nat.cast_add,Fin.cast_val_eq_self]
  exact add

theorem periodic {n k : ℕ} [NeZero n] (order : n=3*k) (S : Finset ℕ) (sh : Short n S)
    (F : List TriangleTile) (length : F.length=S.card)
    (all : ∀ c : Fin 3, ∀ d ∈ S, (F.flatMap labels).any (fun p => p.2=d ∧ p.1%3=c.val)) :
    Realizes (Circulant n S) (rep (k*S.card) 3) := by
  classical
  let R := rows (n:=n) k (fun _ => F)
  have sz : R.length=k*S.card := rows_length _ _ (fun _ => length)
  have bot : Realizes (⊥ : SimpleGraph (Fin n)) 0 := ⟨0,by
    intro e he
    have mem : e ∈ (⊥ : SimpleGraph (Fin n)).edgeFinset := by convert he using 0; congr!
    have h := mem_edgeFinset.mp mem
    simp at h,by simp [AlspachConjecture.lengths]⟩
  have goal := covered_triangles (Circulant n S) ⊥ R bot
  rw [← sz]
  simpa only [add_zero] using goal (by
    intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff sh _).mp he
    obtain ⟨z,hz,h⟩ := List.any_eq_true.mp (all ⟨p.val%3,by omega⟩ d hd)
    simp only [decide_eq_true_eq] at h
    obtain ⟨i,hi,eq⟩ := origin order p z.1 h.2.symm
    exact Or.inl (eq ▸ h.1 ▸ hit (F:=fun _ => F) hi (show (z.1,z.2) ∈ F.flatMap labels from hz)))
    (by simp [sz,circulant_card S sh,order,Nat.mul_assoc])

def four : List TriangleTile := [⟨2,1,3⟩,⟨1,2,1⟩,⟨0,2,2⟩,⟨1,1,3⟩]
def eight : List TriangleTile := [⟨1,1,7⟩,⟨0,1,6⟩,⟨1,2,3⟩,⟨1,3,4⟩,⟨2,1,4⟩,⟨2,6,2⟩,⟨0,2,4⟩,⟨0,5,3⟩]

theorem width_four {n k : ℕ} [NeZero n] (order : n=3*k) (room : 8<n) :
    Realizes (Circulant n (jumps 4)) (rep (4*k) 3) := by
  have sh : Short n (jumps 4) := fun d hd => by have := Finset.mem_Icc.mp (show d∈Finset.Icc 1 4 from hd); omega
  simpa only [show (jumps 4).card=4 by decide,Nat.mul_comm k] using
    periodic order (jumps 4) sh four (by decide) (by decide)

theorem width_eight {n k : ℕ} [NeZero n] (order : n=3*k) (room : 16<n) :
    Realizes (Circulant n (jumps 8)) (rep (8*k) 3) := by
  have sh : Short n (jumps 8) := fun d hd => by have := Finset.mem_Icc.mp (show d∈Finset.Icc 1 8 from hd); omega
  simpa only [show (jumps 8).card=8 by decide,Nat.mul_comm k] using
    periodic order (jumps 8) sh eight (by decide) (by decide)

end TriangleTile
end TwoHams
end

/- DenseReduction -/
section
open SimpleGraph

namespace TwoHams

theorem dense_from_width_eight {n : ℕ} [NeZero n] (odd : Odd n) (hn : 15 ≤ n)
    (comp : ∀ t, 8+3*t+2=n/2 → n ≠ 27 → n ≠ 33 →
      Realizes (Circulant n (jumps 8))ᶜ (bulk n t 0 0 2))
    (x : ℕ) (div : 3 ∣ n) (total : 3*x+2*n=n.choose 2) :
    Realizes (completeGraph (Fin n)) (rep x 3 + rep 2 n) := by
  rw [choose_two_odd odd] at total
  by_cases a : n=15
  · subst n
    have : x=25 := by omega
    exact this ▸ dense15
  by_cases b : n=27
  · subst n
    have : x=99 := by omega
    exact this ▸ dense27
  by_cases c : n=33
  · subst n
    have : x=154 := by omega
    exact this ▸ dense33
  let t := (n/2-10)/3
  obtain ⟨k,ord⟩ := div
  obtain ⟨j,hj⟩ := odd
  have balance : 8+3*t+2=n/2 := by dsimp [t]; omega
  have base := TriangleTile.width_eight ord (by omega)
  have h := join_complement base (comp t balance b c)
  have counts : 8*k+t*n=x := by nlinarith only [total,ord,congrArg (· * n) balance]
  change Realizes _ (rep x 3 + rep 2 n)
  simp only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,add_zero] at h
  rwa [← add_assoc,← Multiset.replicate_add,counts] at h

end TwoHams
end

/- PatchedPath -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Patched

def wrap (n x : ℕ) := if x<n then x else x-n

theorem wrap_eq {n x : ℕ} (bound : x<2*n) : x%n=wrap n x := by
  unfold wrap
  split <;> rename_i h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

def path (k t : ℕ) :=
  if t=0 then 0 else if t=1 then 2 else if t=2 then 5 else if t=3 then 3 else
  if t=4 then 6 else if t=5 then 4 else if t=6 then 1 else if t<k+5 then 3*k-2-3*(t-7)
  else 8+3*((t-(k+5))/2)+(t-(k+5))%2

private theorem path_lt {k t : ℕ} (hk : 5 ≤ k) (ht : t<3*k) : path k t<3*k := by
  unfold path; split_ifs <;> omega

set_option maxHeartbeats 1000000 in
private theorem path_inj {k t v : ℕ} (hk : 5 ≤ k) (ht : t<3*k) (hv : v<3*k)
    (eq : path k t=path k v) : t=v := by
  unfold path at eq; split_ifs at eq <;> omega

theorem hamilton_graph {n k : ℕ} [NeZero n] (order : n=3*k) (hk : 5 ≤ k) :
    ∃ H : SimpleGraph (Fin n), Realizes H {n} ∧
      H.edgeSet.ncard=n ∧ ∀ t<n, s((path k t : Fin n),(path k (wrap n (t+1)) : Fin n)) ∈ H.edgeSet := by
  classical
  let f (p : Fin n) : Fin n := ⟨path k p.val,by have h := path_lt (t:=p.val) hk (by have := p.isLt; omega); omega⟩
  have inj : Function.Injective f := fun x y h => Fin.ext (path_inj hk (by have := x.isLt; omega) (by have := y.isLt; omega) (congrArg Fin.val h))
  let F := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  let J := Circulant n {1}
  let H := J.map F.toEmbedding
  have short : Short n {1} := by intro d hd; obtain rfl := Finset.mem_singleton.mp hd;omega
  have get (p : Fin n) : F p=(path k p.val : Fin n) := by
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (show path k p.val<n from (f p).isLt)).symm
  have next (p : Fin n) : (p+1).val=wrap n (p.val+1) := by
    have v : (1 : Fin n).val=1 := by change 1%n=1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add,v,wrap_eq (by have := p.isLt;omega)]
  have edge (p : Fin n) : F.toEmbedding.sym2Map (stepEdge p 1)=s((path k p.val : Fin n),(path k (wrap n (p.val+1)) : Fin n)) := by
    change s(F p,F (p+1))=_
    rw [get,get,next]
  have orig (p : Fin n) : stepEdge p 1 ∈ J.edgeSet := (circulant_edge_iff short _).mpr ⟨1,by simp,p,rfl⟩
  refine ⟨H,relabel (Iso.map F J) (single_ham (by omega) (Nat.coprime_one_left n)),?_,?_⟩
  · rw [Set.ncard_eq_toFinset_card']
    change H.edgeFinset.card=n
    have same := (Iso.map F J).card_edgeFinset_eq
    convert (same.symm.trans (circulant_card _ short)) using 1 <;> simp [H,J]
  · intro t ht
    let p : Fin n := ⟨t,ht⟩
    have mem : F.toEmbedding.sym2Map (stepEdge p 1) ∈ H.edgeSet := by
      rw [show H.edgeSet=F.toEmbedding.sym2Map '' J.edgeSet from edgeSet_map ..]
      exact ⟨_,orig p,rfl⟩
    rwa [edge] at mem

end TwoHams.Patched
end

/- PatchedTriangles -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Patched

def tiles (i : ℕ) : List TriangleTile :=
  if i=0 then [⟨0,1,2⟩,⟨2,1,1⟩] else if i=1 then [⟨1,1,2⟩,⟨2,1,2⟩] else [⟨0,1,2⟩,⟨2,2,1⟩]

private def Covered (k j c d : ℕ) :=
  (∃ i<k, ∃ u≤4, (u,d) ∈ (tiles i).flatMap TriangleTile.labels ∧ wrap (3*k) (3*i+u)=3*j+c) ∨
    ∃ t<3*k, (path k t=3*j+c ∧ path k (wrap (3*k) (t+1))=wrap (3*k) (3*j+c+d)) ∨
      (path k t=wrap (3*k) (3*j+c+d) ∧ path k (wrap (3*k) (t+1))=3*j+c)

set_option maxHeartbeats 2000000 in
private theorem cover01 {k j : ℕ} (hk : 5 ≤ k) (hj : j<k) : Covered k j 0 1 := by
  by_cases case0 : j=0
  · refine Or.inl ⟨0,by omega,0,by decide,?_,?_⟩
    · simp (disch := omega) [tiles,TriangleTile.labels]
    · grind [wrap]
  · by_cases case0 : j=1
    · refine Or.inl ⟨0,by omega,3,by decide,?_,?_⟩
      · simp (disch := omega) [tiles,TriangleTile.labels]
      · grind [wrap]
    · refine Or.inl ⟨j,by omega,0,by decide,?_,?_⟩
      · have hz : (j) ≠ 0 := by omega
        have hu : (j) ≠ 1 := by omega
        simp [tiles,hz,hu,TriangleTile.labels]
      · grind [wrap]

set_option maxHeartbeats 2000000 in
private theorem cover02 {k j : ℕ} (hk : 5 ≤ k) (hj : j<k) : Covered k j 0 2 := by
  by_cases case0 : j=0
  · refine Or.inr ⟨0,by omega,Or.inl ?_⟩
    grind [path,wrap]
  · by_cases case0 : j=1
    · refine Or.inr ⟨2,by omega,Or.inr ?_⟩
      grind [path,wrap]
    · by_cases case0 : j=2
      · refine Or.inl ⟨1,by omega,3,by decide,?_,?_⟩
        · simp (disch := omega) [tiles,TriangleTile.labels]
        · grind [wrap]
      · refine Or.inr ⟨k+2*j,by omega,Or.inl ?_⟩
        by_cases boundary : j+1=k <;> by_cases second : j=2 <;> grind (splits := 50) [path,wrap]

set_option maxHeartbeats 2000000 in
private theorem cover03 {k j : ℕ} (hk : 5 ≤ k) (hj : j<k) : Covered k j 0 3 := by
  by_cases case0 : j=0
  · refine Or.inl ⟨0,by omega,0,by decide,?_,?_⟩
    · simp (disch := omega) [tiles,TriangleTile.labels]
    · grind [wrap]
  · by_cases case0 : j=1
    · refine Or.inr ⟨3,by omega,Or.inl ?_⟩
      grind [path,wrap]
    · refine Or.inl ⟨j,by omega,0,by decide,?_,?_⟩
      · have hz : (j) ≠ 0 := by omega
        have hu : (j) ≠ 1 := by omega
        simp [tiles,hz,hu,TriangleTile.labels]
      · grind [wrap]

set_option maxHeartbeats 2000000 in
private theorem cover11 {k j : ℕ} (hk : 5 ≤ k) (hj : j<k) : Covered k j 1 1 := by
  by_cases case0 : j=0
  · refine Or.inl ⟨k-1,by omega,4,by decide,?_,?_⟩
    · have hz : (k-1) ≠ 0 := by omega
      have hu : (k-1) ≠ 1 := by omega
      simp [tiles,hz,hu,TriangleTile.labels]
    · grind [wrap]
  · by_cases case0 : j=1
    · refine Or.inl ⟨1,by omega,1,by decide,?_,?_⟩
      · simp (disch := omega) [tiles,TriangleTile.labels]
      · grind [wrap]
    · by_cases case0 : j=2
      · refine Or.inr ⟨k+4,by omega,Or.inl ?_⟩
        by_cases boundary : j+1=k <;> by_cases second : j=2 <;> grind (splits := 50) [path,wrap]
      · refine Or.inl ⟨j-1,by omega,4,by decide,?_,?_⟩
        · have hz : (j-1) ≠ 0 := by omega
          have hu : (j-1) ≠ 1 := by omega
          simp [tiles,hz,hu,TriangleTile.labels]
        · grind [wrap]

set_option maxHeartbeats 2000000 in
private theorem cover12 {k j : ℕ} (hk : 5 ≤ k) (hj : j<k) : Covered k j 1 2 := by
  by_cases case0 : j=0
  · refine Or.inl ⟨0,by omega,1,by decide,?_,?_⟩
    · simp (disch := omega) [tiles,TriangleTile.labels]
    · grind [wrap]
  · by_cases case0 : j=1
    · refine Or.inr ⟨4,by omega,Or.inr ?_⟩
      grind [path,wrap]
    · refine Or.inl ⟨j,by omega,1,by decide,?_,?_⟩
      · have hz : (j) ≠ 0 := by omega
        have hu : (j) ≠ 1 := by omega
        simp [tiles,hz,hu,TriangleTile.labels]
      · grind [wrap]

set_option maxHeartbeats 2000000 in
private theorem cover13 {k j : ℕ} (hk : 5 ≤ k) (hj : j<k) : Covered k j 1 3 := by
  by_cases case0 : j=0
  · refine Or.inr ⟨5,by omega,Or.inr ?_⟩
    grind [path,wrap]
  · by_cases case0 : j=1
    · refine Or.inl ⟨1,by omega,1,by decide,?_,?_⟩
      · simp (disch := omega) [tiles,TriangleTile.labels]
      · grind [wrap]
    · refine Or.inr ⟨k+5-j,by omega,Or.inr ?_⟩
      by_cases boundary : j+1=k <;> by_cases second : j=2 <;> grind (splits := 50) [path,wrap]

set_option maxHeartbeats 2000000 in
private theorem cover21 {k j : ℕ} (hk : 5 ≤ k) (hj : j<k) : Covered k j 2 1 := by
  by_cases case0 : j=0
  · refine Or.inl ⟨0,by omega,2,by decide,?_,?_⟩
    · simp (disch := omega) [tiles,TriangleTile.labels]
    · grind [wrap]
  · by_cases case0 : j=1
    · refine Or.inl ⟨1,by omega,2,by decide,?_,?_⟩
      · simp (disch := omega) [tiles,TriangleTile.labels]
      · grind [wrap]
    · refine Or.inr ⟨k+2*j+1,by omega,Or.inl ?_⟩
      by_cases boundary : j+1=k <;> by_cases second : j=2 <;> grind (splits := 50) [path,wrap]

set_option maxHeartbeats 2000000 in
private theorem cover22 {k j : ℕ} (hj : j<k) : Covered k j 2 2 := by
  refine Or.inl ⟨j,by omega,2,by decide,?_,?_⟩
  · unfold tiles
    split_ifs <;> decide
  · grind [wrap]

set_option maxHeartbeats 2000000 in
private theorem cover23 {k j : ℕ} (hk : 5 ≤ k) (hj : j<k) : Covered k j 2 3 := by
  by_cases case0 : j=0
  · refine Or.inr ⟨1,by omega,Or.inl ?_⟩
    grind [path,wrap]
  · refine Or.inl ⟨j,by omega,2,by decide,?_,?_⟩
    · unfold tiles
      rw [if_neg case0]
      split <;> decide
    · grind [wrap]


private theorem check {k j c d : ℕ} (hk : 5 ≤ k) (hj : j<k) (hc : c<3) (hd : 1 ≤ d ∧ d ≤ 3) :
    Covered k j c d := by
  obtain ⟨dl,du⟩ := hd
  interval_cases c <;> interval_cases d
  · exact cover01 hk hj
  · exact cover02 hk hj
  · exact cover03 hk hj
  · exact cover11 hk hj
  · exact cover12 hk hj
  · exact cover13 hk hj
  · exact cover21 hk hj
  · exact cover22 hj
  · exact cover23 hk hj

theorem width_three {n k : ℕ} [NeZero n] (order : n=3*k) (hk : 5 ≤ k) :
    Realizes (Circulant n (jumps 3)) (rep (2*k) 3+{n}) := by
  classical
  obtain ⟨H,ham,card,pathMem⟩ := hamilton_graph order hk
  let S := Finset.Icc 1 3
  let R := TriangleTile.rows (n:=n) k tiles
  have len : R.length=k*2 := TriangleTile.rows_length _ _ (by intro i; unfold tiles; split_ifs <;> rfl)
  have sh : Short n S := fun d hd => by have := Finset.mem_Icc.mp hd; omega
  have goal := covered_triangles (Circulant n S) H R ham
  have size : 3*R.length+H.edgeFinset.card=(Circulant n S).edgeFinset.card := by
    rw [Set.ncard_eq_toFinset_card'] at card
    change H.edgeFinset.card=n at card
    rw [len,card,circulant_card S sh,show S.card=3 by decide]
    omega
  have cover (e) (he : e ∈ (Circulant n S).edgeSet) : e ∈ R.flatMap VertexTriple.edges ∨ e ∈ H.edgeSet := by
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff sh _).mp he
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hd
    let j := p.val/3
    let c := p.val%3
    have pp : 3*j+c=p.val := by dsimp [j,c]; omega
    have h := check (j:=j) (c:=c) (d:=d) hk (by have := p.isLt; omega) (by dsimp [c];omega) ⟨lo,up⟩
    unfold Covered at h
    rw [pp,← order] at h
    rcases h with ⟨i,hi,u,hu,hit,eq⟩|⟨t,ht,side⟩
    · left
      have x : ((3*i+u : ℕ) : Fin n)=p := by
        apply Fin.ext
        rw [Fin.val_natCast,wrap_eq (by omega),eq]
      rw [← x]
      exact TriangleTile.hit hi hit
    · right
      have y : (wrap n (p.val+d) : Fin n)=p+(d : Fin n) := by
        rw [← wrap_eq (by have := p.isLt;omega : p.val+d<2*n)]
        apply Fin.ext
        simp [Fin.val_add]
      have mem := pathMem t ht
      rcases side with ⟨a,b⟩|⟨a,b⟩
      · simpa only [a,b,Fin.cast_val_eq_self,y,stepEdge] using mem
      · rw [Sym2.eq_swap] at mem
        simpa only [a,b,Fin.cast_val_eq_self,y,stepEdge] using mem
  rw [show jumps 3=S by decide]
  simpa only [len,Nat.mul_comm k] using goal cover size

end TwoHams.Patched
end

/- CompleteTriangles -/
section
open SimpleGraph

namespace TwoHams

private theorem six_triangle_orbits {n : ℕ} [NeZero n] (hn : 15 ≤ n) :
    Realizes (Circulant n (jumps 6)) (rep (2*n) 3) := by
  let A : Finset ℕ := {1,3,4}
  let B : Finset ℕ := {2,5,7}
  have width : A ∪ B=jumps 6 := by decide
  have sh : Short n (A ∪ B) := by
    intro d hd
    have bound : ∀ d ∈ A ∪ B, 1 ≤ d ∧ d ≤ 7 := by decide
    have := bound d hd
    omega
  have first : Realizes (Circulant n A) (rep n 3) :=
    additive_triple (a:=1) (b:=3) (by decide) (by decide) (by decide) (by omega)
  have second : Realizes (Circulant n B) (rep n 3) :=
    additive_triple (a:=2) (b:=5) (by decide) (by decide) (by decide) (by omega)
  have all := join_jumps sh (by decide : Disjoint A B) first second
  rw [← width,show 2*n=n+n by omega,rep,Multiset.replicate_add]
  exact all

theorem triangles_hams_odd {n : ℕ} [NeZero n] (odd : Odd n) (hn : 15 ≤ n)
    (mix : ConsecutivePairs n → ∀ w t q h : ℕ, 4 ≤ w → w ≤ 8 → 2 ≤ h → w+3*t+4*q+h=n/2 →
    ¬Exceptional n w t h → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → Realizes (Circulant n (jumps w))ᶜ (bulk n t q 0 h))
    (pairs : ConsecutivePairs n) (x h : ℕ) (hh : 2 ≤ h) (total : 3*x+h*n=n.choose 2) :
    Realizes (completeGraph (Fin n)) (rep x 3 + rep h n) := by
  apply triangles_from_complements odd hn pairs _ _ _ _ x h hh total
  · intro w a width eq
    simp only [rep,Multiset.replicate_zero,add_zero]
    rcases width with rfl|rfl
    · have ord : n=3*(n/3) := by omega
      have count : a=4*(n/3) := by omega
      rw [count]
      exact TriangleTile.width_four ord (by omega)
    · rw [show a=2*n by omega]
      exact six_triangle_orbits hn
  · intro a eq
    have ord : n=3*(n/3) := by omega
    rw [show a=2*(n/3) by omega]
    exact Patched.width_three ord (by omega)
  · intro w t h width lower eq
    have mix := mix pairs w t 0 h (by omega) (by omega) lower (by omega)
      (by intro ex; have := ex.1; omega) (by omega)
    simpa [bulk,parts,rep] using mix
  · apply dense_from_width_eight odd hn
    intro t eq n27 n33
    exact mix pairs 8 t 0 2 (by decide) (by decide) (by decide) (by omega)
      (by simp [Exceptional]) (by obtain ⟨i,hi⟩ := odd; omega)

end TwoHams
end


open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1_H1_R1.H3 := fun _ odd hn _ mix pairs => triangles_hams_odd odd hn mix pairs
