import OMAStatements.S_oeis_a354457
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Order.Lattice.Nat

/-!
A354457: equal minima for distinct square-product and balanced factorizations.
The proof establishes the stronger fixed-product implication for every n >= 2.
It uses downward compression, balanced pairing of a finite downset,
and collision-free enlargement of two bounded exponent-vector rows.
-/

/- DownCompression: complete formal component. -/
namespace A354457

/-- Replace a finite set of exponent vectors by a downset without increasing
any coordinate total or changing the number of vectors. -/
theorem downCompression {d : ℕ} (U : Finset (Fin d → ℕ)) :
    ∃ D : Finset (Fin d → ℕ), D.card = U.card ∧
      (∀ x ∈ D, ∀ y, y ≤ x → y ∈ D) ∧
      ∀ i, (∑ x ∈ D, x i) ≤ ∑ x ∈ U, x i := by
  classical
  let wt (x : Fin d → ℕ) := ∑ i, x i
  let feasible (D : Finset (Fin d → ℕ)) :=
    D.card = U.card ∧ ∀ i, (∑ x ∈ D, x i) ≤ ∑ x ∈ U, x i
  let P (k : ℕ) := ∃ D, feasible D ∧ (∑ x ∈ D, wt x) = k
  have hP : ∃ k, P k := ⟨_, U, ⟨rfl, fun _ => le_rfl⟩, rfl⟩
  obtain ⟨D, hD, hw⟩ := Nat.find_spec hP
  refine ⟨D, hD.1, ?_, hD.2⟩
  intro x hx y hy
  by_contra hmiss
  have hne : y ≠ x := fun e => hmiss (e ▸ hx)
  have hstrict : ∃ i, y i < x i := by
    by_contra! h
    exact hne (funext fun i => le_antisymm (hy i) (h i))
  have hwt : wt y < wt x := by
    obtain ⟨i, hi⟩ := hstrict
    exact Finset.sum_lt_sum (fun j _ => hy j) ⟨i, Finset.mem_univ i, hi⟩
  have hye : y ∉ D.erase x := fun h => hmiss (Finset.mem_of_mem_erase h)
  let E := insert y (D.erase x)
  have hsum (f : (Fin d → ℕ) → ℕ) :
      (∑ z ∈ E, f z) = f y + ∑ z ∈ D.erase x, f z := Finset.sum_insert hye
  have hE : feasible E := by
    constructor
    · change (insert y (D.erase x)).card = U.card
      rw [Finset.card_insert_of_notMem hye, Finset.card_erase_add_one hx, hD.1]
    · intro i
      calc
        (∑ z ∈ E, z i) = y i + ∑ z ∈ D.erase x, z i := hsum _
        _ ≤ x i + ∑ z ∈ D.erase x, z i := Nat.add_le_add_right (hy i) _
        _ = ∑ z ∈ D, z i := Finset.add_sum_erase D (fun z => z i) hx
        _ ≤ ∑ z ∈ U, z i := hD.2 i
  have hlt : (∑ z ∈ E, wt z) < Nat.find hP := by
    calc
      (∑ z ∈ E, wt z) = wt y + ∑ z ∈ D.erase x, wt z := hsum wt
      _ < wt x + ∑ z ∈ D.erase x, wt z := Nat.add_lt_add_right hwt _
      _ = ∑ z ∈ D, wt z := Finset.add_sum_erase D wt hx
      _ = Nat.find hP := hw
  exact Nat.find_min hP hlt ⟨E, hE, rfl⟩


end A354457

/- BalancedOrientation: complete formal component. -/
namespace A354457
namespace Orientation

variable {α : Type*} [DecidableEq α]

private def Orients (e f : α × α) := f = e ∨ f = e.swap

private def imbalance (l : List (α × α)) (i : α) : ℤ :=
  ((l.map Prod.fst).count i : ℤ) - (l.map Prod.snd).count i

private def mark (a i : α) : ℤ := if a = i then 1 else 0

private theorem imbalance_cons (a b : α) (r : List (α × α)) (i : α) :
    imbalance ((a,b)::r) i = mark a i - mark b i + imbalance r i := by
  by_cases ha : a = i <;> by_cases hb : b = i <;>
    simp [imbalance, mark, ha, hb] <;> omega

private def Good (l : List (α × α)) : Prop :=
  ∃ out, List.Forall₂ Orients l out ∧ ∀ i, |imbalance out i| ≤ 1

private theorem good_perm {l r : List (α × α)} (hp : l.Perm r) (hr : Good r) : Good l := by
  obtain ⟨v, hv, hbal⟩ := hr
  obtain ⟨u, hu, hperm⟩ := List.perm_comp_forall₂ hp hv
  refine ⟨u, hu, fun i => ?_⟩
  simpa only [imbalance, (hperm.map Prod.fst).count_eq i,
    (hperm.map Prod.snd).count_eq i] using hbal i

omit [DecidableEq α] in
private theorem Orients.reverse {z : α × α} {a b : α}
    (h : Orients z (a,b)) : Orients z (b,a) := by
  obtain ⟨v,w⟩ := z
  rcases h with h | h <;> simp_all [Orients, Prod.mk.injEq]

private theorem path_flux (s u t i : α) (r : List (α × α)) :
    imbalance ((s,u)::(u,t)::r) i = imbalance ((s,t)::r) i := by
  simp only [imbalance_cons]
  omega

private theorem rev_path_flux (s u t i : α) (r : List (α × α)) :
    imbalance ((u,s)::(t,u)::r) i = imbalance ((t,s)::r) i := by
  simp only [imbalance_cons]
  omega

private theorem smooth {s u t : α} {e f : α × α} {r : List (α × α)}
    (he : Orients e (s,u)) (hf : Orients f (u,t)) (h : Good ((s,t)::r)) :
    Good (e::f::r) := by
  obtain ⟨v, hv, hbal⟩ := h
  cases hv with
  | cons hhead htail =>
    rcases hhead with hhead | hhead
    · subst_vars
      refine ⟨_, .cons he (.cons hf htail), fun i => ?_⟩
      rw [path_flux]
      exact hbal i
    · subst_vars
      refine ⟨_, .cons he.reverse (.cons hf.reverse htail), fun i => ?_⟩
      rw [rev_path_flux]
      exact hbal i

private theorem emptyAt {l out : List (α × α)} (h : List.Forall₂ Orients l out) (i : α)
    (hmiss : ∀ e ∈ l, e.1 ≠ i ∧ e.2 ≠ i) : imbalance out i = 0 := by
  induction h with
  | nil => simp [imbalance]
  | @cons e f l out hef _ ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb⟩ := hmiss (a,b) (by simp)
    have ht := ih (fun e he => hmiss e (.tail _ he))
    rcases hef with hef|hef <;> subst f <;>
      simp [imbalance_cons, Prod.swap, mark, ha, hb, ht]

private theorem good (l : List (α × α)) : Good l := by
  classical
  match l with
  | [] => exact ⟨[], .nil, by simp [imbalance]⟩
  | (a,b)::r =>
    by_cases shared : ∃ f ∈ r, f.1 = a ∨ f.2 = a ∨ f.1 = b ∨ f.2 = b
    · obtain ⟨⟨c,d⟩, hmem, hcollision⟩ := shared
      obtain ⟨pre, post, hr⟩ := List.mem_iff_append.mp hmem
      rw [hr]
      apply good_perm (List.perm_middle.cons (a,b))
      rcases hcollision with h|h|h|h
      · change c = a at h
        subst c
        exact smooth (.inr rfl) (.inl rfl) (good ((b,d)::(pre ++ post)))
      · change d = a at h
        subst d
        exact smooth (.inr rfl) (.inr rfl) (good ((b,c)::(pre ++ post)))
      · change c = b at h
        subst c
        exact smooth (.inl rfl) (.inl rfl) (good ((a,d)::(pre ++ post)))
      · change d = b at h
        subst d
        exact smooth (.inl rfl) (.inr rfl) (good ((a,c)::(pre ++ post)))
    · obtain ⟨v, hv, hbal⟩ := good r
      refine ⟨(a,b)::v, .cons (.inl rfl) hv, fun i => ?_⟩
      have ha : ∀ e ∈ r, e.1 ≠ a ∧ e.2 ≠ a := by
        intro e he
        exact ⟨fun h => shared ⟨e, he, .inl h⟩, fun h => shared ⟨e, he, .inr (.inl h)⟩⟩
      have hb : ∀ e ∈ r, e.1 ≠ b ∧ e.2 ≠ b := by
        intro e he
        exact ⟨fun h => shared ⟨e, he, .inr (.inr (.inl h))⟩,
          fun h => shared ⟨e, he, .inr (.inr (.inr h))⟩⟩
      rw [imbalance_cons]
      by_cases h1 : a = i
      · subst i
        rw [emptyAt hv a ha]
        by_cases h2 : b = a <;> simp [mark, h2]
      · by_cases h2 : b = i
        · subst i
          simp [mark, h1, emptyAt hv b hb]
        · simpa [mark, h1, h2] using hbal i
termination_by l.length
decreasing_by all_goals simp_all <;> omega

end Orientation

/-- Orient every edge of a finite multigraph so the incoming and outgoing
degrees differ by at most one at each vertex. Output edges retain their order. -/
theorem balancedOrientation {α : Type*} [DecidableEq α] (l : List (α × α)) :
    ∃ out : List (α × α), List.Forall₂ (fun e f => f = e ∨ f = e.swap) l out ∧
      ∀ i : α, |((out.map Prod.fst).count i : ℤ) - (out.map Prod.snd).count i| ≤ 1 :=
  Orientation.good l


end A354457

/- DownsetRounding: complete formal component. -/
open scoped BigOperators

namespace A354457

private abbrev Vec (d : ℕ) := Fin d → ℕ

private def height {d : ℕ} (x : Vec d) := ∑ i, x i

private def bump {d : ℕ} (x : Vec d) (i : Fin d) : Vec d :=
  fun j => x j + if i = j then 1 else 0

private def endpoint {d : ℕ} (o : Option (Fin d)) (i : Fin d) : ℤ :=
  if o = some i then 1 else 0

private theorem height_bump {d : ℕ} (x : Vec d) (i : Fin d) :
    height (bump x i) = height x + 1 := by
  simp [height, bump, Finset.sum_add_distrib]

private theorem bump_le {d : ℕ} {x y : Vec d} (h : x ≤ y) {i : Fin d}
    (hi : x i < y i) : bump x i ≤ y := by
  intro j
  by_cases he : i = j
  · subst j
    simpa [bump] using (Nat.succ_le_of_lt hi)
  · simpa [bump, he] using h j

private theorem exists_strict_coord {d : ℕ} {x y : Vec d} (h : x ≤ y) (hne : x ≠ y) :
    ∃ i, x i < y i := by
  by_contra! hn
  exact hne (funext fun i => Nat.le_antisymm (h i) (hn i))

private theorem height_lt {d : ℕ} {x y : Vec d} (h : x ≤ y) (hne : x ≠ y) :
    height x < height y := by
  obtain ⟨i, hi⟩ := exists_strict_coord h hne
  exact Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, hi⟩

private theorem eq_of_height {d : ℕ} {x y : Vec d} (h : x ≤ y)
    (hh : height y ≤ height x) : x = y := by
  by_contra hn
  exact (Nat.not_lt_of_ge hh) (height_lt h hn)

private structure PairStep (d : ℕ) where
  x : Vec d
  y : Vec d
  i : Option (Fin d)
  j : Option (Fin d)
  diff : ∀ k, (x k : ℤ) - y k = endpoint i k - endpoint j k

/-- Peel two maximal siblings, or a maximal point and its only immediate
predecessor along the selected coordinate when that predecessor has no
other successor in the downset. -/
private theorem peel {d : ℕ} (D : Finset (Vec d))
    (hd : ∀ x ∈ D, ∀ y, y ≤ x → y ∈ D) (hc : 1 < D.card) :
    ∃ s : PairStep d, s.x ∈ D ∧ s.y ∈ D ∧ s.x ≠ s.y ∧
      ∀ z ∈ D, s.x ≤ z ∨ s.y ≤ z → z = s.x ∨ z = s.y := by
  classical
  obtain ⟨t, u, ht, hu, htu⟩ := Finset.one_lt_card_iff.mp hc
  obtain ⟨x, hx, hmax⟩ := D.exists_max_image height ⟨t, ht⟩
  have hn : (0 : Vec d) ≠ x := by
    intro he
    subst x
    have hz (v : Vec d) (hv : v ∈ D) : (0 : Vec d) = v :=
      eq_of_height (fun _ => Nat.zero_le _) (hmax v hv)
    exact htu ((hz t ht).symm.trans (hz u hu))
  obtain ⟨i, hi⟩ := exists_strict_coord (x := (0 : Vec d)) (fun _ => Nat.zero_le _) hn
  let y : Vec d := fun k => if i = k then x k - 1 else x k
  have hxy : x = bump y i := by
    funext k
    by_cases h : i = k
    · subst k
      change 0 < x i at hi
      simp [bump, y, Nat.sub_add_cancel (show 1 ≤ x i by omega)]
    · simp [bump, y, h]
  have hyx : y ≤ x := by
    intro k
    simp [y]
    split <;> omega
  have hy := hd x hx y hyx
  have hheight : height x = height y + 1 := hxy ▸ height_bump y i
  have x_max (z : Vec d) (hz : z ∈ D) (hle : x ≤ z) : z = x :=
    (eq_of_height hle (hmax z hz)).symm
  by_cases hs : ∃ z ∈ D, y ≤ z ∧ z ≠ y ∧ z ≠ x
  · obtain ⟨z, hz, hyz, hzy, hzx⟩ := hs
    obtain ⟨j, hj⟩ := exists_strict_coord hyz (Ne.symm hzy)
    have hzj : z = bump y j := by
      apply Eq.symm
      apply eq_of_height (bump_le hyz hj)
      rw [height_bump, ← hheight]
      exact hmax z hz
    let s : PairStep d := ⟨x, z, some i, some j, by
      intro k
      rw [hxy, hzj]
      simp only [bump, endpoint, Option.some.injEq]
      split_ifs <;> omega⟩
    refine ⟨s, hx, hz, Ne.symm hzx, ?_⟩
    intro w hw hor
    rcases hor with hwx | hwz
    · exact Or.inl (x_max w hw hwx)
    · right
      change w = z
      apply Eq.symm
      apply eq_of_height hwz
      change height w ≤ height z
      rw [hzj, height_bump, ← hheight]
      exact hmax w hw
  · let s : PairStep d := ⟨x, y, some i, none, by
      intro k
      rw [hxy]
      simp only [bump, endpoint, Option.some.injEq, reduceCtorEq, if_false, sub_zero]
      split_ifs <;> omega⟩
    refine ⟨s, hx, hy, ?_, ?_⟩
    · change x ≠ y
      intro he
      have := congrArg height he
      omega
    · intro w hw hor
      rcases hor with hwx | hwy
      · exact Or.inl (x_max w hw hwx)
      · by_contra! h
        exact hs ⟨w, hw, hwy, h.2, h.1⟩


/-- A disjoint decomposition into pairs with signed unit-incidence differences. -/
private inductive Decomp {d : ℕ} : Finset (Vec d) → List (PairStep d) → Prop
  | nil : Decomp ∅ []
  | cons {R : Finset (Vec d)} {l : List (PairStep d)} (s : PairStep d)
      (hxy : s.x ≠ s.y) (hx : s.x ∉ R) (hy : s.y ∉ R) (tail : Decomp R l) :
      Decomp (insert s.x (insert s.y R)) (s :: l)

private theorem makeDecomp {d n : ℕ} (D : Finset (Vec d))
    (hd : ∀ x ∈ D, ∀ y, y ≤ x → y ∈ D) (hc : D.card = 2*n) :
    ∃ l, Decomp D l := by
  classical
  induction n generalizing D with
  | zero =>
    have he : D = ∅ := Finset.card_eq_zero.mp (by omega)
    subst D
    exact ⟨[], .nil⟩
  | succ n ih =>
    obtain ⟨s, hx, hy, hxy, hl⟩ := peel D hd (by omega)
    let R := D.filter fun z => z ≠ s.x ∧ z ≠ s.y
    have hxr : s.x ∉ R := by simp [R]
    have hyr : s.y ∉ R := by simp [R]
    have hR : insert s.x (insert s.y R) = D := by
      ext z
      by_cases hz : z = s.x
      · subst z; simp [hx]
      by_cases hz' : z = s.y
      · subst z; simp [hy]
      simp [R, hz, hz']
    have hdr : ∀ x ∈ R, ∀ y, y ≤ x → y ∈ R := by
      intro x hxin y hle
      obtain ⟨hxd, hxx, hxy'⟩ := Finset.mem_filter.mp hxin
      refine Finset.mem_filter.mpr ⟨hd x hxd y hle, ?_, ?_⟩
      · intro he
        rcases hl x hxd (Or.inl (he ▸ hle)) with h | h
        · exact hxx h
        · exact hxy' h
      · intro he
        rcases hl x hxd (Or.inr (he ▸ hle)) with h | h
        · exact hxx h
        · exact hxy' h
    have hcard : R.card = 2*n := by
      rw [← hR] at hc
      simp [Finset.card_insert_of_notMem, hxy, hxr, hyr] at hc
      omega
    obtain ⟨l, hdec⟩ := ih R hdr hcard
    exact ⟨s :: l, hR ▸ Decomp.cons s hxy hxr hyr hdec⟩

private def eCount {d : ℕ} (l : List (Option (Fin d))) (k : Fin d) : ℤ :=
  (l.count (some k) : ℤ)

private theorem count_as_eCount {d : ℕ} (b : BEq (Option (Fin d)))
    [@LawfulBEq (Option (Fin d)) b] (k : Fin d) (l : List (Option (Fin d))) :
    ((@List.count _ b (some k) l) : ℤ) = eCount l k :=
  congrArg (fun c => ((@List.count _ c (some k) l) : ℤ)) (lawful_beq_subsingleton b (Option.instBEq : BEq (Option (Fin d))))

private theorem eCount_cons {d : ℕ} (o : Option (Fin d)) (l : List (Option (Fin d))) (k : Fin d) :
    eCount (o :: l) k = endpoint o k + eCount l k := by
  by_cases h : o = some k
  · subst o
    simp [eCount, endpoint, add_comm]
  · simp [eCount, endpoint, h]


private def Rows {d : ℕ} (D : Finset (Vec d)) (out : List (Option (Fin d) × Option (Fin d))) : Prop :=
  ∃ A B : Finset (Vec d), Disjoint A B ∧ A ∪ B = D ∧ A.card = B.card ∧
    ∀ k, (∑ x ∈ A, (x k : ℤ)) - (∑ x ∈ B, (x k : ℤ)) =
      eCount (out.map Prod.fst) k - eCount (out.map Prod.snd) k

private theorem growRows {d : ℕ} {D : Finset (Vec d)} {out} {x y : Vec d}
    {i j : Option (Fin d)} (h : Rows D out) (hx : x ∉ D) (hy : y ∉ D) (hxy : x ≠ y)
    (hδ : ∀ k, (x k : ℤ) - y k = endpoint i k - endpoint j k) :
    Rows (insert x (insert y D)) ((i,j) :: out) := by
  classical
  obtain ⟨A, B, hab, hu, hc, hsum⟩ := h
  rw [← hu] at hx hy
  simp only [Finset.mem_union, not_or] at hx hy
  refine ⟨insert x A, insert y B, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases Finset.mem_insert.mp hz with h | ha
    · subst z
      rcases Finset.mem_insert.mp hz' with h | hb
      · exact hxy h
      · exact hx.2 hb
    · rcases Finset.mem_insert.mp hz' with h | hb
      · subst z; exact hy.1 ha
      · exact Finset.disjoint_left.mp hab ha hb
  · rw [← hu]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  · simp [Finset.card_insert_of_notMem, hx.1, hy.2, hc]
  · intro k
    simp only [Finset.sum_insert hx.1, Finset.sum_insert hy.2, List.map_cons, eCount_cons]
    have h1 := hsum k
    have h2 := hδ k
    omega

/-- Transport chosen edge orientations back to the two halves of the downset. -/
private theorem assemble {d : ℕ} {D : Finset (Vec d)} {l : List (PairStep d)}
    (hd : Decomp D l) {out : List (Option (Fin d) × Option (Fin d))}
    (hr : List.Forall₂ (fun e f => f=e ∨ f=e.swap) (l.map fun s => (s.i,s.j)) out) :
    Rows D out := by
  induction hd generalizing out with
  | nil =>
    cases hr
    exact ⟨∅, ∅, by simp, by simp, rfl, by simp [eCount]⟩
  | cons s hxy hx hy tail ih =>
    cases hr with
    | cons hf ht =>
      obtain htail := ih ht
      rcases hf with h | h
      · subst_vars
        exact growRows htail hx hy hxy s.diff
      · subst_vars
        rw [Finset.insert_comm s.x s.y]
        apply growRows htail hy hx hxy.symm
        intro k
        change (s.y k : ℤ) - s.x k = endpoint s.j k - endpoint s.i k
        have := s.diff k
        omega


private theorem half_bound (p q : ℕ)
    (h : -1 ≤ (p : ℤ) - q ∧ (p : ℤ) - q ≤ 1) :
    p ≤ (p+q+1)/2 ∧ q ≤ (p+q+1)/2 := by omega

/-- A finite downset of even cardinality splits into two equal rows. At each
coordinate, each row's sum is at most the ceiling of half the total. -/
theorem downset_rounding {d n : ℕ} (D : Finset (Fin d → ℕ))
    (hdown : ∀ x ∈ D, ∀ y, y ≤ x → y ∈ D) (hcard : D.card = 2*n) :
    ∃ A B : Finset (Fin d → ℕ), Disjoint A B ∧ A ∪ B = D ∧ A.card = n ∧ B.card = n ∧
      ∀ i, (∑ x ∈ A, x i) ≤ ((∑ x ∈ D, x i)+1)/2 ∧
        (∑ x ∈ B, x i) ≤ ((∑ x ∈ D, x i)+1)/2 := by
  classical
  obtain ⟨l, hdec⟩ := makeDecomp D hdown hcard
  obtain ⟨out, ho, hb⟩ := balancedOrientation (l.map fun s => (s.i,s.j))
  obtain ⟨A, B, hd, hu, hc, hm⟩ := assemble hdec ho
  rw [← hu, Finset.card_union_of_disjoint hd] at hcard
  refine ⟨A, B, hd, hu, by omega, by omega, ?_⟩
  intro i
  have hdiff := hm i
  have habs := abs_le.mp (hb (some i))
  simp only [count_as_eCount] at habs
  have hcA : (∑ x ∈ A, (x i : ℤ)) = ((∑ x ∈ A, x i : ℕ) : ℤ) := (Nat.cast_sum A (fun x => x i)).symm
  have hcB : (∑ x ∈ B, (x i : ℤ)) = ((∑ x ∈ B, x i : ℕ) : ℤ) := (Nat.cast_sum B (fun x => x i)).symm
  rw [hcA,hcB] at hdiff
  rw [← hu, Finset.sum_union hd]
  apply half_bound
  rw [hdiff]
  exact habs


end A354457

/- DivisorInflation: complete formal component. -/
open Finset
namespace A354457

private def step {d : ℕ} (i : Fin d) (x : Fin d → ℕ) (j : Fin d) : ℕ :=
  if j = i then x j + 1 else x j

private theorem step_inj {d} (i : Fin d) : Function.Injective (step i) := by
  intro x y h
  funext j
  have H := congrFun h j
  by_cases hj : j = i <;> simpa [step, hj] using H

private theorem unique_sink_sum {X : Type*} [DecidableEq X]
    (S : Finset X) (a : X) (g : X → X) (f : X → ℤ)
    (ha : a ∈ S) (hg : Function.Injective g) (hf : ∀ x, f (g x) = f x + 1)
    (hc : ∀ x ∈ S, x ≠ a → g x ∈ S) :
    2 * (∑ x ∈ S, f x) =
      (S.card : ℤ) * (2 * f a + 1 - S.card) := by
  classical
  let V := S.erase a
  let W := V.image g
  have hsub : W ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hc _ (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
  have hs : S.card = V.card + 1 := by
    dsimp [V]; rw [Finset.card_erase_of_mem ha]; have := Finset.card_pos.mpr ⟨_,ha⟩; omega
  have hw : W.card = V.card := Finset.card_image_of_injective _ hg
  have hcard : (S \ W).card = 1 := by rw [Finset.card_sdiff_of_subset hsub, hw, hs]; omega
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  have hparts : insert b W = S := by
    have h := Finset.sdiff_union_of_subset hsub
    simpa [hb] using h
  have hbw : b ∉ W := by
    have h : b ∈ S \ W := by simp [hb]
    exact (Finset.mem_sdiff.mp h).2
  have hV (u : X → ℤ) : (∑ x ∈ V, u x) + u a = ∑ x ∈ S, u x :=
    Finset.sum_erase_add _ _ ha
  have hW (u : X → ℤ) : (∑ x ∈ W, u x) + u b = ∑ x ∈ S, u x := by
    conv_rhs => rw [← hparts, Finset.sum_insert hbw]
    ring
  have him (u : X → ℤ) : (∑ x ∈ W, u x) = ∑ x ∈ V, u (g x) :=
    Finset.sum_image fun _ _ _ _ h => hg h
  have hsum : (∑ x ∈ W, f x) = (∑ x ∈ V, f x) + V.card := by
    rw [him]; simp [hf, Finset.sum_add_distrib]
  have hsq : (∑ x ∈ W, (f x)^2) =
      (∑ x ∈ V, (f x)^2) + 2 * (∑ x ∈ V, f x) + V.card := by
    rw [him (fun x => (f x)^2)]
    have eq : ∀ x, (f (g x))^2 = (f x)^2 + 2 * f x + 1 := by
      intro x; rw [hf]; ring
    simp [eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hi : (S.card : ℤ) = (V.card : ℤ) + 1 := by exact_mod_cast hs
  have H := hV f; have J := hW f
  have HH := hV (fun x => (f x)^2); have JJ := hW (fun x => (f x)^2)
  have hba : f b = f a - V.card := by linarith
  rw [hba] at JJ
  rw [hi]
  nlinarith


private def mass {d : ℕ} (A : Finset (Fin d → ℕ)) (j : Fin d) := ∑ x ∈ A, x j

private def change {X : Type*} [DecidableEq X] (A : Finset X) (x y : X) :=
  insert y (A.erase x)

private theorem change_card {X : Type*} [DecidableEq X] {A : Finset X} {x y : X}
    (hx : x ∈ A) (hy : y ∉ A) : (change A x y).card = A.card := by
  have h : y ∉ A.erase x := fun hh => hy (Finset.mem_erase.mp hh).2
  simp only [change, Finset.card_insert_of_notMem h, Finset.card_erase_of_mem hx]
  have := Finset.card_pos.mpr ⟨_,hx⟩; omega

private theorem change_mass {d} {A : Finset (Fin d → ℕ)} {x y} (j : Fin d)
    (hx : x ∈ A) (hy : y ∉ A) :
    mass (change A x y) j + x j = mass A j + y j := by
  have h : y ∉ A.erase x := fun hh => hy (Finset.mem_erase.mp hh).2
  have e := Finset.sum_erase_add A (fun z => z j) hx
  simp only [change, mass, Finset.sum_insert h]
  omega

private theorem gain_swap_disj {X : Type*} [DecidableEq X]
    {A B : Finset X} {x y : X} (hd : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B) :
    Disjoint (change A x y) (change B y x) := by
  have hne : x ≠ y := fun eq => Finset.disjoint_left.mp hd hx (eq ▸ hy)
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  simp only [change, Finset.mem_insert, Finset.mem_erase] at hz hz'
  rcases hz with rfl | ⟨hzx,hza⟩ <;> rcases hz' with h | ⟨hzy,hzb⟩
  · exact hne h.symm
  · exact hzy rfl
  · exact hzx h
  · exact Finset.disjoint_left.mp hd hza hzb

private def Gain {d} (A B : Finset (Fin d → ℕ)) (i : Fin d) : Prop :=
  ∃ C D : Finset (Fin d → ℕ), C.card = A.card ∧ D.card = B.card ∧ Disjoint C D ∧
    (∀ j, mass C j = mass A j + (if j = i then 1 else 0)) ∧ (∀ j, mass D j = mass B j)

private theorem gain_sink {d} {A B : Finset (Fin d → ℕ)} (i : Fin d) {x}
    (hd : Disjoint A B) (hx : x ∈ A) (hmiss : step i x ∉ A ∪ B) : Gain A B i := by
  classical
  have ha : step i x ∉ A := fun h => hmiss (Finset.mem_union_left _ h)
  have hb : step i x ∉ B := fun h => hmiss (Finset.mem_union_right _ h)
  refine ⟨change A x (step i x),B,change_card hx ha,rfl,?_,?_,fun _ => rfl⟩
  · apply Finset.disjoint_left.mpr
    intro z hz hB
    rcases Finset.mem_insert.mp hz with rfl | he
    · exact hb hB
    · exact Finset.disjoint_left.mp hd (Finset.mem_erase.mp he).2 hB
  · intro j
    have h := change_mass j hx ha
    by_cases hj : j = i <;> simp [step,hj] at h ⊢ <;> omega

private theorem gain_switch {d} {A B : Finset (Fin d → ℕ)} (i : Fin d) {x t}
    (hd : Disjoint A B) (hx : x ∈ A) (hy : step i x ∈ B)
    (ht : t ∈ B) (hty : t ≠ step i x) (hsink : step i t ∉ A ∪ B) : Gain A B i := by
  classical
  let C := change A x (step i x)
  let D := change B (step i x) x
  have hya : step i x ∉ A := fun h => Finset.disjoint_left.mp hd h hy
  have hxb : x ∉ B := fun h => Finset.disjoint_left.mp hd hx h
  have hd' : Disjoint C D := gain_swap_disj hd hx hy
  have ht' : t ∈ D := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hty,ht⟩)
  have hmiss : step i t ∉ C ∪ D := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · rcases Finset.mem_insert.mp h with hh | hh
      · exact hsink (Finset.mem_union_right _ (hh ▸ hy))
      · exact hsink (Finset.mem_union_left _ (Finset.mem_erase.mp hh).2)
    · rcases Finset.mem_insert.mp h with hh | hh
      · exact hsink (Finset.mem_union_left _ (hh ▸ hx))
      · exact hsink (Finset.mem_union_right _ (Finset.mem_erase.mp hh).2)
  have hmiss' : step i t ∉ D ∪ C := by simpa [Finset.union_comm] using hmiss
  obtain ⟨U,V,hU,hV,hdUV,hUm,hVm⟩ := gain_sink i hd'.symm ht' hmiss'
  refine ⟨V,U,hV.trans (change_card hx hya),hU.trans (change_card hy hxb),hdUV.symm,?_,?_⟩
  · intro j
    rw [hVm]
    have h : mass C j + x j = _ := change_mass j hx hya
    by_cases hj : j = i <;> simp only [step, hj, if_true, if_false] at h ⊢ <;> omega
  · intro j
    rw [hUm]
    have h : mass D j + step i x j = _ := change_mass j hy hxb
    by_cases hj : j = i <;> simp only [step, hj, if_true, if_false] at h ⊢ <;> omega

private theorem has_sink {d} (S : Finset (Fin d → ℕ)) (hne : S.Nonempty) (i : Fin d) :
    ∃ a ∈ S, step i a ∉ S := by
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image S (fun x => x i) hne
  refine ⟨a,ha,fun h => ?_⟩
  have he := hmax _ h
  simp [step] at he


private theorem choose_gain {d n : ℕ} {A B : Finset (Fin d → ℕ)}
    (i : Fin d) (budget : ℕ) (hn : 2 ≤ n) (hA : A.card = n) (hB : B.card = n)
    (hd : Disjoint A B) (hlo : mass A i < budget) (hhi : mass B i ≤ budget) :
    Gain A B i ∨ (mass B i < budget ∧ Gain B A i) := by
  classical
  by_cases h : ∃ x ∈ A, step i x ∉ A ∪ B
  · obtain ⟨x,hx,hs⟩ := h; exact Or.inl (gain_sink i hd hx hs)
  have hblocked (x) (hx : x ∈ A) : step i x ∈ A ∪ B :=
    by_contra fun hh => h ⟨x,hx,hh⟩
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hneS : (A ∪ B).Nonempty := hne.mono (Finset.subset_union_left)
  obtain ⟨t,ht,htend⟩ := has_sink (A ∪ B) hneS i
  have htb : t ∈ B := (Finset.mem_union.mp ht).resolve_left (fun hh => htend (hblocked _ hh))
  by_cases hdef : mass B i < budget
  · right
    exact ⟨hdef,gain_sink i hd.symm htb (by simpa [Finset.union_comm] using htend)⟩
  by_cases hswitch : ∃ x ∈ A, step i x ∈ B ∧ ∃ s ∈ B, s ≠ step i x ∧ step i s ∉ A ∪ B
  · obtain ⟨x,hx,hxb,s,hs,hne',hsend⟩ := hswitch
    exact Or.inl (gain_switch i hd hx hxb hs hne' hsend)
  have all_end (x) (hx : x ∈ A) (hy : step i x ∈ B)
      (s) (hs : s ∈ B) (he : step i s ∉ A ∪ B) : s = step i x :=
    by_contra fun hh => hswitch ⟨x,hx,hy,s,hs,hh,he⟩
  obtain ⟨a,ha,haend⟩ := has_sink A hne i
  have hab : step i a ∈ B := (Finset.mem_union.mp (hblocked _ ha)).resolve_left haend
  have hterminal : t = step i a := all_end _ ha hab _ htb htend
  have hS (x) (hx : x ∈ A ∪ B) (hxt : x ≠ t) : step i x ∈ A ∪ B := by
    by_contra hend
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hend (hblocked _ hx)
    · exact hxt ((all_end _ ha hab _ hx hend).trans hterminal.symm)
  have hT (x) (hx : x ∈ insert t A) (hxt : x ≠ t) : step i x ∈ insert t A := by
    have hxa := (Finset.mem_insert.mp hx).resolve_left hxt
    rcases Finset.mem_union.mp (hblocked _ hxa) with hleft | hright
    · exact Finset.mem_insert_of_mem hleft
    · exact Finset.mem_insert.mpr (Or.inl (all_end _ hxa hright _ htb htend).symm)
  let f : (Fin d → ℕ) → ℤ := fun x => (x i : ℤ)
  have hf (x) : f (step i x) = f x + 1 := by simp [f,step]
  have eqS := unique_sink_sum (A ∪ B) t (step i) f ht (step_inj i) hf hS
  have eqT := unique_sink_sum (insert t A) t (step i) f (Finset.mem_insert_self ..) (step_inj i) hf hT
  have htna : t ∉ A := fun hh => Finset.disjoint_left.mp hd hh htb
  have castmass (C : Finset (Fin d → ℕ)) : ∑ x ∈ C, f x = (mass C i : ℤ) := by
    simp [f,mass]
  rw [Finset.sum_union hd, Finset.card_union_of_disjoint hd, hA, hB, castmass,castmass] at eqS
  rw [Finset.sum_insert htna, Finset.card_insert_of_notMem htna, hA, castmass] at eqT
  push_cast at eqS eqT
  have hm : (mass A i : ℤ) < mass B i := by exact_mod_cast (show mass A i < mass B i by omega)
  have hn' : (2:ℤ) ≤ n := by exact_mod_cast hn
  exfalso
  nlinarith [mul_nonneg (show (0:ℤ) ≤ n by positivity) (show (0:ℤ) ≤ n-2 by omega)]

private theorem gain_budget {d} {A B C D : Finset (Fin d → ℕ)} {i : Fin d} {v : Fin d → ℕ}
    (hAv : ∀ j, mass A j ≤ v j) (hBv : ∀ j, mass B j ≤ v j)
    (hdef : mass A i < v i)
    (hC : ∀ j, mass C j = mass A j + (if j = i then 1 else 0))
    (hD : ∀ j, mass D j = mass B j) :
    (∀ j, mass C j ≤ v j) ∧ (∀ j, mass D j ≤ v j) ∧
      (∑ j, ((v j - mass C j) + (v j - mass D j))) <
      ∑ j, ((v j - mass A j) + (v j - mass B j)) := by
  classical
  refine ⟨?_,fun j => hD j ▸ hBv j,?_⟩
  · intro j
    rw [hC]
    by_cases h : j = i
    · subst j; simp; omega
    · simp [h,hAv]
  · apply Finset.sum_lt_sum
    · intro j _
      rw [hC,hD]
      by_cases h : j = i <;> simp [h] <;> omega
    · refine ⟨i,Finset.mem_univ _,?_⟩
      rw [hC,hD]
      simp; omega

theorem inflate_vectors {d n : ℕ} (v : Fin d → ℕ)
    (A B : Finset (Fin d → ℕ)) (hn : 2 ≤ n) (hA : A.card = n) (hB : B.card = n)
    (hd : Disjoint A B) (hAv : ∀ i, (∑ x ∈ A, x i) ≤ v i) (hBv : ∀ i, (∑ x ∈ B, x i) ≤ v i) :
    ∃ A' B' : Finset (Fin d → ℕ), A'.card = n ∧ B'.card = n ∧ Disjoint A' B' ∧
      (∀ i, ∑ x ∈ A', x i = v i) ∧ (∀ i, ∑ x ∈ B', x i = v i) := by
  classical
  change ∀ i, mass A i ≤ v i at hAv
  change ∀ i, mass B i ≤ v i at hBv
  let deficit (C D : Finset (Fin d → ℕ)) := ∑ i, ((v i - mass C i) + (v i - mass D i))
  generalize hr : deficit A B = k
  induction k using Nat.strong_induction_on generalizing A B with
  | h k ih =>
    have advance {U V : Finset (Fin d → ℕ)} (hu : U.card = n) (hv : V.card = n)
        (hU : ∀ j, mass U j ≤ v j) (hV : ∀ j, mass V j ≤ v j) (hk : deficit U V = k)
        (i : Fin d) (hdef : mass U i < v i) (hg : Gain U V i) :
        ∃ A' B' : Finset (Fin d → ℕ), A'.card = n ∧ B'.card = n ∧ Disjoint A' B' ∧
          (∀ i, ∑ x ∈ A', x i = v i) ∧ (∀ i, ∑ x ∈ B', x i = v i) := by
      obtain ⟨C,D,hc,hd',hdis,hCm,hDm⟩ := hg
      obtain ⟨hcv,hdv,hlt⟩ := gain_budget hU hV hdef hCm hDm
      have hh : deficit C D < k := hk ▸ hlt
      exact ih _ hh C D (hc.trans hu) (hd'.trans hv) hdis hcv hdv rfl
    have rev : deficit B A = k := by simpa [deficit,add_comm] using hr
    by_cases da : ∃ i, mass A i < v i
    · obtain ⟨i,hi⟩ := da
      rcases choose_gain i (v i) hn hA hB hd hi (hBv i) with hg | ⟨hb,hg⟩
      · exact advance hA hB hAv hBv hr i hi hg
      · exact advance hB hA hBv hAv rev i hb hg
    by_cases db : ∃ i, mass B i < v i
    · obtain ⟨i,hi⟩ := db
      rcases choose_gain i (v i) hn hB hA hd.symm hi (hAv i) with hg | ⟨ha,hg⟩
      · exact advance hB hA hBv hAv rev i hi hg
      · exact advance hA hB hAv hBv hr i ha hg
    exact ⟨A,B,hA,hB,hd,fun i => Nat.le_antisymm (hAv i) (Nat.le_of_not_lt (fun h => da ⟨i,h⟩)),
      fun i => Nat.le_antisymm (hBv i) (Nat.le_of_not_lt (fun h => db ⟨i,h⟩))⟩

end A354457

/- NumberBridge: complete formal component. -/
open scoped BigOperators

namespace A354457

noncomputable def decode {d : ℕ} (p : Fin d → ℕ) (v : Fin d → ℕ) : ℕ :=
  ∏ i, p i ^ v i

def encode {d : ℕ} (p : Fin d → ℕ) (m : ℕ) : Fin d → ℕ :=
  fun i => m.factorization (p i)

theorem decode_ne_zero {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (v : Fin d → ℕ) : decode p v ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hp i).ne_zero

theorem encode_decode {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (v : Fin d → ℕ) : encode p (decode p v) = v := by
  funext i
  simp only [encode, decode]
  rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hp j).ne_zero)]
  simp only [Finsupp.finsetSum_apply, (hp _).factorization_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    exact Finsupp.single_eq_of_ne (hinj.ne hji.symm)
  · simp

theorem decode_injective {d : ℕ} (p : Fin d → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) : Function.Injective (decode p) := by
  intro v w h
  have := congrArg (encode p) h
  simpa only [encode_decode p hp hinj] using this

theorem decode_sum {d : ℕ} (p : Fin d → ℕ) (S : Finset (Fin d → ℕ)) :
    decode p (fun i => ∑ x ∈ S, x i) = ∏ x ∈ S, decode p x := by
  classical
  simp only [decode]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_pow_eq_pow_sum S (fun x => x i) (p i)).symm

theorem decode_encode_of_support {d : ℕ} (p : Fin d → ℕ)
    (hinj : Function.Injective p) {m : ℕ} (hm : m ≠ 0)
    (hsupport : m.factorization.support ⊆ Finset.univ.image p) :
    decode p (encode p m) = m := by
  classical
  unfold decode encode
  rw [← Finset.prod_image (f := fun q : ℕ => q ^ m.factorization q)
    (s := Finset.univ) hinj.injOn]
  calc
    (∏ q ∈ Finset.univ.image p, q ^ m.factorization q) =
        ∏ q ∈ m.factorization.support, q ^ m.factorization q := by
      symm
      apply Finset.prod_subset hsupport
      intro q _ hq
      simp [Finsupp.notMem_support_iff.mp hq]
    _ = m := Nat.prod_factorization_pow_eq_self hm

theorem balanced_products_of_vector_balancing
    (hvector : ∀ {d n : ℕ} (v : Fin d → ℕ) (U : Finset (Fin d → ℕ)),
      2 ≤ n → U.card = 2 * n →
      (∀ i, (∑ x ∈ U, x i) = 2 * v i) →
      ∃ A B : Finset (Fin d → ℕ), A.card = n ∧ B.card = n ∧
        Disjoint A B ∧ (∀ i, ∑ x ∈ A, x i = v i) ∧
        (∀ i, ∑ x ∈ B, x i = v i))
    {n m : ℕ} (hn : 2 ≤ n) (U : Finset ℕ) (hzero : 0 ∉ U)
    (hcard : U.card = 2 * n) (hprod : U.prod id = m ^ 2) :
    ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
      A.card = n ∧ B.card = n ∧ A.prod id = m ∧ B.prod id = m := by
  classical
  change (∏ x ∈ U, x) = m ^ 2 at hprod
  have hu : ∀ x ∈ U, x ≠ 0 := by
    intro x hx h
    subst x
    exact hzero hx
  have hm : m ≠ 0 := by
    intro h
    have hz : U.prod id ≠ 0 := Finset.prod_ne_zero_iff.mpr hu
    exact hz (by simpa [h] using hprod)
  let P : Finset ℕ := (insert m U).biUnion Nat.primeFactors
  let d := P.card
  let p : Fin d → ℕ := P.orderEmbOfFin rfl
  have hp_inj : Function.Injective p := (P.orderEmbOfFin rfl).injective
  have hp_mem : ∀ i, p i ∈ P := Finset.orderEmbOfFin_mem P rfl
  have hp : ∀ i, (p i).Prime := by
    intro i
    obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp (hp_mem i)
    exact Nat.prime_of_mem_primeFactors hx
  have hP : Finset.univ.image p = P := Finset.image_orderEmbOfFin_univ P rfl
  have hcover : ∀ x ∈ insert m U, x.factorization.support ⊆ Finset.univ.image p := by
    intro x hx q hq
    rw [hP]
    exact Finset.mem_biUnion.mpr ⟨x, hx, hq⟩
  have hdecode : ∀ x ∈ U, decode p (encode p x) = x := by
    intro x hx
    exact decode_encode_of_support p hp_inj (hu x hx) (hcover x (Finset.mem_insert_of_mem hx))
  have hdecode_m : decode p (encode p m) = m :=
    decode_encode_of_support p hp_inj hm (hcover m (Finset.mem_insert_self _ _))
  have henc_inj : Set.InjOn (encode p) U := by
    intro x hx y hy h
    have := congrArg (decode p) h
    simpa only [hdecode x hx, hdecode y hy] using this
  let V := U.image (encode p)
  have hVcard : V.card = 2 * n := by
    rw [Finset.card_image_iff.mpr henc_inj]
    exact hcard
  have hVsum : ∀ i, (∑ x ∈ V, x i) = 2 * encode p m i := by
    intro i
    rw [Finset.sum_image]
    · have h := congrArg (fun f : ℕ →₀ ℕ => f (p i))
        (Nat.factorization_prod hu)
      rw [hprod, Nat.factorization_pow] at h
      simpa [encode, Finsupp.finsetSum_apply] using h.symm
    · exact henc_inj
  obtain ⟨S, T, hScard, hTcard, hdis, hSsum, hTsum⟩ :=
    hvector (encode p m) V hn hVcard hVsum
  refine ⟨S.image (decode p), T.image (decode p), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.mem_image, not_exists, not_and] using
      (fun x (_ : x ∈ S) => decode_ne_zero p hp x)
  · simpa only [Finset.mem_image, not_exists, not_and] using
      (fun x (_ : x ∈ T) => decode_ne_zero p hp x)
  · exact (Finset.disjoint_image (decode_injective p hp hp_inj)).mpr hdis
  · rw [Finset.card_image_iff.mpr (decode_injective p hp hp_inj).injOn, hScard]
  · rw [Finset.card_image_iff.mpr (decode_injective p hp hp_inj).injOn, hTcard]
  · rw [Finset.prod_image (decode_injective p hp hp_inj).injOn]
    simpa only [Function.comp_apply, id_eq, ← decode_sum, hSsum] using hdecode_m
  · rw [Finset.prod_image (decode_injective p hp hp_inj).injOn]
    simpa only [Function.comp_apply, id_eq, ← decode_sum, hTsum] using hdecode_m

theorem admissible_products_equal {n : ℕ}
    (hproducts : ∀ (m : ℕ) (U : Finset ℕ), 0 ∉ U → U.card = 2 * n →
      U.prod id = m ^ 2 →
      ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
        A.card = n ∧ B.card = n ∧ A.prod id = m ∧ B.prod id = m) :
    {m : ℕ | ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
      A.card = n ∧ B.card = n ∧ A.prod id = m ∧ B.prod id = m} =
    {m : ℕ | ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧ U.prod id = m ^ 2} := by
  ext m
  constructor
  · rintro ⟨A, B, hAz, hBz, hd, hAc, hBc, hAp, hBp⟩
    refine ⟨A ∪ B, ?_, ?_, ?_⟩
    · simpa only [Finset.mem_union, not_or] using And.intro hAz hBz
    · rw [Finset.card_union_of_disjoint hd, hAc, hBc, two_mul]
    · rw [Finset.prod_union hd, hAp, hBp, pow_two]
  · rintro ⟨U, hz, hc, hp⟩
    exact hproducts m U hz hc hp

theorem minima_eq_of_square_balancing {n : ℕ}
    (hproducts : ∀ (m : ℕ) (U : Finset ℕ), 0 ∉ U → U.card = 2 * n →
      U.prod id = m ^ 2 →
      ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
        A.card = n ∧ B.card = n ∧ A.prod id = m ∧ B.prod id = m) :
    sInf {m : ℕ | ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
      A.card = n ∧ B.card = n ∧ A.prod id = m ∧ B.prod id = m} =
    sInf {m : ℕ | ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧ U.prod id = m ^ 2} :=
  congrArg sInf (admissible_products_equal hproducts)

end A354457

/- VectorBalance: complete formal component. -/
namespace A354457

theorem vector_balancing {d n : ℕ} (v : Fin d → ℕ)
    (U : Finset (Fin d → ℕ)) (hn : 2 ≤ n) (hcard : U.card = 2 * n)
    (hsum : ∀ i, (∑ x ∈ U, x i) = 2 * v i) :
    ∃ A B : Finset (Fin d → ℕ), A.card = n ∧ B.card = n ∧
      Disjoint A B ∧ (∀ i, ∑ x ∈ A, x i = v i) ∧
      (∀ i, ∑ x ∈ B, x i = v i) := by
  obtain ⟨D, hDcard, hdown, hDsum⟩ := downCompression U
  obtain ⟨A, B, hdis, _, hAcard, hBcard, hround⟩ :=
    downset_rounding D hdown (hDcard.trans hcard)
  apply inflate_vectors v A B hn hAcard hBcard hdis
  · intro i
    have h₁ := (hround i).1
    have h₂ := hDsum i
    rw [hsum] at h₂
    omega
  · intro i
    have h₁ := (hround i).2
    have h₂ := hDsum i
    rw [hsum] at h₂
    omega

theorem square_balancing {n m : ℕ} (hn : 2 ≤ n) (U : Finset ℕ)
    (hzero : 0 ∉ U) (hcard : U.card = 2 * n) (hprod : U.prod id = m ^ 2) :
    ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
      A.card = n ∧ B.card = n ∧ A.prod id = m ∧ B.prod id = m :=
  balanced_products_of_vector_balancing vector_balancing hn U hzero hcard hprod

theorem full_minima_equality (n : ℕ) (hn : 2 ≤ n) :
    sInf {m : ℕ | ∃ A B : Finset ℕ, 0 ∉ A ∧ 0 ∉ B ∧ Disjoint A B ∧
      A.card = n ∧ B.card = n ∧ A.prod id = m ∧ B.prod id = m} =
    sInf {m : ℕ | ∃ U : Finset ℕ, 0 ∉ U ∧ U.card = 2 * n ∧ U.prod id = m ^ 2} :=
  minima_eq_of_square_balancing fun _ U hz hc hp => square_balancing hn U hz hc hp

end A354457

theorem OMA.solution : type_of% @OMA.S_oeis_a354457.main := by
  intro n hn
  exact A354457.full_minima_equality n hn
