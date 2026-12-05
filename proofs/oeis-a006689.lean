import OMAStatements.S_oeis_a006689
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max

/-!
A breadth-first numbering labels states in order of discovery, starting with the
initial state and scanning each state's two ordered transitions. We obtain the
canonical table by minimizing the serialized table over all initial-state-preserving
relabelings, and show that two such discovery-ordered tables in the same isomorphism
class agree. The normalization is the binary-alphabet case of the representation in
Almeida, Moreira and Reis, *On the representation of finite automata*
(https://arxiv.org/abs/0906.2477).

A prefix can choose any of the discovered states as its next target, or choose
one fresh state. Splitting at the last transition gives the registered triangle
recurrence, and a full table closes by taking an old target.
-/

namespace OMA.A006689

/-- Scan the two transitions of each discovered state in order, beginning with the initial state. -/
inductive Prefix : ℕ → ℕ → Type
  | seed : Prefix 1 0
  | old {s j : ℕ} (pre : Prefix s j) (room : j < 2*s) (target : Fin s) : Prefix s (j+1)
  | fresh {s j : ℕ} (pre : Prefix s j) (room : j < 2*s) : Prefix (s+1) (j+1)

abbrev Complete (n : ℕ) := Prefix n (2*n)

def Prefix.values : Prefix s j → List ℕ
  | .seed => []
  | .old pre _ target => pre.values ++ [target.val]
  | @Prefix.fresh s _ pre _ => pre.values ++ [s]

theorem Prefix.values_length (pre : Prefix s j) : pre.values.length = j := by
  induction pre <;> simp_all [Prefix.values]

theorem Prefix.seen_pos (pre : Prefix s j) : 0 < s := by
  induction pre <;> omega

theorem Prefix.seen_le_scanned (pre : Prefix s j) : s ≤ j + 1 := by
  induction pre <;> omega

theorem Prefix.scanned_upper (pre : Prefix s j) : j ≤ 2*s := by
  cases pre <;> omega

theorem Prefix.values_lt (pre : Prefix s j) {x : ℕ} (hx : x ∈ pre.values) : x < s := by
  induction pre with
  | seed => simp [Prefix.values] at hx
  | old p room target ih =>
    simp only [Prefix.values, List.mem_append, List.mem_singleton] at hx
    exact hx.elim ih (fun e => e.symm ▸ target.isLt)
  | fresh p room ih =>
    simp only [Prefix.values, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (fun h => (ih h).trans (Nat.lt_succ_self _))
      (fun h => h.symm ▸ Nat.lt_succ_self _)

theorem Prefix.mem_values_of_pos (pre : Prefix s j) {x : ℕ} (hx : 0 < x) (hxs : x < s) :
    x ∈ pre.values := by
  induction pre with
  | seed => omega
  | old p room target ih => exact List.mem_append_left _ (ih hxs)
  | @fresh s j p room ih =>
    by_cases h : x < s
    · exact List.mem_append_left _ (ih h)
    · exact List.mem_append_right _ (List.mem_singleton.mpr (by omega))

end OMA.A006689

namespace OMA.A006689

/-- Labels available after the first `j` outgoing edges have been scanned. -/
def seenLabels (w : List ℕ) (j : ℕ) : Finset ℕ :=
  insert 0 (w.take j).toFinset

def ValidList (w : List ℕ) : Prop :=
  ∀ j (hj : j < w.length), j < 2 * (seenLabels w j).card ∧
    w[j] ≤ (seenLabels w j).card

/-- The serialized transition table of a binary automaton in discovery order. -/
def NormalList (n : ℕ) (w : List ℕ) : Prop :=
  w.length = 2*n ∧ (∀ x ∈ w, x < n) ∧ ValidList w

end OMA.A006689

namespace OMA.A006689

open Finset

theorem seenLabels_mono (w : List ℕ) {j k : ℕ} (h : j ≤ k) :
    seenLabels w j ⊆ seenLabels w k := by
  intro x hx
  simp only [seenLabels, Finset.mem_insert, List.mem_toFinset] at hx ⊢
  exact hx.imp_right (fun hm => (List.take_sublist_take_left (l := w) h).subset hm)

theorem seenLabels_succ {w : List ℕ} {j : ℕ} (hj : j < w.length) :
    seenLabels w (j+1) = insert w[j] (seenLabels w j) := by
  ext x
  simp only [seenLabels, List.take_succ_eq_append_getElem hj, Finset.mem_insert,
    List.mem_toFinset, List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

theorem seenLabels_range {w : List ℕ} (h : ValidList w) (j : ℕ) (hj : j ≤ w.length) :
    seenLabels w j = range (seenLabels w j).card := by
  induction j with
  | zero => simp [seenLabels, range_one]
  | succ j ih =>
    have hlt : j < w.length := hj
    have hp := ih hlt.le
    obtain ⟨_, hx⟩ := h j hlt
    let s := (seenLabels w j).card
    change w[j] ≤ s at hx
    change seenLabels w j = range s at hp
    rw [seenLabels_succ hlt, hp]
    by_cases hi : w[j] < s
    · rw [Finset.insert_eq_of_mem (mem_range.mpr hi), card_range]
    · have he : w[j] = s := by omega
      rw [he, ← Finset.range_add_one, card_range]

theorem seenLabels_full {n : ℕ} {w : List ℕ} (hn : 1 ≤ n) (h : NormalList n w) :
    seenLabels w w.length = range n := by
  obtain ⟨hlen, hbound, hv⟩ := h
  rw [seenLabels_range hv _ le_rfl]
  congr
  have hub : (seenLabels w w.length).card ≤ n := by
    rw [← card_range n]
    apply card_le_card
    intro x hx
    simp only [seenLabels, List.take_length, Finset.mem_insert, List.mem_toFinset] at hx
    exact mem_range.mpr (hx.elim (fun h => h ▸ hn) (hbound x))
  let j := w.length - 1
  have hj : j < w.length := by dsimp [j]; omega
  obtain ⟨hroom, _⟩ := hv j hj
  have hcard := card_le_card (seenLabels_mono w hj.le)
  dsimp [j] at hroom hcard
  omega

private theorem seenLabels_prefix {s j : ℕ} (p : Prefix s j) :
    seenLabels p.values j = range s := by
  ext x
  have ht : p.values.take j = p.values := by
    simpa only [p.values_length] using (List.take_length (l := p.values))
  simp only [seenLabels, ht, Finset.mem_insert, List.mem_toFinset, mem_range]
  constructor
  · rintro (rfl | h)
    · exact p.seen_pos
    · exact p.values_lt h
  · intro hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · exact Or.inr (p.mem_values_of_pos (Nat.pos_of_ne_zero hx0) hx)

private theorem valid_snoc {w : List ℕ} {a : ℕ} (h : ValidList w)
    (hroom : w.length < 2*(seenLabels w w.length).card)
    (ha : a ≤ (seenLabels w w.length).card) : ValidList (w ++ [a]) := by
  intro j hj
  by_cases hjw : j < w.length
  · have hseen : seenLabels (w ++ [a]) j = seenLabels w j := by
      simp [seenLabels, List.take_append_of_le_length hjw.le]
    rw [hseen, List.getElem_append_left hjw]
    exact h j hjw
  · have e : j = w.length := by simp only [List.length_append, List.length_singleton] at hj; omega
    subst j
    have hseen : seenLabels (w ++ [a]) w.length = seenLabels w w.length := by
      simp [seenLabels, List.take_append_of_le_length le_rfl]
    rw [hseen]
    refine ⟨hroom, ?_⟩
    simpa using ha

theorem prefix_values_valid {s j : ℕ} (p : Prefix s j) : ValidList p.values := by
  induction p with
  | seed =>
    simp [ValidList, Prefix.values]
  | old p h t ih =>
    rw [Prefix.values]
    apply valid_snoc ih
    · rw [p.values_length, seenLabels_prefix, card_range]
      exact h
    · rw [p.values_length, seenLabels_prefix, card_range]
      exact t.isLt.le
  | fresh p h ih =>
    rw [Prefix.values]
    apply valid_snoc ih
    · rw [p.values_length, seenLabels_prefix, card_range]
      exact h
    · rw [p.values_length, seenLabels_prefix, card_range]

private def castPrefix {s t j k : ℕ} (hs : s = t) (hj : j = k)
    (p : Prefix s j) : Prefix t k := by
  cases hs
  cases hj
  exact p

private theorem cast_values {s t j k : ℕ} (hs : s = t) (hj : j = k) (p : Prefix s j) :
    (castPrefix hs hj p).values = p.values := by
  cases hs
  cases hj
  rfl

private theorem exists_prefix_take {w : List ℕ} (h : ValidList w) (j : ℕ) (hj : j ≤ w.length) :
    ∃ p : Prefix (seenLabels w j).card j, p.values = w.take j := by
  induction j with
  | zero =>
    have hs : 1 = (seenLabels w 0).card := by simp [seenLabels]
    exact ⟨castPrefix hs rfl Prefix.seed, (cast_values hs rfl Prefix.seed).trans (by simp [Prefix.values])⟩
  | succ j ih =>
    have hj' : j < w.length := hj
    obtain ⟨pre, hpre⟩ := ih hj'.le
    let s := (seenLabels w j).card
    obtain ⟨hroom, ha⟩ := h j hj'
    have hseen : seenLabels w j = range s := seenLabels_range h j hj'.le
    by_cases hlt : w[j] < s
    · have hs : s = (seenLabels w (j+1)).card := by
        rw [seenLabels_succ hj', hseen, Finset.insert_eq_of_mem (mem_range.mpr hlt), card_range]
      let old : Prefix s (j+1) := Prefix.old pre hroom ⟨w[j], hlt⟩
      refine ⟨castPrefix hs rfl old, (cast_values hs rfl old).trans ?_⟩
      change pre.values ++ [w[j]] = w.take (j+1)
      rw [hpre, List.take_succ_eq_append_getElem hj']
    · have he : w[j] = s := by
        change w[j] ≤ s at ha
        omega
      have hs : s+1 = (seenLabels w (j+1)).card := by
        rw [seenLabels_succ hj', hseen, he, ← Finset.range_add_one, card_range]
      let fresh : Prefix (s+1) (j+1) := Prefix.fresh pre hroom
      refine ⟨castPrefix hs rfl fresh, (cast_values hs rfl fresh).trans ?_⟩
      change pre.values ++ [s] = w.take (j+1)
      rw [hpre, List.take_succ_eq_append_getElem hj', he]

private theorem prefix_seen_eq_of_values_eq {s t j : ℕ} {p : Prefix s j} {q : Prefix t j}
    (h : p.values = q.values) : s = t := by
  have e : range s = range t := by rw [← seenLabels_prefix p, h, seenLabels_prefix q]
  simpa only [card_range] using congrArg Finset.card e

private theorem prefix_values_injective (s j : ℕ) : Function.Injective (@Prefix.values s j) := by
  intro p q h
  induction j generalizing s with
  | zero => cases p; cases q; rfl
  | succ j ih =>
    cases p with
    | old p hp t =>
      cases q with
      | old q hq u =>
        obtain ⟨hpre, hlast⟩ := List.append_inj' h (by simp)
        have h' := ih _ hpre
        have ht : t = u := Fin.ext (List.cons.inj hlast).1
        subst q
        subst u
        rfl
      | fresh q hq =>
        have hv := List.append_inj_left' h (by simp)
        have he := prefix_seen_eq_of_values_eq hv
        omega
    | fresh p hp =>
      cases q with
      | old q hq u =>
        have hv := List.append_inj_left' h (by simp)
        have he := prefix_seen_eq_of_values_eq hv
        omega
      | fresh q hq =>
        have hv := List.append_inj_left' h (by simp)
        have he := ih _ hv
        subst q
        rfl

/-- The indexed construction and valid discovery-order words encode the same tables. -/
noncomputable def normalListEquiv (n : ℕ) (hn : 1 ≤ n) :
    {w : List ℕ // NormalList n w} ≃ Complete n :=
  (Equiv.ofBijective (fun p : Complete n =>
    (⟨p.values, p.values_length, fun _ => p.values_lt, prefix_values_valid p⟩ :
      {w : List ℕ // NormalList n w})) (by
    constructor
    · intro p q he
      exact prefix_values_injective n (2*n) (congrArg Subtype.val he)
    · intro W
      obtain ⟨p, hp⟩ := exists_prefix_take W.property.2.2 W.val.length le_rfl
      have hs : (seenLabels W.val W.val.length).card = n := by
        rw [seenLabels_full hn W.property, card_range]
      have hj := W.property.1
      refine ⟨castPrefix hs hj p, Subtype.ext ((cast_values hs hj p).trans ?_)⟩
      simpa using hp)).symm


end OMA.A006689

namespace OMA.A006689

open OMA.S_oeis_a006689

private abbrev Guard (h : Prop) := {_u : Unit // h}

private theorem guard_card (p : Prop) [Decidable p] :
    Nat.card (Guard p) = if p then 1 else 0 := by
  by_cases h : p
  · rw [if_pos h]
    exact Nat.card_of_subsingleton (⟨(), h⟩ : Guard p)
  · rw [if_neg h]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun x => h x.property⟩)

private def seedEquiv (s : ℕ) : Prefix s 0 ≃ Guard (s = 1) where
  toFun p := by cases p; exact ⟨(), rfl⟩
  invFun h := h.property.symm ▸ Prefix.seed
  left_inv p := by cases p; rfl
  right_inv h := by apply Subsingleton.elim

private def splitPrefix (s j : ℕ) : Prefix (s+1) (j+1) ≃
    (Prefix (s+1) j × Fin (s+1) × Guard (j < 2 * (s+1))) ⊕
      (Prefix s j × Guard (j < 2 * s)) where
  toFun p :=
    match p with
    | .old pre h t => Sum.inl (pre, t, ⟨(), h⟩)
    | .fresh pre h => Sum.inr (pre, ⟨(), h⟩)
  invFun x :=
    match x with
    | Sum.inl (pre, t, h) => .old pre h.property t
    | Sum.inr (pre, h) => .fresh pre h.property
  left_inv p := by cases p <;> rfl
  right_inv x := by
    rcases x with ⟨pre, t, ⟨⟨⟩, h⟩⟩ | ⟨pre, ⟨⟨⟩, h⟩⟩ <;> rfl

private instance zeroPrefix_isEmpty (j : ℕ) : IsEmpty (Prefix 0 j) :=
  ⟨fun pre => Nat.lt_irrefl 0 pre.seen_pos⟩

private theorem prefix_finite (s j : ℕ) : Finite (Prefix s j) := by
  induction j generalizing s with
  | zero => exact Finite.of_equiv _ (seedEquiv s).symm
  | succ j ih =>
    cases s with
    | zero => infer_instance
    | succ s =>
      have (t : ℕ) : Finite (Prefix t j) := ih t
      exact Finite.of_equiv _ (splitPrefix s j).symm

private theorem card_empty_prefix {s j : ℕ} (h : j+1 < s) :
    Nat.card (Prefix s j) = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun pre => (Nat.not_le_of_gt h) pre.seen_le_scanned⟩)

private theorem card_prefix_step (s j : ℕ) :
    Nat.card (Prefix (s+1) (j+1)) =
      (if j < 2*(s+1) then (s+1) * Nat.card (Prefix (s+1) j) else 0) +
        (if j < 2*s then Nat.card (Prefix s j) else 0) := by
  have (t l : ℕ) : Finite (Prefix t l) := prefix_finite t l
  rw [Nat.card_congr (splitPrefix s j), Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_fin, guard_card, guard_card]
  by_cases hp : j < 2*(s+1) <;> by_cases hq : j < 2*s <;> simp_all [Nat.mul_comm]

private theorem triangle_step (s k : ℕ) (hk : 1 < k) :
    P (s+1) k =
      if k = s+1 then s * P (s+1) (k-1)
      else if k < s+1 then P s k + s * P (s+1) (k-1) else 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t+2 := ⟨k-2, by omega⟩
  rw [P] <;> first | rfl | omega

private theorem card_prefix_triangle (s j : ℕ) (hs : 0 < s) (hfill : s ≤ j+1) (hroom : j < 2*s) :
    Nat.card (Prefix s j) = P (s+1) (j+2-s) := by
  induction j generalizing s with
  | zero =>
    obtain rfl : s = 1 := by omega
    rw [Nat.card_congr (seedEquiv 1), guard_card]
    simp [P]
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [card_prefix_step, if_pos (by omega : j < 2*(s+1))]
    have hindex : j+1+2-(s+1) = j+2-s := by omega
    rw [hindex]
    by_cases hfirst : s = j+1
    · have hbefore : j+1 < s+1 := by omega
      have hroom' : j < 2*s := by omega
      rw [card_empty_prefix hbefore, if_pos hroom', mul_zero, zero_add,
        ih s (by omega) (by omega) hroom', show j+2-s=1 by omega]
      simp [P]
    · have hold : s+1 ≤ j+1 := by omega
      have hnext : 1 < j+2-s := by omega
      have hshift : j+2-(s+1) = j+2-s-1 := by omega
      rw [ih (s+1) (by omega) hold (by omega), hshift, triangle_step (s+1) _ hnext]
      by_cases hdiag : j+2-s = s+2
      · have hnot : ¬ j < 2*s := by omega
        rw [if_pos (by omega : j+2-s=s+1+1), if_neg hnot, add_zero]
      · have hlt : j+2-s < s+1+1 := by omega
        have hfresh : j < 2*s := by omega
        rw [if_neg (by omega : ¬ j+2-s=s+1+1), if_pos hlt, if_pos hfresh,
          ih s (by omega) (by omega) hfresh, Nat.add_comm]

theorem complete_card (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Complete n) = n * P (n+1) (n+1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let j := 2*(s+1)-1
  unfold Complete
  rw [show 2*(s+1) = j+1 by dsimp [j]; omega, card_prefix_step,
    if_pos (by dsimp [j]; omega : j < 2*(s+1)), if_neg (by dsimp [j]; omega : ¬ j < 2*s),
    add_zero, card_prefix_triangle (s+1) j (by omega) (by dsimp [j]; omega) (by dsimp [j]; omega),
    show j+2-(s+1)=s+1+1 by dsimp [j]; omega]

theorem exact_from_canonical
    (h : ∀ n : ℕ, 1 ≤ n → Quot (icdaIso n) ≃ Complete n) :
    type_of% @OMA.S_oeis_a006689.main := by
  intro n hn
  exact (Nat.card_congr (h n hn)).trans (complete_card n hn)


end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

def source {n : ℕ} (j : Fin (2*n)) : Fin n := ⟨j.val/2,by have := j.isLt; omega⟩
def letter {n : ℕ} (j : Fin (2*n)) : Fin 2 := ⟨j.val%2,by omega⟩
def flat {n : ℕ} (q : Fin n) (c : Fin 2) : Fin (2*n) :=
  ⟨2*q.val+c.val,by have := q.isLt; have := c.isLt; omega⟩

@[simp] theorem source_flat {n : ℕ} (q : Fin n) (c : Fin 2) : source (flat q c)=q := by
  apply Fin.ext
  dsimp [source,flat]
  have := c.isLt
  omega

@[simp] theorem letter_flat {n : ℕ} (q : Fin n) (c : Fin 2) : letter (flat q c)=c := by
  apply Fin.ext
  dsimp [letter,flat]
  have := c.isLt
  omega

@[simp] theorem flat_source_letter {n : ℕ} (j : Fin (2*n)) : flat (source j) (letter j)=j := by
  apply Fin.ext
  dsimp [flat,source,letter]
  omega


def entry {n : ℕ} (A : ICDA n) (j : Fin (2*n)) : Fin n :=
  A.trans (source j) (letter j)

def entries {n : ℕ} (A : ICDA n) : List ℕ :=
  List.ofFn (fun j : Fin (2*n) => (entry A j).val)

def table {n : ℕ} (A : ICDA n) : List ℕ := A.init.val::entries A

@[simp] theorem entries_length {n : ℕ} (A : ICDA n) : (entries A).length=2*n := by
  simp [entries]

@[simp] theorem entries_get {n : ℕ} (A : ICDA n) (j : ℕ) (hj : j<2*n) :
    (entries A)[j]'(by simpa using hj)=(entry A ⟨j,hj⟩).val := by
  simp [entries]

@[simp] theorem entry_flat {n : ℕ} (A : ICDA n) (q : Fin n) (c : Fin 2) :
    entry A (flat q c)=A.trans q c := by simp [entry]

theorem table_injective (n : ℕ) : Function.Injective (@table n) := by
  intro A B h
  have hi : A.init=B.init := Fin.ext (List.cons.inj h).1
  have he : entries A=entries B := (List.cons.inj h).2
  have ht : A.trans=B.trans := by
    funext q c
    apply Fin.ext
    have hh := congrArg (fun l : List ℕ => l[(flat q c).val]?) he
    simp only [entries,List.getElem?_ofFn,dif_pos (flat q c).isLt,Option.some.injEq] at hh
    change (entry A (flat q c)).val=(entry B (flat q c)).val at hh
    simpa only [entry_flat] using hh
  cases A
  cases B
  cases hi
  cases ht
  rfl

def relabelTrans {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n)) (q : Fin n) (c : Fin 2) : Fin n :=
  σ (A.trans (σ.symm q) c)

theorem relabel_fold {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n))
    (w : List (Fin 2)) (q : Fin n) :
    w.foldl (relabelTrans A σ) (σ q)=σ (w.foldl A.trans q) := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih =>
    simp only [List.foldl_cons,relabelTrans,Equiv.symm_apply_apply]
    exact ih (A.trans q c)

def relabel {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n)) : ICDA n where
  init := σ A.init
  trans := relabelTrans A σ
  connected := by
    intro q
    obtain ⟨w,hw⟩ := A.connected (σ.symm q)
    exact ⟨w,by rw [relabel_fold,hw]; exact σ.apply_symm_apply q⟩

theorem iso_relabel {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n)) :
    icdaIso n A (relabel A σ) := by
  refine ⟨σ,rfl,?_⟩
  intro q c
  simp only [relabel,relabelTrans,Equiv.symm_apply_apply]

theorem iso_refl {n : ℕ} (A : ICDA n) : icdaIso n A A := by
  exact ⟨Equiv.refl _,rfl,fun _ _=>rfl⟩

theorem iso_symm {n : ℕ} {A B : ICDA n} (h : icdaIso n A B) : icdaIso n B A := by
  obtain ⟨σ,hi,ht⟩ := h
  refine ⟨σ.symm,?_,?_⟩
  · rw [←hi]; exact σ.symm_apply_apply _
  · intro q c
    apply σ.injective
    rw [σ.apply_symm_apply]
    have hh := ht (σ.symm q) c
    rw [σ.apply_symm_apply] at hh
    exact hh.symm

theorem iso_trans {n : ℕ} {A B C : ICDA n}
    (h : icdaIso n A B) (h' : icdaIso n B C) : icdaIso n A C := by
  obtain ⟨σ,hi,ht⟩ := h
  obtain ⟨τ,hi',ht'⟩ := h'
  refine ⟨σ.trans τ,?_,?_⟩
  · change τ (σ A.init)=C.init
    rw [hi,hi']
  · intro q c
    change τ (σ (A.trans q c))=C.trans (τ (σ q)) c
    rw [ht,ht']

theorem entry_mem_seen {n : ℕ} (A : ICDA n) (j : ℕ)
    (i : Fin (2*n)) (hi : i.val<j) :
    (entry A i).val∈seenLabels (entries A) j := by
  apply mem_insert_of_mem
  apply List.mem_toFinset.mpr
  apply List.mem_take_iff_getElem.mpr
  exact ⟨i.val,by simp only [entries_length]; omega,by simp⟩

theorem seen_zero {n : ℕ} (A : ICDA n) : 0∈seenLabels (entries A) 0 := by
  simp [seenLabels]

theorem entries_lt {n : ℕ} (A : ICDA n) : ∀x∈entries A,x<n := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact (entry A i).isLt

end
end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

theorem relabel_comp {n : ℕ} (A : ICDA n) (σ τ : Equiv.Perm (Fin n)) :
    relabel (relabel A σ) τ=relabel A (σ.trans τ) := rfl

def orbitTables {n : ℕ} (A : ICDA n) : Finset (List ℕ) :=
  univ.image (fun σ : Equiv.Perm (Fin n) => table (relabel A σ))

theorem orbitTables_nonempty {n : ℕ} (A : ICDA n) : (orbitTables A).Nonempty :=
  ⟨table (relabel A (Equiv.refl _)),mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩

theorem exists_least_iso {n : ℕ} (A : ICDA n) :
    ∃ B : ICDA n, icdaIso n A B ∧ ∀σ,table B≤table (relabel B σ) := by
  have hm := Finset.min'_mem (orbitTables A) (orbitTables_nonempty A)
  obtain ⟨τ,_,hτ⟩ := mem_image.mp hm
  refine ⟨relabel A τ,iso_relabel A τ,?_⟩
  intro σ
  rw [relabel_comp,hτ]
  exact Finset.min'_le _ _ (mem_image.mpr ⟨τ.trans σ,mem_univ _,rfl⟩)

theorem least_init_zero {n : ℕ} (hn : 1≤n) (A : ICDA n)
    (hmin : ∀σ,table A≤table (relabel A σ)) : A.init.val=0 := by
  by_contra hzero
  let z : Fin n := ⟨0,by omega⟩
  let σ := Equiv.swap A.init z
  have hl : table (relabel A σ)<table A := by
    change List.Lex (·<·) _ _
    apply List.Lex.rel
    change (σ A.init).val<A.init.val
    simp only [σ,Equiv.swap_apply_left]
    exact Nat.pos_of_ne_zero hzero
  exact not_lt_of_ge (hmin σ) hl

theorem lex_lt_first (l m : List ℕ) (hlen : l.length=m.length)
    (j : ℕ) (hj : j<l.length)
    (hbefore : ∀i (hi : i<j),l[i]'(by omega)=m[i]'(by omega))
    (hcurrent : l[j] < m[j]'(by omega)) : l < m := by
  induction j generalizing l m with
  | zero =>
    cases l with
    | nil => simp at hj
    | cons a l =>
      cases m with
      | nil => simp at hlen
      | cons b m => exact List.Lex.rel hcurrent
  | succ j ih =>
    cases l with
    | nil => simp at hj
    | cons a l =>
      cases m with
      | nil => simp at hlen
      | cons b m =>
        have hab : a=b := hbefore 0 (by omega)
        subst b
        apply List.Lex.cons
        apply ih l m (by simpa using hlen) (by simpa using hj)
        · intro i hi
          exact hbefore (i+1) (by omega)
        · exact hcurrent

theorem relabel_entry {n : ℕ} (A : ICDA n) (σ : Equiv.Perm (Fin n))
    (j : Fin (2*n)) (hs : σ (source j)=source j) :
    entry (relabel A σ) j=σ (entry A j) := by
  have hh : σ.symm (source j)=source j := by
    exact (congrArg σ.symm hs).symm.trans (σ.symm_apply_apply _)
  simp only [entry,relabel,relabelTrans,hh]

theorem swap_fixed_below {n s : ℕ} (u v q : Fin n)
    (hu : s≤u.val) (hv : s≤v.val) (hq : q.val<s) :
    Equiv.swap u v q=q := by
  apply Equiv.swap_apply_of_ne_of_ne <;> intro he <;> subst q <;> omega

end
end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

theorem connected_closed {n : ℕ} (A : ICDA n) (s : ℕ)
    (hi : A.init.val<s)
    (hc : ∀q : Fin n,q.val<s→∀c,(A.trans q c).val<s) :
    ∀q : Fin n,q.val<s := by
  have inv (w : List (Fin 2)) (q : Fin n) (hq : q.val<s) :
      (w.foldl A.trans q).val<s := by
    induction w generalizing q with
    | nil => exact hq
    | cons c w ih => exact ih _ (hc q hq c)
  intro q
  obtain ⟨w,hw⟩ := A.connected q
  rw [←hw]
  exact inv w A.init hi

theorem seen_succ_eq {w : List ℕ} (j : ℕ) (hj : j<w.length) :
    seenLabels w (j+1)=insert w[j] (seenLabels w j) := seenLabels_succ hj

theorem least_step {n : ℕ} (_hn : 1≤n) (A : ICDA n)
    (hmin : ∀σ,table A≤table (relabel A σ))
    (hinit : A.init.val=0) (j s : ℕ) (hj : j<2*n)
    (hseen : seenLabels (entries A) j=range s) (hroom0 : j≤2*s) :
    j<2*s ∧ (entry A ⟨j,hj⟩).val ≤ s := by
  have hspos : 0<s := by
    apply mem_range.mp
    rw [←hseen]
    exact mem_insert_self _ _
  have room : j<2*s := by
    by_contra h
    have hjs : j=2*s := by omega
    have hsn : s<n := by omega
    have hc : ∀q : Fin n,q.val<s→∀c,(A.trans q c).val<s := by
      intro q hq c
      have hindex : (flat q c).val<j := by
        dsimp [flat]
        have := c.isLt
        omega
      have hm := entry_mem_seen A j (flat q c) hindex
      rw [hseen,entry_flat] at hm
      exact mem_range.mp hm
    have hh := connected_closed A s (by omega) hc ⟨s,hsn⟩
    exact (Nat.lt_irrefl s hh)
  refine ⟨room,?_⟩
  by_contra htarget
  let u := entry A ⟨j,hj⟩
  have hsu : s<u.val := by dsimp [u]; omega
  let v : Fin n := ⟨s,lt_trans hsu u.isLt⟩
  let σ := Equiv.swap u v
  have hfix (q : Fin n) (hq : q.val<s) : σ q=q := by
    exact swap_fixed_below u v q (by omega) (by rfl) hq
  have hisrc : (source (⟨j,hj⟩ : Fin (2*n))).val<s := by
    dsimp [source]
    omega
  have hinitfix : σ A.init=A.init := hfix _ (by omega)
  have hbefore (i : ℕ) (hi : i<j) :
      (entry (relabel A σ) ⟨i,by omega⟩).val=(entry A ⟨i,by omega⟩).val := by
    have hs : (source (⟨i,by omega⟩ : Fin (2*n))).val<s := by
      dsimp [source]
      omega
    have he := entry_mem_seen A j (⟨i,by omega⟩ : Fin (2*n)) hi
    rw [hseen] at he
    have ht := mem_range.mp he
    rw [relabel_entry A σ _ (hfix _ hs),hfix _ ht]
  have hcurrent :
      (entry (relabel A σ) ⟨j,hj⟩).val<(entry A ⟨j,hj⟩).val := by
    rw [relabel_entry A σ _ (hfix _ hisrc)]
    change (Equiv.swap u v u).val<u.val
    rw [Equiv.swap_apply_left]
    exact hsu
  have hlt : table (relabel A σ)<table A := by
    apply lex_lt_first _ _ (by simp [table]) (j+1) (by simp [table]; omega)
    · intro i hi
      cases i with
      | zero => exact congrArg Fin.val hinitfix
      | succ i =>
        change (entries (relabel A σ))[i]'(by rw [entries_length];omega)=(entries A)[i]'(by rw [entries_length];omega)
        rw [entries_get _ i (by omega),entries_get _ i (by omega)]
        exact hbefore i (by omega)
    · change (entries (relabel A σ))[j]'(by rw [entries_length];omega)<(entries A)[j]'(by rw [entries_length];omega)
      rw [entries_get _ j (by omega),entries_get _ j (by omega)]
      exact hcurrent
  exact not_lt_of_ge (hmin σ) hlt

theorem least_normal {n : ℕ} (hn : 1≤n) (A : ICDA n)
    (hmin : ∀σ,table A≤table (relabel A σ)) : A.init.val=0 ∧ NormalList n (entries A) := by
  have hinit := least_init_zero hn A hmin
  have hscan : ∀j,j≤2*n→∃s,seenLabels (entries A) j=range s ∧ j≤2*s := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨1,by simp [seenLabels],by omega⟩
    | succ j ih =>
      obtain ⟨s,hs,hroom⟩ := ih (by omega)
      have hstep := least_step hn A hmin hinit j s (by omega) hs hroom
      rw [seen_succ_eq j (by simp only [entries_length]; omega),hs]
      by_cases hx : (entries A)[j]'(by simp only [entries_length]; omega)=s
      · exact ⟨s+1,by rw [hx,←Finset.range_add_one],by omega⟩
      · have hm : (entries A)[j]'(by simp only [entries_length]; omega)∈range s := by
          rw [mem_range]
          have hh : (entries A)[j]'(by rw [entries_length];omega) ≤ s := by
            rw [entries_get A j (by omega)]
            exact hstep.2
          omega
        exact ⟨s,Finset.insert_eq_of_mem hm,by omega⟩
  refine ⟨hinit,entries_length A,entries_lt A,?_⟩
  intro j hj
  have hj' : j<2*n := by simpa only [entries_length] using hj
  obtain ⟨s,hs,hroom⟩ := hscan j (by omega)
  have hstep := least_step hn A hmin hinit j s hj' hs hroom
  rw [hs,Finset.card_range]
  refine ⟨hstep.1,?_⟩
  rw [entries_get A j hj']
  exact hstep.2

theorem exists_normal_iso {n : ℕ} (hn : 1≤n) (A : ICDA n) :
    ∃B : ICDA n,icdaIso n A B ∧ B.init.val=0 ∧ NormalList n (entries B) := by
  obtain ⟨B,hiso,hmin⟩ := exists_least_iso A
  exact ⟨B,hiso,least_normal hn B hmin⟩

end
end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

theorem normal_iso_entries {n : ℕ} (A B : ICDA n)
    (ha : A.init.val=0 ∧ NormalList n (entries A))
    (hb : B.init.val=0 ∧ NormalList n (entries B))
    (hiso : icdaIso n A B) : entries A=entries B := by
  obtain ⟨σ,hi,ht⟩ := hiso
  have hinit : A.init=B.init := Fin.ext (ha.1.trans hb.1.symm)
  have hfixzero (q : Fin n) (hq : q.val=0) : σ q=q := by
    have he : q=A.init := Fin.ext (hq.trans ha.1.symm)
    subst q
    exact hi.trans hinit.symm
  have hscan : ∀j,j≤2*n→
      (entries A).take j=(entries B).take j ∧
      ∀q : Fin n,q.val∈seenLabels (entries A) j→σ q=q := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨rfl,?_⟩
      intro q hq
      have hh : q.val=0 := by simpa [seenLabels] using hq
      exact hfixzero q hh
    | succ j ih =>
      obtain ⟨hbefore,hfix⟩ := ih (by omega)
      have hja : j<(entries A).length := by rw [entries_length]; omega
      have hjb : j<(entries B).length := by rw [entries_length]; omega
      have hseen : seenLabels (entries A) j=seenLabels (entries B) j := by
        simp only [seenLabels,hbefore]
      let s := (seenLabels (entries A) j).card
      have hva := ha.2.2.2 j hja
      have hvb := hb.2.2.2 j hjb
      rw [←hseen] at hvb
      let d : Fin (2*n) := ⟨j,by omega⟩
      have hsrc : (source d).val<s := by
        dsimp [source,d,s]
        omega
      have hsrange := seenLabels_range ha.2.2.2 j (by omega)
      have hsourcefix : σ (source d)=source d := by
        apply hfix
        rw [hsrange,mem_range]
        exact hsrc
      have hmap : σ (entry A d)=entry B d := by
        dsimp [entry]
        rw [ht,hsourcefix]
      have hxa : (entry A d).val ≤ s := by
        have hh := hva.2
        rw [entries_get A j (by omega)] at hh
        exact hh
      have hxb : (entry B d).val ≤ s := by
        have hh := hvb.2
        rw [entries_get B j (by omega)] at hh
        exact hh
      have hentry : entry A d=entry B d := by
        by_cases hx : (entry A d).val<s
        · have hxf := hfix (entry A d) (by rw [hsrange,mem_range]; exact hx)
          exact hxf.symm.trans hmap
        · have hxeq : (entry A d).val=s := by omega
          have hyle : ¬(entry B d).val<s := by
            intro hy
            have hyf := hfix (entry B d) (by rw [hsrange,mem_range]; exact hy)
            have he := σ.injective (hmap.trans hyf.symm)
            have hev := congrArg Fin.val he
            omega
          apply Fin.ext
          omega
      have hnewfix : σ (entry A d)=entry A d := hmap.trans hentry.symm
      constructor
      · rw [List.take_succ_eq_append_getElem hja,List.take_succ_eq_append_getElem hjb,hbefore]
        congr 1
        apply congrArg List.singleton
        rw [entries_get A j (by omega),entries_get B j (by omega)]
        exact congrArg Fin.val hentry
      · intro q hq
        rw [seen_succ_eq j hja,mem_insert] at hq
        rcases hq with hq|hq
        · have he : q=entry A d := Fin.ext (by rw [entries_get A j (by omega)] at hq; exact hq)
          subst q
          exact hnewfix
        · exact hfix q hq
  have hh := (hscan (2*n) le_rfl).1
  have hA := List.take_length (l := entries A)
  have hB := List.take_length (l := entries B)
  rw [entries_length] at hA hB
  exact hA.symm.trans (hh.trans hB)

end
end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689 Finset
noncomputable section

abbrev NormalWords (n : ℕ) := {w : List ℕ // NormalList n w}

def wordTrans {n : ℕ} (w : NormalWords n) (q : Fin n) (c : Fin 2) : Fin n := by
  have hj : (flat q c).val<w.val.length := by rw [w.property.1]; exact (flat q c).isLt
  refine ⟨w.val[(flat q c).val],w.property.2.1 _ ?_⟩
  exact List.mem_iff_getElem.mpr ⟨(flat q c).val,hj,rfl⟩

theorem wordTrans_entry {n : ℕ} (w : NormalWords n) (d : Fin (2*n)) :
    (wordTrans w (source d) (letter d)).val=
      w.val[d.val]'(by rw [w.property.1];exact d.isLt) := by
  simp only [wordTrans,flat_source_letter]

theorem word_accessible {n : ℕ} (hn : 1≤n) (w : NormalWords n) :
    ∀q : Fin n,∃v : List (Fin 2),v.foldl (wordTrans w) ⟨0,by omega⟩=q := by
  let z : Fin n := ⟨0,by omega⟩
  have inv : ∀j,j≤w.val.length→∀q : Fin n,q.val∈seenLabels w.val j→
      ∃v : List (Fin 2),v.foldl (wordTrans w) z=q := by
    intro j hj
    induction j with
    | zero =>
      intro q hq
      have he : q=z := Fin.ext (by simpa [seenLabels,z] using hq)
      exact ⟨[],he.symm⟩
    | succ j ih =>
      intro q hq
      have hj' : j<w.val.length := by omega
      rw [seen_succ_eq j hj',mem_insert] at hq
      rcases hq with hq|hq
      · let d : Fin (2*n) := ⟨j,by rw [←w.property.1];omega⟩
        have hs : (source d).val<(seenLabels w.val j).card := by
          have hh := (w.property.2.2 j hj').1
          dsimp [source,d]
          omega
        have hm : (source d).val∈seenLabels w.val j := by
          rw [seenLabels_range w.property.2.2 j (by omega),mem_range]
          exact hs
        obtain ⟨v,hv⟩ := ih (by omega) (source d) hm
        refine ⟨v++[letter d],?_⟩
        simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hv]
        apply Fin.ext
        rw [wordTrans_entry]
        exact hq.symm
      · exact ih (by omega) q hq
  intro q
  apply inv w.val.length le_rfl q
  rw [seenLabels_full hn w.property,mem_range]
  exact q.isLt

def decode {n : ℕ} (hn : 1≤n) (w : NormalWords n) : ICDA n where
  init := ⟨0,by omega⟩
  trans := wordTrans w
  connected := word_accessible hn w

theorem entries_decode {n : ℕ} (hn : 1≤n) (w : NormalWords n) :
    entries (decode hn w)=w.val := by
  apply List.ext_getElem
  · rw [entries_length,w.property.1]
  · intro j hj hj'
    rw [entries_get]
    exact wordTrans_entry w ⟨j,by simpa only [entries_length] using hj⟩

theorem decode_normal {n : ℕ} (hn : 1≤n) (w : NormalWords n) :
    (decode hn w).init.val=0 ∧ NormalList n (entries (decode hn w)) := by
  exact ⟨rfl,by rw [entries_decode]; exact w.property⟩

theorem decode_entries {n : ℕ} (hn : 1≤n) (A : ICDA n)
    (ha : A.init.val=0 ∧ NormalList n (entries A)) :
    decode hn ⟨entries A,ha.2⟩=A := by
  apply table_injective n
  simp only [table,entries_decode]
  exact congrArg (fun x : ℕ => x::entries A) ha.1.symm

end
end OMA.A006689

namespace OMA.A006689

open OMA.S_oeis_a006689

private abbrev Canonical (n : ℕ) :=
  {A : ICDA n // A.init.val = 0 ∧ NormalList n (entries A)}

private abbrev NormalTable (n : ℕ) :=
  {w : List ℕ // NormalList n w}

/-- Each isomorphism class admits exactly one normalized representative. -/
noncomputable def quotientCanonicalEquiv (n : ℕ)
    (normalize : ∀ A : ICDA n, ∃ B : ICDA n,
      icdaIso n A B ∧ B.init.val = 0 ∧ NormalList n (entries B))
    (uniqueEntries : ∀ A B : ICDA n,
      A.init.val = 0 ∧ NormalList n (entries A) →
      B.init.val = 0 ∧ NormalList n (entries B) →
      icdaIso n A B → entries A = entries B) :
    Quot (icdaIso n) ≃ Canonical n := by
  let rep (A : ICDA n) : Canonical n :=
    ⟨(normalize A).choose, (normalize A).choose_spec.2⟩
  have hrep (A : ICDA n) : icdaIso n A (rep A).val :=
    (normalize A).choose_spec.1
  have canonical_eq {A B : Canonical n} (h : icdaIso n A.val B.val) : A = B := by
    apply Subtype.ext
    apply table_injective n
    change A.val.init.val :: entries A.val = B.val.init.val :: entries B.val
    rw [A.property.1, B.property.1, uniqueEntries _ _ A.property B.property h]
  refine
    { toFun := Quot.lift rep fun A B h =>
        canonical_eq (iso_trans (iso_symm (hrep A)) (iso_trans h (hrep B)))
      invFun := fun A => Quot.mk (icdaIso n) A.val
      left_inv := ?_
      right_inv := ?_ }
  · intro q
    induction q using Quot.ind
    rename_i A
    change Quot.mk (icdaIso n) (rep A).val = Quot.mk (icdaIso n) A
    exact (Quot.sound (hrep A)).symm
  · intro A
    change rep A.val = A
    exact canonical_eq (iso_symm (hrep A.val))

/-- Reading the target labels and rebuilding the transitions are inverse. -/
def canonicalTableEquiv (n : ℕ)
    (decode : NormalTable n → ICDA n)
    (hcanonical : ∀ w, (decode w).init.val = 0 ∧ NormalList n (entries (decode w)))
    (hread : ∀ w, entries (decode w) = w.val)
    (hdecode : ∀ A : ICDA n, ∀ h : A.init.val = 0 ∧ NormalList n (entries A),
      decode ⟨entries A, h.2⟩ = A) :
    Canonical n ≃ NormalTable n where
  toFun A := ⟨entries A.val, A.property.2⟩
  invFun w := ⟨decode w, hcanonical w⟩
  left_inv A := Subtype.ext (hdecode A.val A.property)
  right_inv w := Subtype.ext (hread w)

theorem exact_from_normal_tables
    (h : ∀ n : ℕ, 1 ≤ n → Quot (icdaIso n) ≃ NormalTable n) :
    type_of% @OMA.S_oeis_a006689.main :=
  exact_from_canonical fun n hn => (h n hn).trans (normalListEquiv n hn)


end OMA.A006689

namespace OMA.A006689
open OMA.S_oeis_a006689

noncomputable def quotientNormalEquiv (n : ℕ) (hn : 1≤n) :
    Quot (icdaIso n) ≃ NormalWords n :=
  (quotientCanonicalEquiv n (exists_normal_iso hn) normal_iso_entries).trans
    (canonicalTableEquiv n (decode hn) (decode_normal hn) (entries_decode hn) (decode_entries hn))

noncomputable def canonicalEquiv (n : ℕ) (hn : 1≤n) :
    Quot (icdaIso n) ≃ Complete n :=
  (quotientNormalEquiv n hn).trans (normalListEquiv n hn)

theorem result : type_of% @OMA.S_oeis_a006689.main :=
  exact_from_normal_tables quotientNormalEquiv

end OMA.A006689

theorem OMA.solution : type_of% @OMA.S_oeis_a006689.main :=
  OMA.A006689.result
