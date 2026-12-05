import OMAStatements.S_mo_476779
import Mathlib

/-
Let a = |L| ≤ b = |R|. Attach to r ∈ R the generic vector v r ∈ K^L supported on its neighbours. A set of a vectors
that is linearly independent is matchable onto L. The given permutation implies a |X| ≤ b rank(v X) for X ⊆ R.

Cyclic arrangement (van den Heuvel–Thomassé): there is f : R → ZMod b such that every window
A i = {r | i - f r ∈ {0, …, a-1}} is independent. Proof: call e redundant if v e lies in the span of the rest of the
window A (f e) and then push it, f e ↦ f e + 1. If no state is without redundant elements, take a recurrent class of
states and let Y be the elements pushed in it. Spans of windows do not shrink, so they are constant on the class; for a
non-mover x starting at j also span (A j \ {x}) is constant, and it contains every mover. Hence circuits through
movers consist of movers, every window spans Y, and counting gives b rank Y < a |Y|, a contradiction.

Finally the relation `x ∈ A (- f r)` is symmetric in r, x, and each A (- f r) has a perfect matching π r onto L; then
(r, l) ↦ (r', l') with r' = π r l, π r' l' = r is the required involution.
-/

namespace OMA.MO476779

open Finset

section cyc

variable {K V R : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype R] [DecidableEq R]
variable (v : R → V) (a b : ℕ) [NeZero b]

def A (f : R → ZMod b) (i : ZMod b) : Finset R := univ.filter fun r => (i - f r).val < a

variable (K) in
def sp (X : Finset R) : Submodule K V := Submodule.span K (v '' (X : Set R))

variable (K) in
def Red (f : R → ZMod b) (e : R) : Prop := v e ∈ sp K v ((A a b f (f e)).erase e)

def push (f : R → ZMod b) (e : R) : R → ZMod b := Function.update f e (f e + 1)

variable {v a b}

omit [Fintype R] [DecidableEq R] in
lemma sp_mono {X Y : Finset R} (h : X ⊆ Y) : sp K v X ≤ sp K v Y :=
  Submodule.span_mono (Set.image_mono (by exact_mod_cast h))

omit [Fintype R] [DecidableEq R] in
lemma mem_sp {X : Finset R} {x : R} (h : x ∈ X) : v x ∈ sp K v X :=
  Submodule.subset_span ⟨x, by exact_mod_cast h, rfl⟩

omit [Fintype R] [DecidableEq R] in
lemma sp_le {X : Finset R} {W : Submodule K V} (h : ∀ x ∈ X, v x ∈ W) : sp K v X ≤ W := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x (by exact_mod_cast hx)

omit [Fintype R] in
lemma sp_insert (X : Finset R) (x : R) :
    sp K v (insert x X) = Submodule.span K (insert (v x) (v '' (X : Set R))) := by
  unfold sp
  rw [coe_insert, Set.image_insert_eq]

omit [Fintype R] in
/-- exchange -/
lemma exch {X : Finset R} {x z : R} (h1 : v z ∈ sp K v (insert x X)) (h2 : v z ∉ sp K v X) :
    v x ∈ sp K v (insert z X) := by
  rw [sp_insert] at h1 ⊢
  exact mem_span_insert_exchange h1 h2

omit [DecidableEq R] in
lemma mem_A {f : R → ZMod b} {i : ZMod b} {r : R} : r ∈ A a b f i ↔ (i - f r).val < a := by
  simp [A]

/-- an element that started earlier and is still active at `i` is active when a later one starts -/
lemma active_at {f : R → ZMod b} {i : ZMod b} {r e : R} (hr : r ∈ A a b f i)
    (h : (i - f e).val ≤ (i - f r).val) : r ∈ A a b f (f e) := by
  rw [mem_A] at hr ⊢
  have e1 : f e - f r = (i - f r) - (i - f e) := by ring
  rw [e1, ZMod.val_sub h]
  omega

lemma push_ne {f : R → ZMod b} {e r : R} (h : r ≠ e) : push b f e r = f r :=
  Function.update_of_ne h _ _

lemma push_self {f : R → ZMod b} {e : R} : push b f e e = f e + 1 := Function.update_self _ _ _

/-- after a push, a window loses at most the pushed element, and only the window at its old start -/
lemma A_push {f : R → ZMod b} {e r : R} {i : ZMod b} (hr : r ∈ A a b f i) (h : r ≠ e ∨ i ≠ f e) :
    r ∈ A a b (push b f e) i := by
  by_cases hre : r = e
  · subst hre
    have hi : i ≠ f r := by tauto
    rw [mem_A] at hr ⊢
    rw [push_self]
    have hne : i - f r ≠ 0 := sub_ne_zero.2 hi
    have hpos : 0 < (i - f r).val := Nat.pos_of_ne_zero fun h0 => hne ((ZMod.val_eq_zero _).1 h0)
    have hb1 : 1 < b := lt_of_le_of_lt (Nat.succ_le_of_lt hpos) (ZMod.val_lt _)
    haveI : Fact (1 < b) := ⟨hb1⟩
    have e1 : i - (f r + 1) = (i - f r) - 1 := by ring
    rw [e1, ZMod.val_sub (by rw [ZMod.val_one]; omega), ZMod.val_one]
    omega
  · rw [mem_A] at hr ⊢
    rwa [push_ne hre]

variable (K v a b) in
def Step (f g : R → ZMod b) : Prop := ∃ e, Red K v a b f e ∧ g = push b f e

variable (K v a b) in
abbrev Reach := Relation.ReflTransGen (Step (R := R) K v a b)

/-- a recurrent state -/
lemma exists_rec : ∃ f0 : R → ZMod b, ∀ g, Reach K v a b f0 g → Reach K v a b g f0 := by
  classical
  obtain ⟨f0, hf0⟩ := Finite.exists_min
    (fun f : R → ZMod b => (univ.filter fun g => Reach K v a b f g).card)
  refine ⟨f0, fun g hg => ?_⟩
  have hsub : (univ.filter fun h => Reach K v a b g h) ⊆ univ.filter fun h => Reach K v a b f0 h := by
    intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    exact hg.trans hh
  have heq := eq_of_subset_of_card_le hsub (hf0 g)
  have : f0 ∈ univ.filter fun h => Reach K v a b f0 h := by simp [Reach, Relation.ReflTransGen.refl]
  rw [← heq] at this
  simpa using this

section recurrent

variable {f0 : R → ZMod b} (hrec : ∀ g, Reach K v a b f0 g → Reach K v a b g f0)

include hrec

/-- a quantity that does not decrease along steps is constant on the recurrent class -/
lemma const_on {Φ : (R → ZMod b) → Submodule K V}
    (hΦ : ∀ g e, Reach K v a b f0 g → Red K v a b g e → Φ g ≤ Φ (push b g e)) {g h : R → ZMod b}
    (hg : Reach K v a b f0 g) (hh : Reach K v a b f0 h) : Φ g ≤ Φ h := by
  have key : ∀ p q, Reach K v a b f0 p → Reach K v a b p q → Φ p ≤ Φ q := by
    intro p q hp hpq
    induction hpq with
    | refl => exact le_rfl
    | tail h1 h2 ih =>
      obtain ⟨e, he, rfl⟩ := h2
      exact ih.trans (hΦ _ e (hp.trans h1) he)
  exact key g h hg ((hrec g hg).trans hh)

omit hrec in
lemma fixed {x : R} (hx : ∀ g, Reach K v a b f0 g → ¬ Red K v a b g x) {g : R → ZMod b}
    (hg : Reach K v a b f0 g) : g x = f0 x := by
  induction hg with
  | refl => rfl
  | tail h1 h2 ih =>
    obtain ⟨e, he, rfl⟩ := h2
    have hne : x ≠ e := fun h => hx _ h1 (h ▸ he)
    rw [push_ne hne, ih]

variable (K v a b f0) in
omit hrec in
def Mov (y : R) : Prop := ∃ g, Reach K v a b f0 g ∧ Red K v a b g y

/-- a mover is pushed from every position -/
lemma all_pos (hb : 1 < b) {y : R} (hy : Mov K v a b f0 y) (i : ZMod b) :
    ∃ g, Reach K v a b f0 g ∧ Red K v a b g y ∧ g y = i := by
  haveI : Fact (1 < b) := ⟨hb⟩
  have hstep : ∀ i, (∃ g, Reach K v a b f0 g ∧ Red K v a b g y ∧ g y = i) →
      ∃ g, Reach K v a b f0 g ∧ Red K v a b g y ∧ g y = i + 1 := by
    rintro i ⟨g, hg, hr, hi⟩
    by_contra hcon
    push Not at hcon
    have hg' : Reach K v a b f0 (push b g y) := hg.tail ⟨y, hr, rfl⟩
    have hstay : ∀ h, Reach K v a b (push b g y) h → h y = i + 1 := by
      intro h hh
      induction hh with
      | refl => rw [push_self, hi]
      | tail h1 h2 ih =>
        obtain ⟨e, he, rfl⟩ := h2
        have hne : y ≠ e := fun h => hcon _ (hg'.trans h1) (h ▸ he) ih
        rw [push_ne hne, ih]
    have := hstay g ((hrec _ hg').trans hg)
    rw [hi] at this
    have h1 : (1 : ZMod b) = 0 := by
      have h2 : i + 1 - i = 0 := by rw [← this]; ring
      simpa using h2
    exact one_ne_zero h1
  obtain ⟨g, hg, hr⟩ := hy
  have hn : ∀ n : ℕ, ∃ g', Reach K v a b f0 g' ∧ Red K v a b g' y ∧ g' y = g y + n := by
    intro n
    induction n with
    | zero => exact ⟨g, hg, hr, by simp⟩
    | succ n ih =>
      obtain ⟨g', h1, h2, h3⟩ := hstep _ ih
      exact ⟨g', h1, h2, by rw [h3]; push_cast; ring⟩
  obtain ⟨g', h1, h2, h3⟩ := hn (i - g y).val
  refine ⟨g', h1, h2, ?_⟩
  rw [h3, ZMod.natCast_zmod_val]
  ring

omit hrec in
/-- pushing `z` from the start of a non-mover `x`: `z` is redundant even without `x` -/
lemma without {x z : R} {g : R → ZMod b} (hx : ¬ Red K v a b g x) (hz : Red K v a b g z) (hxz : g z = g x) :
    v z ∈ sp K v (((A a b g (g x)).erase x).erase z) := by
  by_contra hcon
  have hne : z ≠ x := fun h => hx (h ▸ hz)
  apply hx
  unfold Red at hz ⊢
  rw [hxz] at hz
  have hsub : (A a b g (g x)).erase z ⊆ insert x (((A a b g (g x)).erase x).erase z) := by
    intro r hr
    simp only [mem_erase, mem_insert] at hr ⊢
    by_cases h : r = x
    · exact Or.inl h
    · exact Or.inr ⟨hr.1, h, hr.2⟩
  have h1 := exch (sp_mono (K := K) (v := v) hsub hz) hcon
  refine sp_le (K := K) ?_ h1
  intro r hr
  rcases mem_insert.1 hr with rfl | hr
  · by_cases hzA : r ∈ A a b g (g x)
    · exact mem_sp (mem_erase.2 ⟨hne, hzA⟩)
    · -- the window does not contain `r`, so `erase` is trivial
      exfalso
      have e1 : ((A a b g (g x)).erase x).erase r = (A a b g (g x)).erase x :=
        erase_eq_of_notMem fun h => hzA (mem_erase.1 h).2
      rw [e1] at hcon h1
      have ha : a = 0 := by
        by_contra h0
        apply hzA
        rw [mem_A, hxz, sub_self, ZMod.val_zero]
        omega
      have hem : A a b g (g x) = ∅ := by
        ext q; rw [mem_A]; simp [ha]
      rw [hem] at hz hcon
      simp only [erase_empty] at hz hcon
      exact hcon hz
  · exact mem_sp (mem_of_mem_erase hr)

/-- movers lie in the span of the window at the start of a non-mover, without the non-mover -/
lemma mover_mem (hb : 1 < b) {x y : R} (hx : ¬ Mov K v a b f0 x) (hy : Mov K v a b f0 y)
    {g : R → ZMod b} (hg : Reach K v a b f0 g) : v y ∈ sp K v ((A a b g (g x)).erase x) := by
  have hx' : ∀ g, Reach K v a b f0 g → ¬ Red K v a b g x := fun g hg h => hx ⟨g, hg, h⟩
  obtain ⟨g1, hg1, hr1, hp1⟩ := all_pos hrec hb hy (f0 x)
  have hgx := fixed hx' hg
  have hg1x := fixed hx' hg1
  have h1 := without (hx' g1 hg1) hr1 (by rw [hp1, hg1x])
  rw [hg1x] at h1
  have h2 : v y ∈ sp K v ((A a b g1 (f0 x)).erase x) := sp_mono (erase_subset _ _) h1
  have hmono := const_on hrec (Φ := fun g => sp K v ((A a b g (f0 x)).erase x)) (by
    intro p e hp he
    refine sp_le (K := K) fun r hr => ?_
    obtain ⟨hrx, hrA⟩ := mem_erase.1 hr
    by_cases hc : r ≠ e ∨ f0 x ≠ p e
    · exact mem_sp (mem_erase.2 ⟨hrx, A_push hrA hc⟩)
    · push Not at hc
      obtain ⟨rfl, hpe⟩ := hc
      have hpx := fixed hx' hp
      have h3 := without (hx' p hp) he (by rw [← hpe, hpx])
      rw [hpx] at h3
      refine sp_le (K := K) ?_ h3
      intro q hq
      simp only [mem_erase] at hq
      exact mem_sp (mem_erase.2 ⟨hq.2.1, A_push hq.2.2 (Or.inl hq.1)⟩)) hg1 hg
  rw [hgx]
  exact hmono h2

open Classical in
/-- a redundant mover is redundant among movers -/
lemma red_mov (hb : 1 < b) {y : R} {g : R → ZMod b} (hg : Reach K v a b f0 g) (hy : Red K v a b g y) :
    v y ∈ sp K v (((A a b g (g y)).filter fun r => Mov K v a b f0 r).erase y) := by
  -- a minimal set spanning `v y`
  obtain ⟨C, hC, hCmin⟩ := exists_min_image
    (((A a b g (g y)).erase y).powerset.filter fun C => v y ∈ sp K v C) card
    ⟨(A a b g (g y)).erase y, mem_filter.2 ⟨mem_powerset.2 (Subset.refl _), hy⟩⟩
  simp only [mem_filter, mem_powerset] at hC hCmin
  obtain ⟨hCsub, hCy⟩ := hC
  suffices h : ∀ x ∈ C, Mov K v a b f0 x by
    refine sp_mono ?_ hCy
    intro x hx
    have := mem_erase.1 (hCsub hx)
    exact mem_erase.2 ⟨this.1, mem_filter.2 ⟨this.2, h x hx⟩⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨x0, hx0, hx0m⟩ := hcon
  obtain ⟨x, hx, hxmin⟩ := exists_min_image (C.filter fun x => ¬ Mov K v a b f0 x)
    (fun x => (g y - g x).val) ⟨x0, mem_filter.2 ⟨hx0, hx0m⟩⟩
  obtain ⟨hxC, hxm⟩ := mem_filter.1 hx
  have hxA := (mem_erase.1 (hCsub hxC)).2
  -- `x` is in the span of the rest of the circuit
  have hnot : v y ∉ sp K v (C.erase x) := by
    intro h
    have := hCmin (C.erase x) ⟨(erase_subset _ _).trans hCsub, h⟩
    rw [card_erase_of_mem hxC] at this
    have := card_pos.2 ⟨x, hxC⟩
    omega
  have hxspan := exch (K := K) (v := v) (x := x) (z := y) (X := C.erase x)
    (by rwa [insert_erase hxC]) hnot
  -- everything there lies in the span of the window at the start of `x`, without `x`
  have hred : Red K v a b g x := by
    refine sp_le (K := K) ?_ hxspan
    intro r hr
    rcases mem_insert.1 hr with rfl | hr
    · exact mover_mem hrec hb hxm ⟨g, hg, hy⟩ hg
    · obtain ⟨hrx, hrC⟩ := mem_erase.1 hr
      by_cases hrm : Mov K v a b f0 r
      · exact mover_mem hrec hb hxm hrm hg
      · have hle := hxmin r (mem_filter.2 ⟨hrC, hrm⟩)
        have hrA := (mem_erase.1 (hCsub hrC)).2
        exact mem_sp (mem_erase.2 ⟨hrx, active_at hrA hle⟩)
  exact hxm ⟨g, hg, hred⟩

end recurrent

lemma card_windows (hab : a ≤ b) (f : R → ZMod b) (Y : Finset R) :
    ∑ i : ZMod b, ((A a b f i).filter (· ∈ Y)).card = a * Y.card := by
  have h1 : ∀ i, ((A a b f i).filter (· ∈ Y)).card = ∑ r ∈ Y, if (i - f r).val < a then 1 else 0 := by
    intro i
    rw [← card_filter]
    congr 1
    ext r
    simp only [A, mem_filter, mem_univ, true_and]
    tauto
  simp only [h1]
  rw [sum_comm]
  have h2 : ∀ r ∈ Y, (∑ i : ZMod b, if (i - f r).val < a then 1 else 0) = a := by
    intro r _
    rw [← Equiv.sum_comp (Equiv.addRight (f r))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [← card_filter]
    have : (univ.filter fun i : ZMod b => i.val < a) = (range a).image (fun n : ℕ => (n : ZMod b)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
      constructor
      · intro h; exact ⟨i.val, h, ZMod.natCast_zmod_val i⟩
      · rintro ⟨n, hn, rfl⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact hn
    rw [this, card_image_of_injOn, card_range]
    intro m hm n hn hmn
    have hm' : m < a := by simpa using hm
    have hn' : n < a := by simpa using hn
    have := congrArg ZMod.val hmn
    simp only [ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

lemma finrank_sp_le (X : Finset R) : Module.finrank K (sp K v X) ≤ X.card := by
  classical
  have : sp K v X = Submodule.span K ((X.image v : Finset V) : Set V) := by
    unfold sp; rw [coe_image]
  rw [this]
  exact (finrank_span_finset_le_card _).trans card_image_le

instance (X : Finset R) : FiniteDimensional K (sp K v X) := by
  classical
  have : sp K v X = Submodule.span K ((X.image v : Finset V) : Set V) := by
    unfold sp; rw [coe_image]
  rw [this]
  infer_instance

/-- the cyclic arrangement -/
theorem arrangement (ha : 0 < a) (hab : a ≤ b) (hb : 1 < b)
    (hd : ∀ X : Finset R, a * X.card ≤ b * Module.finrank K (sp K v X)) :
    ∃ f : R → ZMod b, ∀ e, ¬ Red K v a b f e := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨f0, hrec⟩ := exists_rec (R := R) (K := K) (v := v) (a := a) (b := b)
  set Y : Finset R := univ.filter fun r => Mov K v a b f0 r with hY
  have hfil : ∀ i, ((A a b f0 i).filter fun r => Mov K v a b f0 r) = (A a b f0 i).filter (· ∈ Y) := by
    intro i; ext r; simp [hY]
  -- every window of movers spans all movers
  have hspan : ∀ i, sp K v Y ≤ sp K v ((A a b f0 i).filter fun r => Mov K v a b f0 r) := by
    intro i
    refine sp_le (K := K) fun y hy => ?_
    have hym : Mov K v a b f0 y := by simpa [hY] using hy
    obtain ⟨g, hg, hr, hgi⟩ := all_pos hrec hb hym i
    have h1 := red_mov hrec hb hg hr
    rw [hgi] at h1
    have h2 := sp_mono (K := K) (v := v) (erase_subset _ _) h1
    refine const_on hrec (Φ := fun g => sp K v ((A a b g i).filter fun r => Mov K v a b f0 r)) ?_ hg
      Relation.ReflTransGen.refl h2
    intro p e hp he
    refine sp_le (K := K) fun r hr => ?_
    obtain ⟨hrA, hrm⟩ := mem_filter.1 hr
    by_cases hc : r ≠ e ∨ i ≠ p e
    · exact mem_sp (mem_filter.2 ⟨A_push hrA hc, hrm⟩)
    · push Not at hc
      obtain ⟨rfl, rfl⟩ := hc
      refine sp_le (K := K) ?_ (red_mov hrec hb hp he)
      intro q hq
      obtain ⟨hqr, hq⟩ := mem_erase.1 hq
      obtain ⟨hqA, hqm⟩ := mem_filter.1 hq
      exact mem_sp (mem_filter.2 ⟨A_push hqA (Or.inl hqr), hqm⟩)
  have hle : ∀ i, Module.finrank K (sp K v Y) ≤ ((A a b f0 i).filter (· ∈ Y)).card := by
    intro i
    rw [← hfil]
    exact (Submodule.finrank_mono (hspan i)).trans (finrank_sp_le _)
  -- some window is dependent
  obtain ⟨e, he⟩ := hcon f0
  have hlt : Module.finrank K (sp K v Y) < ((A a b f0 (f0 e)).filter (· ∈ Y)).card := by
    have h1 := red_mov hrec hb Relation.ReflTransGen.refl he
    have hem : e ∈ (A a b f0 (f0 e)).filter fun r => Mov K v a b f0 r := by
      refine mem_filter.2 ⟨?_, ⟨f0, Relation.ReflTransGen.refl, he⟩⟩
      rw [mem_A, sub_self, ZMod.val_zero]; omega
    have h2 : sp K v ((A a b f0 (f0 e)).filter fun r => Mov K v a b f0 r) ≤
        sp K v (((A a b f0 (f0 e)).filter fun r => Mov K v a b f0 r).erase e) := by
      refine sp_le (K := K) fun r hr => ?_
      by_cases hre : r = e
      · rw [hre]; exact h1
      · exact mem_sp (mem_erase.2 ⟨hre, hr⟩)
    have h3 := (Submodule.finrank_mono ((hspan (f0 e)).trans h2)).trans (finrank_sp_le _)
    rw [card_erase_of_mem hem] at h3
    have h4 := card_pos.2 ⟨e, hem⟩
    rw [← hfil]
    omega
  have hc := card_windows hab f0 Y
  have hd' := hd Y
  have : ∑ _i : ZMod b, Module.finrank K (sp K v Y) < ∑ i : ZMod b, ((A a b f0 i).filter (· ∈ Y)).card :=
    sum_lt_sum (fun i _ => hle i) ⟨f0 e, mem_univ _, hlt⟩
  rw [hc, sum_const, card_univ, ZMod.card, smul_eq_mul] at this
  omega


/-- without redundant elements all windows are independent -/
lemma indep {f : R → ZMod b} (h : ∀ e, ¬ Red K v a b f e) (i : ZMod b) :
    LinearIndepOn K v (A a b f i : Set R) := by
  classical
  rw [linearIndepOn_iff_notMem_span]
  intro e0 he0 hmem
  have he0' : e0 ∈ A a b f i := by exact_mod_cast he0
  have hmem' : v e0 ∈ sp K v ((A a b f i).erase e0) := by
    unfold sp; rw [coe_erase]; exact hmem
  obtain ⟨C, hC, hCmin⟩ := exists_min_image
    (((A a b f i).erase e0).powerset.filter fun C => v e0 ∈ sp K v C) card
    ⟨(A a b f i).erase e0, mem_filter.2 ⟨mem_powerset.2 (Subset.refl _), hmem'⟩⟩
  simp only [mem_filter, mem_powerset] at hC hCmin
  obtain ⟨hCsub, hCy⟩ := hC
  have hin : ∀ r ∈ insert e0 C, r ∈ A a b f i := by
    intro r hr
    rcases mem_insert.1 hr with rfl | hr
    · exact he0'
    · exact (mem_erase.1 (hCsub hr)).2
  have he0C : e0 ∉ C := fun h => (mem_erase.1 (hCsub h)).1 rfl
  obtain ⟨x, hx, hxmin⟩ := exists_min_image (insert e0 C) (fun x => (i - f x).val)
    ⟨e0, mem_insert_self _ _⟩
  have hspan : v x ∈ sp K v ((insert e0 C).erase x) := by
    rcases mem_insert.1 hx with rfl | hxC
    · rwa [erase_insert he0C]
    · have hne : e0 ≠ x := fun h => he0C (h ▸ hxC)
      have hnot : v e0 ∉ sp K v (C.erase x) := by
        intro h
        have := hCmin (C.erase x) ⟨(erase_subset _ _).trans hCsub, h⟩
        rw [card_erase_of_mem hxC] at this
        have := card_pos.2 ⟨x, hxC⟩
        omega
      rw [erase_insert_of_ne hne]
      exact exch (by rwa [insert_erase hxC]) hnot
  apply h x
  refine sp_mono ?_ hspan
  intro r hr
  obtain ⟨hrx, hr⟩ := mem_erase.1 hr
  exact mem_erase.2 ⟨hrx, active_at (hin r hr) (hxmin r hr)⟩

end cyc

section generic

variable {K : Type} [Field K] {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable (φ : MvPolynomial (L × R) ℚ →+* K) (adj : L → R → Prop) [DecidableRel adj]

noncomputable def gen (r : R) (l : L) : K :=
  if adj l r then φ (MvPolynomial.X (l, r)) else 0

variable {φ adj}

omit [Fintype L] [Fintype R] in
/-- generic vectors of a matched set are independent -/
lemma gen_indep (hφ : Function.Injective φ) (X : Finset R) (m : R → L) (hinj : Set.InjOn m X) (hm : ∀ r ∈ X, adj (m r) r) :
    LinearIndependent (K) (fun r : X => gen φ adj (r : R)) := by
  let P : Matrix X X (MvPolynomial (L × R) ℚ) :=
    Matrix.of fun r r' => if adj (m r') r then MvPolynomial.X (m r', (r : R)) else 0
  have hP : P.det ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval fun q : L × R =>
      if q.2 ∈ X ∧ m q.2 = q.1 then (1 : ℚ) else 0) h0
    rw [RingHom.map_det, map_zero] at h1
    have h2 : (MvPolynomial.eval fun q : L × R =>
        if q.2 ∈ X ∧ m q.2 = q.1 then (1 : ℚ) else 0).mapMatrix P = 1 := by
      ext r r'
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, P, Matrix.of_apply, Matrix.one_apply]
      by_cases hrr : r = r'
      · subst hrr
        rw [if_pos (hm r r.2), if_pos rfl, MvPolynomial.eval_X, if_pos ⟨r.2, rfl⟩]
      · rw [if_neg hrr]
        split_ifs with ha
        · rw [MvPolynomial.eval_X, if_neg]
          rintro ⟨_, h⟩
          exact hrr (Subtype.ext (hinj r.2 r'.2 h))
        · exact map_zero _
    rw [h2, Matrix.det_one] at h1
    exact one_ne_zero h1
  let M : Matrix X X (K) := φ.mapMatrix P
  have hM : M.det ≠ 0 := by
    rw [← RingHom.map_det]
    intro h0
    exact hP (hφ (by rw [h0, map_zero]))
  have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hM
  refine LinearIndependent.of_comp (LinearMap.funLeft (K) (K) fun r' : X => m r') ?_
  have hfun : (⇑(LinearMap.funLeft K K fun r' : X => m r') ∘ fun r : X => gen φ adj (r : R)) = M.row := by
    ext r r'
    simp only [Function.comp_apply, LinearMap.funLeft_apply, gen, Matrix.row, M,
      RingHom.mapMatrix_apply, Matrix.map_apply, P, Matrix.of_apply]
    split_ifs <;> simp
  rw [hfun]
  exact hrows

/-- an independent set of `|L|` generic vectors is matchable onto `L` -/
lemma matchable (Q : Finset R) (hQ : Q.card = Fintype.card L)
    (hi : LinearIndepOn (K) (gen φ adj) (Q : Set R)) :
    ∃ π : L ≃ Q, ∀ l, adj l (π l) := by
  have hcard : Fintype.card L = Fintype.card Q := by rw [Fintype.card_coe, hQ]
  let e : L ≃ Q := Fintype.equivOfCardEq hcard
  let M : Matrix L L (K) := Matrix.of fun i l => gen φ adj (e i : R) l
  have hli : LinearIndependent (K) M.row := by
    have h : LinearIndependent (K) fun r : Q => gen φ adj (r : R) := hi
    exact h.comp e e.injective
  have hu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
  have hdet : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).1 hu).ne_zero
  rw [Matrix.det_apply] at hdet
  obtain ⟨τ, -, hτ⟩ := exists_ne_zero_of_sum_ne_zero hdet
  have hprod : ∏ i, M (τ i) i ≠ 0 := by
    intro h; apply hτ; rw [h, smul_zero]
  refine ⟨τ.trans e, fun l => ?_⟩
  have := prod_ne_zero_iff.1 hprod l (mem_univ l)
  by_contra hna
  apply this
  simp only [M, Matrix.of_apply, gen]
  exact if_neg hna

/-- normalized matching property from the given permutation -/
lemma normalized (σ : R × L ≃ L × R) (hσ : ∀ x, adj x.2 (σ x).2 ∧ adj (σ x).1 x.1) (X : Finset R) :
    Fintype.card L * X.card ≤ Fintype.card R * (univ.filter fun l => ∃ r ∈ X, adj l r).card := by
  set N := univ.filter fun l => ∃ r ∈ X, adj l r with hN
  have hmem : ∀ l, l ∈ N ↔ ∃ r ∈ X, adj l r := fun l => by simp [hN]
  have hle : (X ×ˢ Nᶜ).card ≤ (N ×ˢ Xᶜ).card := by
    refine card_le_card_of_injOn σ ?_ σ.injective.injOn
    rintro ⟨r, l⟩ hx
    obtain ⟨hr, hl⟩ := mem_product.1 (show (r, l) ∈ X ×ˢ Nᶜ by exact_mod_cast hx)
    obtain ⟨h1, h2⟩ := hσ (r, l)
    have : σ (r, l) ∈ N ×ˢ Xᶜ := by
      refine mem_product.2 ⟨(hmem _).2 ⟨r, hr, h2⟩, mem_compl.2 fun h => ?_⟩
      exact (mem_compl.1 hl) ((hmem _).2 ⟨_, h, h1⟩)
    exact_mod_cast this
  rw [card_product, card_product, card_compl, card_compl] at hle
  have hn : N.card ≤ Fintype.card L := card_le_univ N
  have hx : X.card ≤ Fintype.card R := card_le_univ X
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hx
  rw [hp, hq, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hle
  rw [hp, hq]
  nlinarith

/-- rank bound -/
lemma density (hφ : Function.Injective φ) (hab : Fintype.card L ≤ Fintype.card R) (hb0 : 0 < Fintype.card R)
    (σ : R × L ≃ L × R) (hσ : ∀ x, adj x.2 (σ x).2 ∧ adj (σ x).1 x.1) (X : Finset R) :
    Fintype.card L * X.card ≤ Fintype.card R * Module.finrank (K) (sp (K) (gen φ adj) X) := by
  set a := Fintype.card L with ha
  set b := Fintype.card R with hb
  -- `m` = ⌈a|X|/b⌉
  obtain ⟨c, hc⟩ : ∃ c, c = (b - a) * X.card / b := ⟨_, rfl⟩
  have hcX : c ≤ X.card := by
    rw [hc]
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  -- Hall with `c` dummy vertices
  let t : X → Finset (L ⊕ Fin c) := fun r =>
    (univ.filter fun l => adj l (r : R)).disjSum univ
  have hall : ∀ S : Finset X, S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    have hS : (S.map (Function.Embedding.subtype _)).card = S.card := card_map _
    have hnorm := normalized σ hσ (S.map (Function.Embedding.subtype _))
    rw [hS] at hnorm
    set N := univ.filter fun l => ∃ r ∈ S.map (Function.Embedding.subtype (· ∈ X)), adj l r with hN
    have hsub : N.disjSum (univ : Finset (Fin c)) ⊆ S.biUnion t := by
      intro z hz
      rcases mem_disjSum.1 hz with ⟨l, hl, rfl⟩ | ⟨d, hd, rfl⟩
      · simp only [hN, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype] at hl
        obtain ⟨_, ⟨r, hr, rfl⟩, hadj⟩ := hl
        exact mem_biUnion.2 ⟨r, hr, inl_mem_disjSum.2 (by simpa using hadj)⟩
      · obtain ⟨r, hr⟩ := hne
        exact mem_biUnion.2 ⟨r, hr, inr_mem_disjSum.2 (mem_univ _)⟩
    have hcard := card_le_card hsub
    rw [card_disjSum, card_univ, Fintype.card_fin] at hcard
    refine le_trans ?_ hcard
    by_contra hlt
    push Not at hlt
    -- |S| ≥ |N| + c + 1
    have hSX : S.card ≤ X.card := by
      have := card_le_univ S
      rwa [Fintype.card_coe] at this
    have hc2 : (b - a) * X.card < b * (c + 1) := by
      rw [hc, mul_comm b]
      exact Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) hb0
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hab
    rw [hq, Nat.add_sub_cancel_left] at hc2
    rw [← ha, ← hb, hq] at hnorm
    have h3 : q * S.card ≤ q * X.card := Nat.mul_le_mul_left _ hSX
    have h4 : (a + q) * (N.card + c + 1) ≤ (a + q) * S.card := Nat.mul_le_mul_left _ hlt
    nlinarith
  obtain ⟨g, hginj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  -- the elements matched to genuine vertices
  let X' : Finset X := univ.filter fun r => (g r).isLeft
  have hX' : X.card ≤ X'.card + c := by
    have h1 : (univ : Finset X).card = X'.card + (univ.filter fun r : X => ¬ (g r).isLeft).card :=
      (card_filter_add_card_filter_not _).symm
    have h2 : (univ.filter fun r : X => ¬ (g r).isLeft).card ≤ c := by
      have : (univ.filter fun r : X => ¬ (g r).isLeft).card ≤
          ((univ : Finset (Fin c)).map Function.Embedding.inr : Finset (L ⊕ Fin c)).card := by
        refine card_le_card_of_injOn g ?_ hginj.injOn
        intro r hr
        have hr' : ¬ (g r).isLeft := by simpa using hr
        rcases hgr : g r with l | d
        · rw [hgr] at hr'; simp at hr'
        · simp
      simpa using this
    rw [card_univ, Fintype.card_coe] at h1
    omega
  rcases isEmpty_or_nonempty L with hL | ⟨⟨l0⟩⟩
  · have : a = 0 := by rw [ha]; exact Fintype.card_eq_zero
    rw [this]; simp
  let m : R → L := fun r => if h : r ∈ X then (g ⟨r, h⟩).elim id (fun _ => l0) else l0
  let Z : Finset R := X'.map (Function.Embedding.subtype _)
  have hZX : Z ⊆ X := by
    intro r hr
    obtain ⟨q, _, rfl⟩ := mem_map.1 hr
    exact q.2
  have hZ : ∀ r ∈ Z, ∃ h : r ∈ X, g ⟨r, h⟩ = Sum.inl (m r) := by
    intro r hr
    obtain ⟨q, hq, rfl⟩ := mem_map.1 hr
    refine ⟨q.2, ?_⟩
    have hq' : (g q).isLeft := by simpa [X'] using hq
    obtain ⟨l, hl⟩ := Sum.isLeft_iff.1 hq'
    have hmq : m (q : R) = l := by
      simp only [m]
      rw [dif_pos q.2]
      show (g q).elim id (fun _ => l0) = l
      rw [hl]; rfl
    show g q = Sum.inl (m (q : R))
    rw [hmq, hl]
  have hind := gen_indep (φ := φ) (adj := adj) hφ Z m (by
    intro r hr r' hr' h
    obtain ⟨h1, e1⟩ := hZ r (by exact_mod_cast hr)
    obtain ⟨h2, e2⟩ := hZ r' (by exact_mod_cast hr')
    have := hginj (e1.trans ((congrArg Sum.inl h).trans e2.symm))
    simpa using this) (by
    intro r hr
    obtain ⟨h1, e1⟩ := hZ r hr
    have := hg ⟨r, h1⟩
    rw [e1] at this
    simpa [t] using this)
  have hfr : Z.card ≤ Module.finrank (K) (sp (K) (gen φ adj) X) := by
    have h1 : Module.finrank (K) (sp (K) (gen φ adj) Z) = Z.card := by
      have h2 := finrank_span_eq_card hind
      rw [Fintype.card_coe] at h2
      have h3 : sp K (gen φ adj) Z = Submodule.span K (Set.range fun r : Z => gen φ adj (r : R)) := by
        unfold sp
        rw [Set.image_eq_range]
        rfl
      rw [h3, h2]
    rw [← h1]
    exact Submodule.finrank_mono (sp_mono hZX)
  have hZc : Z.card = X'.card := card_map _
  have hcb : c * b ≤ (b - a) * X.card := by rw [hc]; exact Nat.div_mul_le_self _ _
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hab
  rw [hq, Nat.add_sub_cancel_left] at hcb
  rw [hq]
  have h5 : X.card ≤ Module.finrank (K) (sp (K) (gen φ adj) X) + c := by omega
  have h6 := Nat.mul_le_mul_left (a + q) h5
  nlinarith

end generic

/-- the case `|L| ≤ |R|` -/
theorem main_le (L R : Type) [Fintype L] [Fintype R] (adj : L → R → Prop)
    (hab : Fintype.card L ≤ Fintype.card R)
    (σ : R × L ≃ L × R) (hσ : ∀ x, adj x.2 (σ x).2 ∧ adj (σ x).1 x.1) :
    ∃ σ : R × L ≃ L × R, (∀ x, adj x.2 (σ x).2 ∧ adj (σ x).1 x.1) ∧
      ∀ x, σ (σ x).swap = x.swap := by
  classical
  rcases isEmpty_or_nonempty L with hL | hL
  · exact ⟨σ, hσ, fun x => (hL.false x.2).elim⟩
  let K := FractionRing (MvPolynomial (L × R) ℚ)
  let φ : MvPolynomial (L × R) ℚ →+* K := algebraMap _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set a := Fintype.card L with ha
  set b := Fintype.card R with hb
  have ha0 : 0 < a := Fintype.card_pos
  have hb0 : 0 < b := by omega
  haveI : NeZero b := ⟨by omega⟩
  -- a relation with the required properties
  obtain ⟨Q, hQsymm, hQ⟩ : ∃ Q : R → Finset R, (∀ r x, x ∈ Q r → r ∈ Q x) ∧
      ∀ r, ∃ π : L ≃ Q r, ∀ l, adj l (π l) := by
    by_cases hb1 : b = 1
    · -- one vertex on each side
      have ha1 : a = 1 := by omega
      refine ⟨fun _ => univ, fun _ _ _ => mem_univ _, fun r => ?_⟩
      have hcard : Fintype.card L = Fintype.card (univ : Finset R) := by
        rw [Fintype.card_coe, card_univ, ← ha, ← hb, ha1, hb1]
      refine ⟨Fintype.equivOfCardEq hcard, fun l => ?_⟩
      have hsub : Subsingleton R := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      have := (hσ (r, l)).1
      rwa [Subsingleton.elim (σ (r, l)).2 _] at this
    · obtain ⟨f, hf⟩ := arrangement (K := K) (v := gen φ adj) (a := a) (b := b) ha0 hab (by omega)
        (density hφ hab hb0 σ hσ)
      have hind := indep hf
      have hlea : ∀ i, (A a b f i).card ≤ a := by
        intro i
        have h : LinearIndependent K fun r : (A a b f i) => gen φ adj (r : R) := hind i
        have h1 := h.fintype_card_le_finrank
        rw [Fintype.card_coe, Module.finrank_fintype_fun_eq_card] at h1
        exact h1
      have hsum : ∑ i : ZMod b, (A a b f i).card = ∑ _i : ZMod b, a := by
        have := card_windows hab f (univ : Finset R)
        simp only [mem_univ, filter_true, card_univ] at this
        rw [this, sum_const, card_univ, ZMod.card, smul_eq_mul, mul_comm]
      have heq : ∀ i, (A a b f i).card = a := fun i =>
        (sum_eq_sum_iff_of_le fun i _ => hlea i).1 hsum i (mem_univ i)
      refine ⟨fun r => A a b f (-f r), fun r x hx => ?_, fun r => matchable _ (heq _) (hind _)⟩
      rw [mem_A] at hx ⊢
      have e : -f x - f r = -f r - f x := by ring
      rwa [e]
  choose π hπ using hQ
  -- the involution
  let τ : R × L → R × L := fun x =>
    (↑(π x.1 x.2), (π (π x.1 x.2 : R)).symm ⟨x.1, hQsymm _ _ (π x.1 x.2).2⟩)
  have hττ : Function.Involutive τ := by
    rintro ⟨r, l⟩
    have key : ∀ (r' : R) (hr' : r' = (π r l : R)) (h : r ∈ Q r'),
        ((π r' ((π r').symm ⟨r, h⟩) : Q r') : R) = r := by
      intro r' _ h; simp
    have h1 : (τ (τ (r, l))).1 = r := by
      simp only [τ]
      exact key _ rfl _
    have h2 : ∀ (r2 : R) (_ : r2 = r) (r' : R) (hm : r' ∈ Q r2) (_ : r' = (π r l : R)),
        (π r2).symm ⟨r', hm⟩ = l := by
      rintro r2 rfl r' hm rfl
      simp
    refine Prod.ext h1 ?_
    simp only [τ]
    exact h2 _ (key _ rfl _) _ _ rfl
  refine ⟨(hττ.toPerm).trans (Equiv.prodComm R L), ?_, ?_⟩
  · rintro ⟨r, l⟩
    refine ⟨hπ r l, ?_⟩
    have h := hπ (π r l : R) ((π (π r l : R)).symm ⟨r, hQsymm _ _ (π r l).2⟩)
    rw [Equiv.apply_symm_apply] at h
    exact h
  · intro x
    have h : τ (τ x) = x := hττ x
    show (τ ((τ x).swap).swap).swap = x.swap
    rw [Prod.swap_swap, h]

end OMA.MO476779

theorem OMA.solution : type_of% @OMA.S_mo_476779.main := by
  rintro L R _ _ adj ⟨σ, hσ⟩
  rcases le_total (Fintype.card L) (Fintype.card R) with h | h
  · exact OMA.MO476779.main_le L R adj h σ hσ
  · -- exchange the roles of `L` and `R`
    let σ' : L × R ≃ R × L := (Equiv.prodComm L R).trans (σ.trans (Equiv.prodComm L R))
    obtain ⟨ρ, h1, h2⟩ := OMA.MO476779.main_le R L (fun r l => adj l r) h σ' (by
      rintro ⟨l, r⟩
      exact ⟨(hσ (r, l)).2, (hσ (r, l)).1⟩)
    refine ⟨(Equiv.prodComm R L).trans (ρ.trans (Equiv.prodComm R L)), ?_, ?_⟩
    · rintro ⟨r, l⟩
      exact ⟨(h1 (l, r)).2, (h1 (l, r)).1⟩
    · rintro ⟨r, l⟩
      have := h2 (l, r)
      show (ρ ((ρ (l, r)).swap.swap).swap).swap = (l, r)
      rw [Prod.swap_swap, this]
      rfl
