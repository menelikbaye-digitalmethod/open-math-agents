import OMAStatements.S_oeis_a020880
import Mathlib

/-!
# Proof of Barker's conjectures for OEIS A020880 (Möbius ladder edge-subgraphs)

Credit: @kaceymon

Method: transfer matrix.
* Stage 1. An edge-subgraph H of M_n is the same as cycle-edge bits e and rung bits r on `ZMod (2n)`
  with r (v+n) = r v; the degree of v is e (v-1) + e v + r v. When all degrees are at most 2, H is
  elementary exactly when no edge joins a vertex of degree 1 to a vertex of degree 2 (a component with a
  vertex of degree 0 or 1 and no such edge has at most 2 vertices), so the condition is local.
* Stage 2. Position k carries the state (rung, right top edge, right bottom edge, left top edge, left
  bottom edge) ∈ Bool⁵; the conditions become a cyclic chain condition on consecutive states, with top and
  bottom swapped at the closure (the Möbius twist).
* Stage 3. Counting closed twisted chains is a trace against powers of the 32×32 transfer matrix M. The
  powers M¹..M¹⁰ are given as explicit tables checked by `decide +kernel`, together with a polynomial
  identity in M, which yields the recurrence; the g.f. follows from the recurrence and the first terms.
-/

namespace OMA.A020880Proof
open SimpleGraph OMA.S_oeis_a020880

def lo : ℕ := 1
def GoodG {n : ℕ} (H : SimpleGraph (ZMod (2*n))) : Prop := Elementary H ∧ ∀ v, 1 ≤ deg H v
theorem goodG_iff {n : ℕ} (H : SimpleGraph (ZMod (2*n))) :
    GoodG H ↔ (∀ v, lo ≤ deg H v) ∧ Elementary H := by
  simp only [GoodG, lo]; exact and_comm
theorem a_set (n : ℕ) : a n = Set.ncard {H : SimpleGraph (ZMod (2*n)) | H ≤ moebius n ∧ GoodG H} := rfl

/-! ## Stage 1: edge-subgraphs ↔ (cycle-edge bits, rung bits) -/

open Finset

theorem zne {n : ℕ} (a b : ℕ) (ha : a < 2*n) (hb : b < 2*n) (h : a ≠ b) : (a : ZMod (2*n)) ≠ b := by
  intro e
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e
  exact h e

structure Facts (n : ℕ) : Prop where
  one : (1 : ZMod (2*n)) ≠ 0
  two : (2 : ZMod (2*n)) ≠ 0
  nz : (n : ZMod (2*n)) ≠ 0
  n1 : (n : ZMod (2*n)) ≠ 1
  np1 : (n : ZMod (2*n)) + 1 ≠ 0
  nn : (n : ZMod (2*n)) + n = 0

theorem facts {n : ℕ} (hn : 2 ≤ n) : Facts n where
  one := by simpa using zne (n := n) 1 0 (by omega) (by omega) (by omega)
  two := by simpa using zne (n := n) 2 0 (by omega) (by omega) (by omega)
  nz := by simpa using zne (n := n) n 0 (by omega) (by omega) (by omega)
  n1 := by simpa using zne (n := n) n 1 (by omega) (by omega) (by omega)
  np1 := by simpa using zne (n := n) (n+1) 0 (by omega) (by omega) (by omega)
  nn := by
    have h : ((2*n : ℕ) : ZMod (2*n)) = 0 := ZMod.natCast_self _
    push_cast at h
    linear_combination h

theorem madj {n : ℕ} (hF : Facts n) (u w : ZMod (2*n)) :
    (moebius n).Adj u w ↔ w = u + 1 ∨ u = w + 1 ∨ w = u + n := by
  simp only [moebius, circulantGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, (h|h)|(h|h)⟩
    · exact Or.inr (Or.inl (by linear_combination h))
    · exact Or.inr (Or.inr (by linear_combination -h - hF.nn))
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inr (by linear_combination h))
  · rintro (h|h|h)
    · refine ⟨fun e => hF.one (by linear_combination -h - e), Or.inr (Or.inl (by linear_combination h))⟩
    · refine ⟨fun e => hF.one (by linear_combination -h + e), Or.inl (Or.inl (by linear_combination h))⟩
    · refine ⟨fun e => hF.nz (by linear_combination -h - e), Or.inr (Or.inr (by linear_combination h))⟩

/-- The graph with cycle edges {v, v+1} for e v and rungs {v, v+n} for r v ∧ r (v+n). -/
def gr {n : ℕ} (hF : Facts n) (e r : ZMod (2*n) → Bool) : SimpleGraph (ZMod (2*n)) where
  Adj u w := (w = u + 1 ∧ e u = true) ∨ (u = w + 1 ∧ e w = true) ∨ (w = u + n ∧ r u = true ∧ r w = true)
  symm := ⟨fun u w h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inr ⟨by subst h1; linear_combination -hF.nn, h3, h2⟩)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
    · exact hF.one (by linear_combination -h1)
    · exact hF.one (by linear_combination -h1)
    · exact hF.nz (by linear_combination -h1)⟩

@[simp] theorem gr_adj {n : ℕ} (hF : Facts n) (e r : ZMod (2*n) → Bool) (u w : ZMod (2*n)) :
    (gr hF e r).Adj u w ↔ (w = u + 1 ∧ e u = true) ∨ (u = w + 1 ∧ e w = true) ∨
      (w = u + n ∧ r u = true ∧ r w = true) := Iff.rfl

theorem gr_le {n : ℕ} (hF : Facts n) (e r : ZMod (2*n) → Bool) : gr hF e r ≤ moebius n := by
  intro u w h
  rw [madj hF]
  rw [gr_adj] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

theorem gr_adj1 {n : ℕ} (hF : Facts n) (e r : ZMod (2*n) → Bool) (v : ZMod (2*n)) :
    (gr hF e r).Adj v (v + 1) ↔ e v = true := by
  rw [gr_adj]
  constructor
  · rintro (⟨_, h⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩)
    · exact h
    · exact absurd (by linear_combination -h1) hF.two
    · exact absurd (by linear_combination -h1) hF.n1
  · intro h; exact Or.inl ⟨rfl, h⟩

theorem gr_adjn {n : ℕ} (hF : Facts n) (e r : ZMod (2*n) → Bool)
    (hs : ∀ v, r (v + n) = r v) (v : ZMod (2*n)) :
    (gr hF e r).Adj v (v + n) ↔ r v = true := by
  rw [gr_adj]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h, _⟩)
    · exact absurd (by linear_combination h1) hF.n1
    · exact absurd (by linear_combination -h1) hF.np1
    · exact h
  · intro h; exact Or.inr (Or.inr ⟨rfl, h, by rw [hs]; exact h⟩)

open Classical in
theorem deg_eq {n : ℕ} (hF : Facts n) (H : SimpleGraph (ZMod (2*n))) (hH : H ≤ moebius n)
    (v : ZMod (2*n)) :
    deg H v = (if H.Adj v (v+1) then 1 else 0) + (if H.Adj v (v-1) then 1 else 0) +
      (if H.Adj v (v+n) then 1 else 0) := by
  have hset : H.neighborSet v = ↑(({v+1, v-1, v+n} : Finset (ZMod (2*n))).filter (H.Adj v)) := by
    ext w
    simp only [mem_neighborSet, coe_filter, mem_insert, mem_singleton, Set.mem_ofPred_eq]
    constructor
    · intro h
      refine ⟨?_, h⟩
      rcases (madj hF v w).1 (hH h) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by linear_combination -h1))
      · exact Or.inr (Or.inr h1)
    · exact fun h => h.2
  unfold deg
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_insert, Finset.sum_insert,
    Finset.sum_singleton, add_assoc]
  · simp only [mem_singleton]
    intro h; exact hF.np1 (by linear_combination -h)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hF.two (by linear_combination h), fun h => hF.n1 (by linear_combination -h)⟩

theorem toNat_decide (P : Prop) [Decidable P] : (decide P).toNat = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

open Classical in
noncomputable def enc {n : ℕ} (H : SimpleGraph (ZMod (2*n))) :
    (ZMod (2*n) → Bool) × (ZMod (2*n) → Bool) :=
  (fun v => decide (H.Adj v (v+1)), fun v => decide (H.Adj v (v+n)))

theorem deg_gr {n : ℕ} (hF : Facts n) (e r : ZMod (2*n) → Bool) (hs : ∀ v, r (v + n) = r v)
    (v : ZMod (2*n)) : deg (gr hF e r) v = (e (v-1)).toNat + (e v).toNat + (r v).toNat := by
  classical
  rw [deg_eq hF _ (gr_le hF e r) v]
  have h2 : (gr hF e r).Adj v (v-1) ↔ e (v-1) = true := by
    rw [(gr hF e r).adj_comm, ← gr_adj1 hF e r (v-1), sub_add_cancel]
  rw [if_congr (gr_adj1 hF e r v) rfl rfl, if_congr h2 rfl rfl, if_congr (gr_adjn hF e r hs v) rfl rfl]
  cases e (v-1) <;> cases e v <;> cases r v <;> simp


/-! ## Stage 1b: Elementary is a local rule -/

def ok (a b : ℕ) : Prop := ¬ (a = 1 ∧ b = 2) ∧ ¬ (a = 2 ∧ b = 1)

theorem ok_symm {a b : ℕ} (h : ok a b) : ok b a := by unfold ok at *; omega

theorem supp_sub {V : Type*} {H : SimpleGraph V} {S : Set V} {x : V} (hx : x ∈ S)
    (hcl : ∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S) : (H.connectedComponentMk x).supp ⊆ S := by
  intro v hv
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hv.symm
  clear hv
  induction p with
  | nil => exact hx
  | cons h p ih => exact ih (hcl _ hx _ h)

theorem mem_supp_of_adj {V : Type*} {H : SimpleGraph V} {u w : V} (h : H.Adj u w) :
    w ∈ (H.connectedComponentMk u).supp := by
  rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
  exact SimpleGraph.ConnectedComponent.eq.mpr h.reachable.symm

theorem elem_iff {n : ℕ} [NeZero (2*n)] (H : SimpleGraph (ZMod (2*n))) (hd : ∀ v, deg H v ≤ 2) :
    Elementary H ↔ ∀ u w, H.Adj u w → ok (deg H u) (deg H w) := by
  have aux : Elementary H → ∀ u w, H.Adj u w → deg H u = 1 → deg H w = 2 → False := by
    intro hE u w huw hu hw
    rcases hE.2 (H.connectedComponentMk u) with h | h
    · have h2 : 1 < (H.neighborSet w).ncard := by unfold deg at hw; omega
      obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp h2
      have : ∃ x, H.Adj w x ∧ x ≠ u := by
        by_cases hau : a = u
        · exact ⟨b, hb, fun e => hab (hau.trans e.symm)⟩
        · exact ⟨a, ha, hau⟩
      obtain ⟨x, hwx, hxu⟩ := this
      have hw' := mem_supp_of_adj huw
      have hx' : x ∈ (H.connectedComponentMk u).supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hw' ⊢
        rw [← hw']
        exact SimpleGraph.ConnectedComponent.eq.mpr hwx.reachable.symm
      have hu' : u ∈ (H.connectedComponentMk u).supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
      have h3 : ({u, w, x} : Set (ZMod (2*n))).ncard = 3 := by
        rw [Set.ncard_eq_three]
        exact ⟨u, w, x, huw.ne, hxu.symm, hwx.ne, rfl⟩
      have := Set.ncard_le_ncard (s := {u, w, x}) (t := (H.connectedComponentMk u).supp)
        (by
          intro y hy
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl
          exacts [hu', hw', hx'])
      omega
    · have := h u (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff])
      omega
  constructor
  · intro hE u w huw
    refine ⟨fun h => aux hE u w huw h.1 h.2, fun h => aux hE w u huw.symm h.2 h.1⟩
  · intro hL
    refine ⟨hd, fun c => ?_⟩
    by_cases hall : ∀ v ∈ c.supp, deg H v = 2
    · exact Or.inr hall
    left
    push Not at hall
    obtain ⟨x, hx, hx2⟩ := hall
    have hc : c = H.connectedComponentMk x := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx; exact hx.symm
    subst hc
    have hdx := hd x
    rcases (show deg H x = 0 ∨ deg H x = 1 by omega) with h0 | h1
    · have hempty : H.neighborSet x = ∅ := by
        unfold deg at h0; exact (Set.ncard_eq_zero).mp h0
      have hsub : (H.connectedComponentMk x).supp ⊆ {x} := by
        refine supp_sub (Set.mem_singleton x) fun a ha b hab => ?_
        rw [Set.mem_singleton_iff] at ha; subst ha
        have : b ∈ H.neighborSet a := hab
        rw [hempty] at this; exact absurd this (Set.notMem_empty b)
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_singleton] at this; omega
    · obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (show (H.neighborSet x).ncard = 1 from h1)
      have hxy : H.Adj x y := by
        have : y ∈ H.neighborSet x := by rw [hy]; exact Set.mem_singleton y
        exact this
      have hok := hL x y hxy
      have hy1 : 1 ≤ deg H y := by
        unfold deg
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hxy.symm⟩
      have hdy := hd y
      have hy1' : deg H y = 1 := by unfold ok at hok; omega
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (show (H.neighborSet y).ncard = 1 from hy1')
      have hzx : z = x := by
        have : x ∈ H.neighborSet y := hxy.symm
        rw [hz] at this; exact (Set.mem_singleton_iff.mp this).symm
      subst hzx
      have hsub : (H.connectedComponentMk z).supp ⊆ {z, y} := by
        refine supp_sub (Set.mem_insert z {y}) fun a ha b hab => ?_
        rcases ha with rfl | ha
        · have : b ∈ H.neighborSet a := hab
          rw [hy] at this; exact Or.inr this
        · rw [Set.mem_singleton_iff] at ha; subst ha
          have : b ∈ H.neighborSet a := hab
          rw [hz] at this; exact Or.inl this
      have := Set.ncard_le_ncard hsub
      have h2 := Set.ncard_insert_le z ({y} : Set (ZMod (2*n)))
      rw [Set.ncard_singleton] at h2; omega

/-- The bit-level vertex condition at v (with its left cycle edge and its rung). -/
def Dg {n : ℕ} (p : (ZMod (2*n) → Bool) × (ZMod (2*n) → Bool)) (v : ZMod (2*n)) : ℕ :=
  (p.1 (v-1)).toNat + (p.1 v).toNat + (p.2 v).toNat

def Cond {n : ℕ} (p : (ZMod (2*n) → Bool) × (ZMod (2*n) → Bool)) : Prop :=
  (∀ v, p.2 (v + n) = p.2 v) ∧
  ∀ v, lo ≤ Dg p v ∧ Dg p v ≤ 2 ∧ ((p.1 (v-1)).toNat = 1 → ok (Dg p (v-1)) (Dg p v)) ∧
    ((p.2 v).toNat = 1 → ok (Dg p v) (Dg p (v + n)))

theorem toNat_one {b : Bool} : b.toNat = 1 ↔ b = true := by cases b <;> simp

theorem gr_cond {n : ℕ} (hF : Facts n) (e r : ZMod (2*n) → Bool) (hs : ∀ v, r (v + n) = r v) :
    GoodG (gr hF e r) ↔ ∀ v, lo ≤ Dg (e, r) v ∧ Dg (e, r) v ≤ 2 ∧
      ((e (v-1)).toNat = 1 → ok (Dg (e, r) (v-1)) (Dg (e, r) v)) ∧
      ((r v).toNat = 1 → ok (Dg (e, r) v) (Dg (e, r) (v + n))) := by
  have hn0 : NeZero (2*n) := ⟨fun h => hF.nz (by
    have : n = 0 := by omega
    subst this; simp)⟩
  have hdeg : ∀ v, deg (gr hF e r) v = Dg (e, r) v := fun v => deg_gr hF e r hs v
  rw [goodG_iff]
  constructor
  · rintro ⟨hlo, hE⟩
    have hd : ∀ v, deg (gr hF e r) v ≤ 2 := hE.1
    have hL := (elem_iff _ hd).1 hE
    intro v
    refine ⟨by rw [← hdeg]; exact hlo v, by rw [← hdeg]; exact hd v, fun h => ?_, fun h => ?_⟩
    · have := hL (v-1) v (by
        rw [toNat_one] at h
        have := (gr_adj1 hF e r (v-1)).2 h
        rwa [sub_add_cancel] at this)
      rwa [hdeg, hdeg] at this
    · have := hL v (v + n) ((gr_adjn hF e r hs v).2 (toNat_one.1 h))
      rwa [hdeg, hdeg] at this
  · intro hc
    have hd : ∀ v, deg (gr hF e r) v ≤ 2 := fun v => by rw [hdeg]; exact (hc v).2.1
    refine ⟨fun v => by rw [hdeg]; exact (hc v).1, (elem_iff _ hd).2 fun u w huw => ?_⟩
    rw [hdeg, hdeg]
    rw [gr_adj] at huw
    rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · have := (hc w).2.2.1
      rw [show w - 1 = u by rw [h1]; ring] at this
      exact this (toNat_one.2 h2)
    · have := (hc u).2.2.1
      rw [show u - 1 = w by rw [h1]; ring] at this
      exact ok_symm (this (toNat_one.2 h2))
    · subst h1; exact (hc u).2.2.2 (toNat_one.2 h2)

theorem a_eq_ncard {n : ℕ} (hn : 2 ≤ n) :
    a n = Set.ncard {p : (ZMod (2*n) → Bool) × (ZMod (2*n) → Bool) | Cond p} := by
  classical
  have hF := facts hn
  have himg : {H : SimpleGraph (ZMod (2*n)) | H ≤ moebius n ∧ GoodG H} =
      (fun p => gr hF p.1 p.2) '' {p | Cond p} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hH, hd⟩
      have hs : ∀ v, (enc H).2 (v + n) = (enc H).2 v := by
        intro v
        simp only [enc]
        congr 1
        rw [H.adj_comm, show v + n + n = v by linear_combination hF.nn]
      have hgr : gr hF (enc H).1 (enc H).2 = H := by
        ext u w
        simp only [gr_adj, enc, decide_eq_true_eq]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩)
          · subst h1; exact h2
          · subst h1; exact h2.symm
          · subst h1; exact h2
        · intro h
          rcases (madj hF u w).1 (hH h) with h1 | h1 | h1
          · subst h1; exact Or.inl ⟨rfl, h⟩
          · subst h1; exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
          · subst h1
            refine Or.inr (Or.inr ⟨rfl, h, ?_⟩)
            rw [show u + n + n = u by linear_combination hF.nn]; exact h.symm
      refine ⟨enc H, ⟨hs, ?_⟩, hgr⟩
      rw [← hgr] at hd
      exact (gr_cond hF _ _ hs).1 hd
    · rintro ⟨p, ⟨hs, hc⟩, rfl⟩
      exact ⟨gr_le hF _ _, (gr_cond hF _ _ hs).2 hc⟩
  rw [a_set, himg, Set.InjOn.ncard_image]
  rintro ⟨e, r⟩ ⟨hs, -⟩ ⟨e', r'⟩ ⟨hs', -⟩ h
  simp only at h hs hs'
  have h1 : ∀ v, e v = e' v := fun v => by
    rw [Bool.eq_iff_iff, ← gr_adj1 hF e r v, ← gr_adj1 hF e' r' v, h]
  have h2 : ∀ v, r v = r' v := fun v => by
    rw [Bool.eq_iff_iff, ← gr_adjn hF e r hs v, ← gr_adjn hF e' r' hs' v, h]
  simp only [Prod.mk.injEq]
  exact ⟨funext h1, funext h2⟩

/-! ## Stage 2: bits ↔ rung states (rung, right top, right bottom, left top, left bottom) -/

abbrev S32 := Bool × Bool × Bool × Bool × Bool

def dT (z : S32) : ℕ := z.2.2.2.1.toNat + z.2.1.toNat + z.1.toNat
def dB (z : S32) : ℕ := z.2.2.2.2.toNat + z.2.2.1.toNat + z.1.toNat

def R (y z : S32) : Prop :=
  z.2.2.2.1.toNat = y.2.1.toNat ∧ z.2.2.2.2.toNat = y.2.2.1.toNat ∧
  lo ≤ dT z ∧ dT z ≤ 2 ∧ lo ≤ dB z ∧ dB z ≤ 2 ∧
  (y.2.1.toNat = 1 → ok (dT y) (dT z)) ∧ (y.2.2.1.toNat = 1 → ok (dB y) (dB z)) ∧
  (z.1.toNat = 1 → ok (dT z) (dB z))

instance : DecidableRel R := fun _ _ => by unfold R ok; infer_instance

def sw (z : S32) : S32 := (z.1, z.2.2.1, z.2.1, z.2.2.2.2, z.2.2.2.1)

def ChainTwist {m : ℕ} (x : Fin (m+1) → S32) : Prop :=
  (∀ i : Fin m, R (x i.castSucc) (x i.succ)) ∧ R (sw (x (Fin.last m))) (x 0)

def Psi {m : ℕ} (p : (ZMod (2*(m+1)) → Bool) × (ZMod (2*(m+1)) → Bool)) : Fin (m+1) → S32 :=
  fun k => (p.2 ((k:ℕ) : ZMod (2*(m+1))), p.1 ((k:ℕ) : ZMod (2*(m+1))),
    p.1 (((k:ℕ) : ZMod (2*(m+1))) + ((m+1 : ℕ) : ZMod (2*(m+1)))),
    p.1 (((k:ℕ) : ZMod (2*(m+1))) - 1),
    p.1 (((k:ℕ) : ZMod (2*(m+1))) + ((m+1 : ℕ) : ZMod (2*(m+1))) - 1))

def idx {m : ℕ} (j : ℕ) : Fin (m+1) := ⟨j % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def Phi {m : ℕ} (x : Fin (m+1) → S32) : (ZMod (2*(m+1)) → Bool) × (ZMod (2*(m+1)) → Bool) :=
  (fun v => if v.val < m+1 then (x (idx v.val)).2.1 else (x (idx v.val)).2.2.1,
   fun v => (x (idx v.val)).1)

theorem cover {m : ℕ} (v : ZMod (2*(m+1))) :
    ∃ k : Fin (m+1), v = ((k:ℕ) : ZMod (2*(m+1))) ∨
      v = ((k:ℕ) : ZMod (2*(m+1))) + ((m+1 : ℕ) : ZMod (2*(m+1))) := by
  have : NeZero (2*(m+1)) := ⟨by omega⟩
  have hv := ZMod.val_lt v
  by_cases h : v.val < m+1
  · exact ⟨⟨v.val, h⟩, Or.inl (ZMod.natCast_zmod_val v).symm⟩
  · refine ⟨⟨v.val - (m+1), by omega⟩, Or.inr ?_⟩
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]

theorem cond_iff {m : ℕ} (e r : ZMod (2*(m+1)) → Bool)
    (hs : ∀ v, r (v + ((m+1 : ℕ) : ZMod (2*(m+1)))) = r v) :
    (∀ v, lo ≤ Dg (e, r) v ∧ Dg (e, r) v ≤ 2 ∧
      ((e (v-1)).toNat = 1 → ok (Dg (e, r) (v-1)) (Dg (e, r) v)) ∧
      ((r v).toNat = 1 → ok (Dg (e, r) v) (Dg (e, r) (v + ((m+1 : ℕ) : ZMod (2*(m+1))))))) ↔
      ChainTwist (Psi (e, r)) := by
  set Nc : ZMod (2*(m+1)) := ((m+1 : ℕ) : ZMod (2*(m+1))) with hNc
  set C : ZMod (2*(m+1)) → Prop := fun v => lo ≤ Dg (e, r) v ∧ Dg (e, r) v ≤ 2 ∧
      ((e (v-1)).toNat = 1 → ok (Dg (e, r) (v-1)) (Dg (e, r) v)) ∧
      ((r v).toNat = 1 → ok (Dg (e, r) v) (Dg (e, r) (v + Nc))) with hC
  have key : (∀ v, C v) ↔ ∀ k : Fin (m+1), C ((k:ℕ)) ∧ C ((k:ℕ) + Nc) := by
    constructor
    · intro h k; exact ⟨h _, h _⟩
    · intro h v
      obtain ⟨k, rfl | rfl⟩ := cover v
      exacts [(h k).1, (h k).2]
  rw [key, Fin.forall_fin_succ, and_comm]
  unfold ChainTwist R sw Psi dT dB
  simp only [← hNc, hC, Dg]
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]
  have h2 : ((2*(m+1) : ℕ) : ZMod (2*(m+1))) = 0 := ZMod.natCast_self _
  have eNN : ∀ x : ZMod (2*(m+1)), x + Nc + Nc = x := by
    intro x; rw [hNc]; push_cast at h2 ⊢; linear_combination h2
  have e0 : ((0:ℕ) : ZMod (2*(m+1))) - 1 = (m:ℕ) + Nc := by
    rw [hNc]; push_cast at h2 ⊢; linear_combination -h2
  have e0' : ((0:ℕ) : ZMod (2*(m+1))) + Nc - 1 = (m:ℕ) := by
    rw [hNc]; push_cast; ring
  have e1 : ∀ i : ℕ, ((i+1 : ℕ) : ZMod (2*(m+1))) - 1 = (i:ℕ) := by
    intro i; push_cast; ring
  have e1' : ∀ i : ℕ, ((i+1 : ℕ) : ZMod (2*(m+1))) + Nc - 1 = (i:ℕ) + Nc := by
    intro i; push_cast; ring
  have e00 : ((0:ℕ) : ZMod (2*(m+1))) + Nc = Nc := by simp
  have eN : Nc - 1 = (m:ℕ) := by rw [hNc]; push_cast; ring
  have eN' : (m:ℕ) + Nc - 1 = ((m:ℕ) : ZMod (2*(m+1))) - 1 + Nc := by ring
  have eNc2 : Nc + Nc = ((0:ℕ) : ZMod (2*(m+1))) := by simpa using eNN 0
  have hr0 : r Nc = r ((0:ℕ) : ZMod (2*(m+1))) := by rw [← e00, hs]
  simp only [eNN, e0, e1, e1', e00, eN, hs, eNc2, hr0]
  unfold ok
  simp only [imp_iff_not_or, not_and_or, true_and]
  apply and_congr
  · apply forall_congr'; intro i
    constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

theorem toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

theorem psi_phi {m : ℕ} (x : Fin (m+1) → S32) (hx : ChainTwist x) : Psi (Phi x) = x := by
  have hval : ∀ j : ℕ, j < 2*(m+1) → (((j:ℕ) : ZMod (2*(m+1)))).val = j := fun j hj => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  have hidx : ∀ k : Fin (m+1), (idx (k:ℕ) : Fin (m+1)) = k := fun k => Fin.ext (Nat.mod_eq_of_lt k.2)
  have hidx2 : ∀ k : Fin (m+1), (idx ((k:ℕ) + (m+1)) : Fin (m+1)) = k := fun k => Fin.ext (by
    simp only [idx, Nat.add_mod_right, Nat.mod_eq_of_lt k.2])
  have hE : ∀ k : Fin (m+1), (Phi x).1 ((k:ℕ) : ZMod (2*(m+1))) = (x k).2.1 := fun k => by
    simp only [Phi, hval k (by omega), hidx, if_pos k.2]
  have hE2 : ∀ k : Fin (m+1),
      (Phi x).1 (((k:ℕ) : ZMod (2*(m+1))) + ((m+1 : ℕ) : ZMod (2*(m+1)))) = (x k).2.2.1 := fun k => by
    rw [← Nat.cast_add]
    simp only [Phi, hval _ (show (k:ℕ) + (m+1) < 2*(m+1) by omega), hidx2,
      if_neg (show ¬ (k:ℕ) + (m+1) < m+1 by omega)]
  have hR : ∀ k : Fin (m+1), (Phi x).2 ((k:ℕ) : ZMod (2*(m+1))) = (x k).1 := fun k => by
    simp only [Phi, hval k (by omega), hidx]
  have h2 : ((2*(m+1) : ℕ) : ZMod (2*(m+1))) = 0 := ZMod.natCast_self _
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · obtain ⟨-, h0⟩ := hx
    unfold R sw at h0
    have a1 : ((((0 : Fin (m+1)) : ℕ) : ZMod (2*(m+1)))) - 1 =
        (((Fin.last m : Fin (m+1)) : ℕ) : ZMod (2*(m+1))) + ((m+1 : ℕ) : ZMod (2*(m+1))) := by
      simp only [Fin.val_zero, Fin.val_last]; push_cast at h2 ⊢; linear_combination -h2
    have a2 : ((((0 : Fin (m+1)) : ℕ) : ZMod (2*(m+1)))) + ((m+1 : ℕ) : ZMod (2*(m+1))) - 1 =
        (((Fin.last m : Fin (m+1)) : ℕ) : ZMod (2*(m+1))) := by
      simp only [Fin.val_zero, Fin.val_last]; push_cast; ring
    simp only [Psi, a1, a2, hE, hE2, hR]
    try simp only at h0
    rw [← toNat_inj h0.1, ← toNat_inj h0.2.1]
  · obtain ⟨hc, -⟩ := hx
    have h0 := hc i
    unfold R at h0
    have a1 : ((((i.succ : Fin (m+1)) : ℕ) : ZMod (2*(m+1)))) - 1 =
        (((i.castSucc : Fin (m+1)) : ℕ) : ZMod (2*(m+1))) := by
      simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    have a2 : ((((i.succ : Fin (m+1)) : ℕ) : ZMod (2*(m+1)))) + ((m+1 : ℕ) : ZMod (2*(m+1))) - 1 =
        (((i.castSucc : Fin (m+1)) : ℕ) : ZMod (2*(m+1))) + ((m+1 : ℕ) : ZMod (2*(m+1))) := by
      simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; ring
    simp only [Psi, a1, a2, hE, hE2, hR]
    try simp only at h0
    rw [← toNat_inj h0.1, ← toNat_inj h0.2.1]

theorem phi_symm {m : ℕ} (x : Fin (m+1) → S32) (v : ZMod (2*(m+1))) :
    (Phi x).2 (v + ((m+1 : ℕ) : ZMod (2*(m+1)))) = (Phi x).2 v := by
  have : NeZero (2*(m+1)) := ⟨by omega⟩
  have hv : (v + ((m+1 : ℕ) : ZMod (2*(m+1)))).val = (v.val + (m+1)) % (2*(m+1)) := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (show m+1 < 2*(m+1) by omega)]
  have hi : (idx ((v.val + (m+1)) % (2*(m+1))) : Fin (m+1)) = idx v.val := Fin.ext (by
    simp only [idx]
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 2 rfl), Nat.add_mod_right])
  simp only [Phi, hv, hi]

theorem ncard_cond (m : ℕ) :
    Set.ncard {p : (ZMod (2*(m+1)) → Bool) × (ZMod (2*(m+1)) → Bool) | Cond p} =
      Set.ncard {x : Fin (m+1) → S32 | ChainTwist x} := by
  apply Set.ncard_congr (fun p _ => Psi p)
  · rintro ⟨e, r⟩ ⟨hs, hc⟩
    exact (cond_iff e r hs).1 hc
  · rintro ⟨e, r⟩ ⟨e', r'⟩ ⟨hs, -⟩ ⟨hs', -⟩ h
    simp only at hs hs' h
    have hk : ∀ k : Fin (m+1), Psi (e, r) k = Psi (e', r') k := fun k => by rw [h]
    simp only [Psi, Prod.mk.injEq] at hk
    simp only [Prod.mk.injEq]
    constructor
    · funext v
      obtain ⟨k, rfl | rfl⟩ := cover v
      exacts [(hk k).2.1, (hk k).2.2.1]
    · funext v
      obtain ⟨k, rfl | rfl⟩ := cover v
      · exact (hk k).1
      · rw [hs, hs']; exact (hk k).1
  · intro x hx
    refine ⟨Phi x, ⟨phi_symm x, ?_⟩, psi_phi x hx⟩
    have := (cond_iff (Phi x).1 (Phi x).2 (phi_symm x)).2
    rw [Prod.mk.eta, psi_phi x hx] at this
    exact this hx
section Walks
variable {S : Type*} (M : S → S → ℤ)

theorem cons_succ_castSucc {m : ℕ} (c : S) (y : Fin (m+1) → S) (i : Fin m) :
    (Fin.cons c y : Fin (m+2) → S) i.succ.castSucc = y i.castSucc := by
  rw [← Fin.succ_castSucc, Fin.cons_succ]

theorem cons_last' {m : ℕ} (c : S) (y : Fin (m+1) → S) :
    (Fin.cons c y : Fin (m+2) → S) (Fin.last (m+1)) = y (Fin.last m) := by
  rw [← Fin.succ_last, Fin.cons_succ]

theorem walk_sum [Fintype S] [DecidableEq S] (m : ℕ) (a : S) (g : S → ℤ) :
    ∑ x : Fin (m+1) → S, (if x 0 = a then (1:ℤ) else 0) *
      (∏ i : Fin m, M (x i.castSucc) (x i.succ)) * g (x (Fin.last m)) =
    ∑ b, (Matrix.of M ^ m) a b * g b := by
  induction m generalizing a with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp [Equiv.funUnique, Matrix.one_apply]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+2) => S)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.cons_succ, cons_succ_castSucc, cons_last']
    rw [Finset.sum_eq_single a]
    · simp only [if_true, one_mul]
      have h3 : ∀ y : Fin (m+1) → S, M a (y 0) * (∏ i : Fin m, M (y i.castSucc) (y i.succ)) * g (y (Fin.last m)) =
          ∑ a', M a a' * ((if y 0 = a' then (1:ℤ) else 0) * (∏ i : Fin m, M (y i.castSucc) (y i.succ)) * g (y (Fin.last m))) := by
        intro y
        rw [Finset.sum_eq_single (y 0)]
        · simp; ring
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      simp only [h3]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ih]
      rw [pow_succ']
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    · intro b _ hb; simp [hb]
    · simp

theorem closed_sum [Fintype S] [DecidableEq S] (m : ℕ) (σ : S → S) :
    ∑ x : Fin (m+1) → S, (∏ i : Fin m, M (x i.castSucc) (x i.succ)) * M (σ (x (Fin.last m))) (x 0) =
    ∑ a, ∑ b, (Matrix.of M ^ m) a b * M (σ b) a := by
  simp only [← walk_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x 0)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp
end Walks
private def q0 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def q1 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def q2 : Fin 32 → ℤ := ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def q3 : Fin 32 → ℤ := ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0]
private def q4 : Fin 32 → ℤ := ![0, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 0]
private def q5 : Fin 32 → ℤ := ![0, 6, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0, 0, 5, 0]
private def q6 : Fin 32 → ℤ := ![0, 14, 0, 0, 0, 0, 14, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 11, 0, 0, 0, 0, 11, 0]
private def q7 : Fin 32 → ℤ := ![0, 31, 0, 0, 0, 0, 31, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 25, 0, 0, 0, 0, 25, 0]
private def q8 : Fin 32 → ℤ := ![0, 70, 0, 0, 0, 0, 70, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 56, 0, 0, 0, 0, 56, 0]
private def q9 : Fin 32 → ℤ := ![0, 157, 0, 0, 0, 0, 157, 157, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 70, 126, 0, 0, 0, 0, 126, 0]
private def q10 : Fin 32 → ℤ := ![0, 353, 0, 0, 0, 0, 353, 353, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 157, 283, 0, 0, 0, 0, 283, 0]
private def q11 : Fin 32 → ℤ := ![0, 793, 0, 0, 0, 0, 793, 793, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 353, 636, 0, 0, 0, 0, 636, 0]
private def q12 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def q13 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def q14 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]
private def q15 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def q16 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def q17 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0]
private def q18 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0]
private def q19 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]
private def q20 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0]
private def q21 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0]
private def q22 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 8, 0, 0, 0, 5, 0, 0, 0, 0, 0]
private def q23 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0]
private def q24 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0]
private def q25 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 13, 0, 0, 0, 8, 0, 0, 0, 0, 0]
private def q26 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 21, 0, 0, 0, 13, 0, 0, 0, 0, 0]
private def q27 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0]
private def q28 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0]
private def q29 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 34, 0, 0, 0, 21, 0, 0, 0, 0, 0]
private def q30 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 0, 0, 55, 0, 0, 0, 34, 0, 0, 0, 0, 0]
private def q31 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 0]
private def q32 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
private def q33 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def q34 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def q35 : Fin 32 → ℤ := ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0]
private def q36 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0]
private def q37 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def q38 : Fin 32 → ℤ := ![0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 2, 0]
private def q39 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def q40 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0]
private def q41 : Fin 32 → ℤ := ![0, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 4, 0]
private def q42 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 0]
private def q43 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]
private def q44 : Fin 32 → ℤ := ![0, 11, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 0, 0, 0, 0, 9, 0]
private def q45 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0]
private def q46 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 0, 0, 5, 0, 0, 0, 3, 0, 0, 0, 0, 0]
private def q47 : Fin 32 → ℤ := ![0, 25, 0, 0, 0, 0, 25, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 20, 0, 0, 0, 0, 20, 0]
private def q48 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 8, 0, 0, 0, 5, 0, 0, 0, 0, 0]
private def q49 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0]
private def q50 : Fin 32 → ℤ := ![0, 56, 0, 0, 0, 0, 56, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 45, 0, 0, 0, 0, 45, 0]
private def q51 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 13, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0]
private def q52 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 13, 0, 0, 13, 0, 0, 0, 8, 0, 0, 0, 0, 0]
private def q53 : Fin 32 → ℤ := ![0, 126, 0, 0, 0, 0, 126, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 101, 0, 0, 0, 0, 101, 0]
private def q54 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 21, 0, 0, 21, 0, 0, 0, 13, 0, 0, 0, 0, 0]
private def q55 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0]
private def q56 : Fin 32 → ℤ := ![0, 283, 0, 0, 0, 0, 283, 283, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 227, 0, 0, 0, 0, 227, 0]
private def q57 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 34, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0]
private def q58 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 34, 0, 0, 34, 0, 0, 0, 21, 0, 0, 0, 0, 0]
private def q59 : Fin 32 → ℤ := ![0, 636, 0, 0, 0, 0, 636, 636, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 283, 510, 0, 0, 0, 0, 510, 0]
private def q60 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 55, 0, 0, 55, 0, 0, 0, 34, 0, 0, 0, 0, 0]
private def q61 : Fin 32 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 55, 55, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 0]

def tbl1 : Fin 32 → Fin 32 → ℤ := ![
  q2,
  q2,
  q0,
  q12,
  q1,
  q13,
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  q32,
  q2,
  q2,
  q12,
  q33,
  q1,
  q13,
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0],
  q2,
  q2,
  q0,
  q12,
  q13,
  q34,
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0],
  q2,
  q2,
  q12,
  q33,
  q13,
  q34,
  q32,
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0]]

def tbl2 : Fin 32 → Fin 32 → ℤ := ![
  q3,
  q3,
  q1,
  q14,
  q0,
  q15,
  q2,
  q35,
  q3,
  q3,
  q14,
  q36,
  q0,
  q15,
  q12,
  ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0],
  q3,
  q3,
  q1,
  q14,
  q15,
  q37,
  q13,
  ![0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0],
  q3,
  q3,
  q14,
  q36,
  q15,
  q37,
  q35,
  ![0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0]]

def tbl3 : Fin 32 → Fin 32 → ℤ := ![
  q4,
  q4,
  q0,
  q16,
  q1,
  q17,
  q3,
  q38,
  q4,
  q4,
  q16,
  q39,
  q1,
  q17,
  q14,
  ![0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 0, 2, 0],
  q4,
  q4,
  q0,
  q16,
  q17,
  q40,
  q15,
  ![0, 2, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 2, 0],
  q4,
  q4,
  q16,
  q39,
  q17,
  q40,
  q38,
  ![0, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 3, 1, 0, 1, 0, 3, 0]]

def tbl4 : Fin 32 → Fin 32 → ℤ := ![
  q5,
  q5,
  q1,
  q18,
  q0,
  q19,
  q4,
  q41,
  q5,
  q5,
  q18,
  q42,
  q0,
  q19,
  q16,
  ![0, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 2, 4, 1, 0, 0, 0, 4, 0],
  q5,
  q5,
  q1,
  q18,
  q19,
  q43,
  q17,
  ![0, 5, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 1, 0, 4, 0],
  q5,
  q5,
  q18,
  q42,
  q19,
  q43,
  q41,
  ![0, 8, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 0, 0, 2, 0, 3, 6, 1, 0, 1, 0, 6, 0]]

def tbl5 : Fin 32 → Fin 32 → ℤ := ![
  q6,
  q6,
  q0,
  q20,
  q1,
  q21,
  q5,
  q44,
  q6,
  q6,
  q20,
  q45,
  q1,
  q21,
  q18,
  ![0, 11, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 0, 0, 2, 0, 9, 0],
  q6,
  q6,
  q0,
  q20,
  q21,
  q46,
  q19,
  ![0, 11, 0, 0, 0, 0, 11, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 5, 9, 2, 0, 0, 0, 9, 0],
  q6,
  q6,
  q20,
  q45,
  q21,
  q46,
  q44,
  ![0, 17, 0, 0, 0, 0, 17, 17, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 3, 0, 0, 3, 0, 8, 14, 2, 0, 2, 0, 14, 0]]

def tbl6 : Fin 32 → Fin 32 → ℤ := ![
  q7,
  q7,
  q1,
  q22,
  q0,
  q23,
  q6,
  q47,
  q7,
  q7,
  q22,
  q48,
  q0,
  q23,
  q20,
  ![0, 25, 0, 0, 0, 0, 25, 25, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 5, 0, 11, 20, 3, 0, 0, 0, 20, 0],
  q7,
  q7,
  q1,
  q22,
  q23,
  q49,
  q21,
  ![0, 25, 0, 0, 0, 0, 25, 25, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 20, 0, 0, 3, 0, 20, 0],
  q7,
  q7,
  q22,
  q48,
  q23,
  q49,
  q47,
  ![0, 39, 0, 0, 0, 0, 39, 39, 0, 0, 0, 0, 0, 5, 5, 0, 0, 0, 0, 5, 0, 0, 5, 0, 17, 31, 3, 0, 3, 0, 31, 0]]

def tbl7 : Fin 32 → Fin 32 → ℤ := ![
  q8,
  q8,
  q0,
  q24,
  q1,
  q25,
  q7,
  q50,
  q8,
  q8,
  q24,
  q51,
  q1,
  q25,
  q22,
  ![0, 56, 0, 0, 0, 0, 56, 56, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 45, 0, 0, 5, 0, 45, 0],
  q8,
  q8,
  q0,
  q24,
  q25,
  q52,
  q23,
  ![0, 56, 0, 0, 0, 0, 56, 56, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 8, 0, 25, 45, 5, 0, 0, 0, 45, 0],
  q8,
  q8,
  q24,
  q51,
  q25,
  q52,
  q50,
  ![0, 87, 0, 0, 0, 0, 87, 87, 0, 0, 0, 0, 0, 8, 8, 0, 0, 0, 0, 8, 0, 0, 8, 0, 39, 70, 5, 0, 5, 0, 70, 0]]

def tbl8 : Fin 32 → Fin 32 → ℤ := ![
  q9,
  q9,
  q1,
  q26,
  q0,
  q27,
  q8,
  q53,
  q9,
  q9,
  q26,
  q54,
  q0,
  q27,
  q24,
  ![0, 126, 0, 0, 0, 0, 126, 126, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 13, 0, 56, 101, 8, 0, 0, 0, 101, 0],
  q9,
  q9,
  q1,
  q26,
  q27,
  q55,
  q25,
  ![0, 126, 0, 0, 0, 0, 126, 126, 0, 0, 0, 0, 0, 13, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 56, 101, 0, 0, 8, 0, 101, 0],
  q9,
  q9,
  q26,
  q54,
  q27,
  q55,
  q53,
  ![0, 196, 0, 0, 0, 0, 196, 196, 0, 0, 0, 0, 0, 13, 13, 0, 0, 0, 0, 13, 0, 0, 13, 0, 87, 157, 8, 0, 8, 0, 157, 0]]

def tbl9 : Fin 32 → Fin 32 → ℤ := ![
  q10,
  q10,
  q0,
  q28,
  q1,
  q29,
  q9,
  q56,
  q10,
  q10,
  q28,
  q57,
  q1,
  q29,
  q26,
  ![0, 283, 0, 0, 0, 0, 283, 283, 0, 0, 0, 0, 0, 21, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 126, 227, 0, 0, 13, 0, 227, 0],
  q10,
  q10,
  q0,
  q28,
  q29,
  q58,
  q27,
  ![0, 283, 0, 0, 0, 0, 283, 283, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 21, 0, 126, 227, 13, 0, 0, 0, 227, 0],
  q10,
  q10,
  q28,
  q57,
  q29,
  q58,
  q56,
  ![0, 440, 0, 0, 0, 0, 440, 440, 0, 0, 0, 0, 0, 21, 21, 0, 0, 0, 0, 21, 0, 0, 21, 0, 196, 353, 13, 0, 13, 0, 353, 0]]

def tbl10 : Fin 32 → Fin 32 → ℤ := ![
  q11,
  q11,
  q1,
  q30,
  q0,
  q31,
  q10,
  q59,
  q11,
  q11,
  q30,
  q60,
  q0,
  q31,
  q28,
  ![0, 636, 0, 0, 0, 0, 636, 636, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 34, 0, 283, 510, 21, 0, 0, 0, 510, 0],
  q11,
  q11,
  q1,
  q30,
  q31,
  q61,
  q29,
  ![0, 636, 0, 0, 0, 0, 636, 636, 0, 0, 0, 0, 0, 34, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0, 283, 510, 0, 0, 21, 0, 510, 0],
  q11,
  q11,
  q30,
  q60,
  q31,
  q61,
  q59,
  ![0, 989, 0, 0, 0, 0, 989, 989, 0, 0, 0, 0, 0, 34, 34, 0, 0, 0, 0, 34, 0, 0, 34, 0, 440, 793, 21, 0, 21, 0, 793, 0]]


/-! ## Stage 3: transfer matrix -/

def Mf (y z : S32) : ℤ := if R y z then 1 else 0

def trM (A : Matrix S32 S32 ℤ) : ℤ := ∑ a, ∑ b, A a b * Mf (sw b) a

def tr (k : ℕ) : ℤ := trM (Matrix.of Mf ^ k)

theorem card_chain (m : ℕ) :
    (Set.ncard {x : Fin (m+1) → S32 | ChainTwist x} : ℤ) = tr m := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  push_cast
  unfold tr trM
  rw [← closed_sum Mf m sw]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold ChainTwist Mf
  rw [Finset.prod_boole]
  by_cases h1 : ∀ i : Fin m, R (x i.castSucc) (x i.succ) <;>
    by_cases h2 : R (sw (x (Fin.last m))) (x 0) <;> simp [h1, h2]

theorem a_eq_tr (m : ℕ) (hm : 1 ≤ m) : (a (m+1) : ℤ) = tr m := by
  rw [a_eq_ncard (by omega), ncard_cond m, card_chain m]

def code (z : S32) : Fin 32 :=
  Fin.ofNat 32 (z.1.toNat + 2 * z.2.1.toNat + 4 * z.2.2.1.toNat + 8 * z.2.2.2.1.toNat + 16 * z.2.2.2.2.toNat)

def P (t : Fin 32 → Fin 32 → ℤ) : Matrix S32 S32 ℤ := Matrix.of fun y z => t (code y) (code z)

theorem pw1 : Matrix.of Mf ^ 1 = P tbl1 := by rw [pow_one]; decide +kernel

theorem pw2 : Matrix.of Mf ^ 2 = P tbl2 := by
  rw [pow_succ, pw1, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel

theorem pw3 : Matrix.of Mf ^ 3 = P tbl3 := by
  rw [pow_succ, pw2, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel

theorem pw4 : Matrix.of Mf ^ 4 = P tbl4 := by
  rw [pow_succ, pw3, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel

theorem pw5 : Matrix.of Mf ^ 5 = P tbl5 := by
  rw [pow_succ, pw4, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel

theorem pw6 : Matrix.of Mf ^ 6 = P tbl6 := by
  rw [pow_succ, pw5, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel

theorem pw7 : Matrix.of Mf ^ 7 = P tbl7 := by
  rw [pow_succ, pw6, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel

theorem pw8 : Matrix.of Mf ^ 8 = P tbl8 := by
  rw [pow_succ, pw7, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel

theorem pw9 : Matrix.of Mf ^ 9 = P tbl9 := by
  rw [pow_succ, pw8, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel

theorem pw10 : Matrix.of Mf ^ 10 = P tbl10 := by
  rw [pow_succ, pw9, (pow_one (Matrix.of Mf)).symm.trans pw1]
  decide +kernel


theorem trM_add (A B : Matrix S32 S32 ℤ) : trM (A + B) = trM A + trM B := by
  simp [trM, add_mul, Finset.sum_add_distrib]

theorem trM_zsmul (c : ℤ) (A : Matrix S32 S32 ℤ) : trM (c • A) = c * trM A := by
  simp [trM, Finset.mul_sum, mul_assoc]

theorem trM_zero : trM 0 = 0 := by simp [trM]

theorem trM_sum (s : Finset ℕ) (f : ℕ → Matrix S32 S32 ℤ) : trM (∑ i ∈ s, f i) = ∑ i ∈ s, trM (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [trM_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, trM_add, ih]

def cc : ℕ → ℤ
  | 1 => -1
  | 2 => 1
  | 3 => 6
  | 4 => -5
  | 5 => -12
  | 6 => 8
  | 7 => 9
  | 8 => -5
  | 9 => -2
  | 10 => 1
  | _ => 0


theorem ident : ∑ i ∈ Finset.range 11, cc i • (Matrix.of Mf) ^ i = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pw1, pw2, pw3, pw4, pw5, pw6, pw7, pw8, pw9, pw10] 
  decide +kernel

theorem tr_rel (j : ℕ) : ∑ i ∈ Finset.range 11, cc i * tr (j + i) = 0 := by
  have h := congrArg (fun A => trM ((Matrix.of Mf) ^ j * A)) ident
  simp only [Finset.mul_sum, mul_smul_comm, ← pow_add, mul_zero, trM_sum, trM_zsmul, trM_zero] at h
  exact h

theorem tr_vals : tr 1 = 6 ∧ tr 2 = 21 ∧ tr 3 = 26 ∧ tr 4 = 81 ∧ tr 5 = 129 ∧ tr 6 = 349 ∧ tr 7 = 650 ∧ tr 8 = 1614 ∧ tr 9 = 3281 := by
  unfold tr
  rw [pw1, pw2, pw3, pw4, pw5, pw6, pw7, pw8, pw9]
  decide +kernel


theorem tr_rec (j : ℕ) : tr (j+10) = 2 * tr (j+9) + 5 * tr (j+8) - 9 * tr (j+7) - 8 * tr (j+6) + 12 * tr (j+5) +
    5 * tr (j+4) - 6 * tr (j+3) - tr (j+2) + tr (j+1) := by
  have h := tr_rel j
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cc, add_zero] at h
  linear_combination h


/-! ## Barker's conjectures -/

theorem barker_rec : ∀ n : ℕ, 10 < n →
    (a n : ℤ) = 2 * a (n - 1) + 5 * a (n - 2) - 9 * a (n - 3) - 8 * a (n - 4) + 12 * a (n - 5) + 5 * a (n - 6) - 6 * a (n - 7) - a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 11 := ⟨n - 11, by omega⟩
  rw [show j + 11 - 1 = (j + 9) + 1 by omega, show j + 11 - 2 = (j + 8) + 1 by omega, show j + 11 - 3 = (j + 7) + 1 by omega, show j + 11 - 4 = (j + 6) + 1 by omega, show j + 11 - 5 = (j + 5) + 1 by omega, show j + 11 - 6 = (j + 4) + 1 by omega, show j + 11 - 7 = (j + 3) + 1 by omega, show j + 11 - 8 = (j + 2) + 1 by omega, show j + 11 - 9 = (j + 1) + 1 by omega, show j + 11 = (j + 10) + 1 by omega]
  rw [a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), tr_rec]

theorem a_vals : a 2 = 6 ∧ a 3 = 21 ∧ a 4 = 26 ∧ a 5 = 81 ∧ a 6 = 129 ∧ a 7 = 349 ∧ a 8 = 650 ∧ a 9 = 1614 ∧ a 10 = 3281 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := tr_vals
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := a_eq_tr 1 (by norm_num); rw [h1] at this; exact_mod_cast this
  · have := a_eq_tr 2 (by norm_num); rw [h2] at this; exact_mod_cast this
  · have := a_eq_tr 3 (by norm_num); rw [h3] at this; exact_mod_cast this
  · have := a_eq_tr 4 (by norm_num); rw [h4] at this; exact_mod_cast this
  · have := a_eq_tr 5 (by norm_num); rw [h5] at this; exact_mod_cast this
  · have := a_eq_tr 6 (by norm_num); rw [h6] at this; exact_mod_cast this
  · have := a_eq_tr 7 (by norm_num); rw [h7] at this; exact_mod_cast this
  · have := a_eq_tr 8 (by norm_num); rw [h8] at this; exact_mod_cast this
  · have := a_eq_tr 9 (by norm_num); rw [h9] at this; exact_mod_cast this


open PowerSeries in
theorem gf_test (A : PowerSeries ℚ) :
    A * ((1 - X) * (1 + X) * (1 + X - X ^ 2) * (1 - X - X ^ 2) * (1 - 2 * X - X ^ 2 + X ^ 3)) =
      C (1:ℚ) * A + C (-2:ℚ) * (A * X^1) + C (-5:ℚ) * (A * X^2) + C (9:ℚ) * (A * X^3) + C (8:ℚ) * (A * X^4) + C (-12:ℚ) * (A * X^5) + C (-5:ℚ) * (A * X^6) + C (6:ℚ) * (A * X^7) + C (1:ℚ) * (A * X^8) + C (-1:ℚ) * (A * X^9) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

open PowerSeries in
theorem num_test :
    (X ^ 2 * (6 + 9 * X - 46 * X ^ 2 - 22 * X ^ 3 + 74 * X ^ 4 + 16 * X ^ 5 - 38 * X ^ 6 - 3 * X ^ 7 + 6 * X ^ 8) : PowerSeries ℚ) =
      C (6:ℚ) * X^2 + C (9:ℚ) * X^3 + C (-46:ℚ) * X^4 + C (-22:ℚ) * X^5 + C (74:ℚ) * X^6 + C (16:ℚ) * X^7 + C (-38:ℚ) * X^8 + C (-3:ℚ) * X^9 + C (6:ℚ) * X^10 := by
  simp only [map_neg, map_ofNat]
  ring

open PowerSeries in
theorem barker_gf :
    A * ((1 - X) * (1 + X) * (1 + X - X ^ 2) * (1 - X - X ^ 2) * (1 - 2 * X - X ^ 2 + X ^ 3)) =
      X ^ 2 * (6 + 9 * X - 46 * X ^ 2 - 22 * X ^ 3 + 74 * X ^ 4 + 16 * X ^ 5 - 38 * X ^ 6 - 3 * X ^ 7 + 6 * X ^ 8) := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := a_vals
  rw [gf_test, num_test]
  ext k
  simp only [A, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C_mul_X_pow]
  by_cases hk : k < 11
  · interval_cases k <;> simp [h2, h3, h4, h5, h6, h7, h8, h9, h10] <;> norm_num
  · push Not at hk
    have hr := congrArg (Int.cast : ℤ → ℚ) (barker_rec k (by omega))
    push_cast at hr
    simp only [coeff_C, (by omega : 1 ≤ k), (by omega : 2 ≤ k), (by omega : 3 ≤ k), (by omega : 4 ≤ k), (by omega : 5 ≤ k), (by omega : 6 ≤ k), (by omega : 7 ≤ k), (by omega : 8 ≤ k), (by omega : 9 ≤ k), (by omega : 2 ≤ k - 1), (by omega : 2 ≤ k - 2), (by omega : 2 ≤ k - 3), (by omega : 2 ≤ k - 4), (by omega : 2 ≤ k - 5), (by omega : 2 ≤ k - 6), (by omega : 2 ≤ k - 7), (by omega : 2 ≤ k - 8), (by omega : 2 ≤ k - 9), (by omega : ¬ k - 2 = 0), (by omega : ¬ k - 3 = 0), (by omega : ¬ k - 4 = 0), (by omega : ¬ k - 5 = 0), (by omega : ¬ k - 6 = 0), (by omega : ¬ k - 7 = 0), (by omega : ¬ k - 8 = 0), (by omega : ¬ k - 9 = 0), (by omega : ¬ k - 10 = 0), (by omega : 10 ≤ k), if_true, if_false]
    rw [if_neg (show ¬ (k - 2 = 0) by omega), if_neg (show ¬ (k - 3 = 0) by omega), if_neg (show ¬ (k - 4 = 0) by omega), if_neg (show ¬ (k - 5 = 0) by omega), if_neg (show ¬ (k - 6 = 0) by omega), if_neg (show ¬ (k - 7 = 0) by omega), if_neg (show ¬ (k - 8 = 0) by omega), if_neg (show ¬ (k - 9 = 0) by omega), if_neg (show ¬ (k - 10 = 0) by omega)]
    try rw [if_pos (show 10 ≤ k by omega)]
    linarith

end OMA.A020880Proof

open OMA.A020880Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a020880.main := ⟨barker_gf, barker_rec⟩
