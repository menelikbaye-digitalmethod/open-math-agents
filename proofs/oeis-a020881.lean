import OMAStatements.S_oeis_a020881
import Mathlib

/-!
# Proof of Barker's conjectures for OEIS A020881 (strong restricted edge-subgraphs of the Möbius ladder)

Credit: @kaceymon

Method: transfer matrix.
* Stage 1. An edge-subgraph H of M_n is the same as two bit-vectors on `ZMod (2n)`: e v (the cycle edge
  {v, v+1} is in H) and r v (the rung {v, v+n} is in H), with r (v+n) = r v. The degree of v is
  e (v-1) + e v + r v.
* Stage 2. Folding position k with k + n gives rung states x k = (r k, e k, e (k+n)) ∈ Bool³ for k < n,
  and the degree conditions become a cyclic chain condition between consecutive states, with the top
  and bottom edges swapped at the closure (the Möbius twist).
* Stage 3. Counting closed twisted chains is a trace of a power of the 8×8 transfer matrix M, and
  M · (M⁴ - 2M³ - 11M² - 4M + 4) = 0 (checked by `decide`), which gives the recurrence; the g.f.
  follows from the recurrence and a(2..5).
-/

namespace OMA.A020881Proof

open SimpleGraph OMA.S_oeis_a020881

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

/-- The vertex condition, written in terms of the bits. -/
def Cond {n : ℕ} (p : (ZMod (2*n) → Bool) × (ZMod (2*n) → Bool)) : Prop :=
  (∀ v, p.2 (v + n) = p.2 v) ∧
  ∀ v, 1 ≤ (p.1 (v-1)).toNat + (p.1 v).toNat + (p.2 v).toNat ∧
    (p.1 (v-1)).toNat + (p.1 v).toNat + (p.2 v).toNat ≤ 2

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

theorem a_eq_ncard {n : ℕ} (hn : 2 ≤ n) :
    a n = Set.ncard {p : (ZMod (2*n) → Bool) × (ZMod (2*n) → Bool) | Cond p} := by
  classical
  have hF := facts hn
  have himg : {H : SimpleGraph (ZMod (2*n)) | H ≤ moebius n ∧ ∀ v, 1 ≤ deg H v ∧ deg H v ≤ 2} =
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
      refine ⟨enc H, ⟨hs, fun v => ?_⟩, hgr⟩
      have := hd v
      rw [← hgr, deg_gr hF _ _ hs] at this
      exact this
    · rintro ⟨p, ⟨hs, hc⟩, rfl⟩
      refine ⟨gr_le hF _ _, fun v => ?_⟩
      rw [deg_gr hF _ _ hs]
      exact hc v
  unfold a
  rw [himg, Set.InjOn.ncard_image]
  rintro ⟨e, r⟩ ⟨hs, -⟩ ⟨e', r'⟩ ⟨hs', -⟩ h
  simp only at h hs hs'
  have h1 : ∀ v, e v = e' v := fun v => by
    rw [Bool.eq_iff_iff, ← gr_adj1 hF e r v, ← gr_adj1 hF e' r' v, h]
  have h2 : ∀ v, r v = r' v := fun v => by
    rw [Bool.eq_iff_iff, ← gr_adjn hF e r hs v, ← gr_adjn hF e' r' hs' v, h]
  simp only [Prod.mk.injEq]
  exact ⟨funext h1, funext h2⟩

/-! ## Stage 2: bits on `ZMod (2n)` ↔ rung states `Fin n → Bool × Bool × Bool` (rung, top edge, bottom edge) -/

abbrev S8 := Bool × Bool × Bool

/-- Compatibility of consecutive rung states: the previous state's right edges `y.2.1, y.2.2` meet the
current rung `z.1` and right edges `z.2.1, z.2.2` at the current top and bottom vertices. -/
def R (y z : S8) : Prop :=
  1 ≤ y.2.1.toNat + z.1.toNat + z.2.1.toNat ∧ y.2.1.toNat + z.1.toNat + z.2.1.toNat ≤ 2 ∧
  1 ≤ y.2.2.toNat + z.1.toNat + z.2.2.toNat ∧ y.2.2.toNat + z.1.toNat + z.2.2.toNat ≤ 2

instance : DecidableRel R := fun _ _ => by unfold R; infer_instance

/-- The Möbius twist: top and bottom edges swap at the closure. -/
def sw (y : S8) : S8 := (y.1, y.2.2, y.2.1)

def ChainTwist {m : ℕ} (x : Fin (m+1) → S8) : Prop :=
  (∀ i : Fin m, R (x i.castSucc) (x i.succ)) ∧ R (sw (x (Fin.last m))) (x 0)

def Psi {m : ℕ} (p : (ZMod (2*(m+1)) → Bool) × (ZMod (2*(m+1)) → Bool)) : Fin (m+1) → S8 :=
  fun k => (p.2 ((k:ℕ) : ZMod (2*(m+1))), p.1 ((k:ℕ) : ZMod (2*(m+1))),
    p.1 (((k:ℕ) : ZMod (2*(m+1))) + ((m+1 : ℕ) : ZMod (2*(m+1)))))

def idx {m : ℕ} (j : ℕ) : Fin (m+1) := ⟨j % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def Phi {m : ℕ} (x : Fin (m+1) → S8) : (ZMod (2*(m+1)) → Bool) × (ZMod (2*(m+1)) → Bool) :=
  (fun v => if v.val < m+1 then (x (idx v.val)).2.1 else (x (idx v.val)).2.2,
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
    (∀ v, 1 ≤ (e (v-1)).toNat + (e v).toNat + (r v).toNat ∧
      (e (v-1)).toNat + (e v).toNat + (r v).toNat ≤ 2) ↔ ChainTwist (Psi (e, r)) := by
  set Nc : ZMod (2*(m+1)) := ((m+1 : ℕ) : ZMod (2*(m+1))) with hNc
  have key : (∀ v, 1 ≤ (e (v-1)).toNat + (e v).toNat + (r v).toNat ∧
      (e (v-1)).toNat + (e v).toNat + (r v).toNat ≤ 2) ↔
      ∀ k : Fin (m+1),
        (1 ≤ (e ((k:ℕ) - 1)).toNat + (e (k:ℕ)).toNat + (r (k:ℕ)).toNat ∧
          (e ((k:ℕ) - 1)).toNat + (e (k:ℕ)).toNat + (r (k:ℕ)).toNat ≤ 2) ∧
        (1 ≤ (e ((k:ℕ) + Nc - 1)).toNat + (e ((k:ℕ) + Nc)).toNat + (r ((k:ℕ) + Nc)).toNat ∧
          (e ((k:ℕ) + Nc - 1)).toNat + (e ((k:ℕ) + Nc)).toNat + (r ((k:ℕ) + Nc)).toNat ≤ 2) := by
    constructor
    · intro h k; exact ⟨h _, h _⟩
    · intro h v
      obtain ⟨k, rfl | rfl⟩ := cover v
      exacts [(h k).1, (h k).2]
  rw [key, Fin.forall_fin_succ, and_comm]
  unfold ChainTwist R sw Psi
  simp only [← hNc]
  simp only [hs, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last]
  have h2 : ((2*(m+1) : ℕ) : ZMod (2*(m+1))) = 0 := ZMod.natCast_self _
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
  simp only [e0, e0', e1, e1', e00, eN, hs]
  apply and_congr
  · apply forall_congr'; intro i
    constructor <;> intro h <;> omega
  · constructor <;> intro h <;> omega

theorem psi_phi {m : ℕ} (x : Fin (m+1) → S8) : Psi (Phi x) = x := by
  funext k
  have hk : (((k:ℕ) : ZMod (2*(m+1)))).val = k := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hk2 : (((k:ℕ) : ZMod (2*(m+1))) + ((m+1:ℕ) : ZMod (2*(m+1)))).val = k + (m+1) := by
    rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have i1 : (idx (k:ℕ) : Fin (m+1)) = k := Fin.ext (Nat.mod_eq_of_lt k.2)
  have i2 : (idx ((k:ℕ) + (m+1)) : Fin (m+1)) = k := Fin.ext (by
    simp only [idx, Nat.add_mod_right, Nat.mod_eq_of_lt k.2])
  simp only [Psi, Phi, hk, hk2, i1, i2, if_pos k.2, if_neg (show ¬ (k:ℕ) + (m+1) < m+1 by omega)]

theorem phi_symm {m : ℕ} (x : Fin (m+1) → S8) (v : ZMod (2*(m+1))) :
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
      Set.ncard {x : Fin (m+1) → S8 | ChainTwist x} := by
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
      exacts [(hk k).2.1, (hk k).2.2]
    · funext v
      obtain ⟨k, rfl | rfl⟩ := cover v
      · exact (hk k).1
      · rw [hs, hs']; exact (hk k).1
  · intro x hx
    refine ⟨Phi x, ⟨phi_symm x, ?_⟩, psi_phi x⟩
    have := (cond_iff (Phi x).1 (Phi x).2 (phi_symm x)).2
    rw [Prod.mk.eta, psi_phi] at this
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

/-! ## Stage 3: transfer matrix -/

def Mf (y z : S8) : ℤ := if R y z then 1 else 0

def trM (A : Matrix S8 S8 ℤ) : ℤ := ∑ a, ∑ b, A a b * Mf (sw b) a

def tr (k : ℕ) : ℤ := trM (Matrix.of Mf ^ k)

theorem card_chain (m : ℕ) :
    (Set.ncard {x : Fin (m+1) → S8 | ChainTwist x} : ℤ) = tr m := by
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

set_option maxRecDepth 100000 in
theorem cayley : (Matrix.of Mf) ^ 5 =
    2 • (Matrix.of Mf) ^ 4 + 11 • (Matrix.of Mf) ^ 3 + 4 • (Matrix.of Mf) ^ 2 - 4 • (Matrix.of Mf) := by
  decide

set_option maxRecDepth 100000 in
theorem tr_vals : tr 1 = 18 ∧ tr 2 = 102 ∧ tr 3 = 418 ∧ tr 4 = 2006 := by decide

theorem trM_add (A B : Matrix S8 S8 ℤ) : trM (A + B) = trM A + trM B := by
  simp [trM, add_mul, Finset.sum_add_distrib]

theorem trM_sub (A B : Matrix S8 S8 ℤ) : trM (A - B) = trM A - trM B := by
  simp [trM, sub_mul, Finset.sum_sub_distrib]

theorem trM_smul (c : ℕ) (A : Matrix S8 S8 ℤ) : trM (c • A) = c * trM A := by
  simp [trM, Finset.mul_sum, mul_assoc]

theorem tr_rec (j : ℕ) :
    tr (j + 5) = 2 * tr (j + 4) + 11 * tr (j + 3) + 4 * tr (j + 2) - 4 * tr (j + 1) := by
  unfold tr
  have : (Matrix.of Mf) ^ (j + 5) = 2 • (Matrix.of Mf) ^ (j + 4) + 11 • (Matrix.of Mf) ^ (j + 3) +
      4 • (Matrix.of Mf) ^ (j + 2) - 4 • (Matrix.of Mf) ^ (j + 1) := by
    rw [pow_add _ j 5, cayley, pow_add _ j 4, pow_add _ j 3, pow_add _ j 2, pow_add _ j 1]
    simp only [mul_sub, mul_add, mul_smul_comm, pow_one]
  rw [this, trM_sub, trM_add, trM_add, trM_smul, trM_smul, trM_smul, trM_smul]
  push_cast; ring

theorem a_eq_tr (m : ℕ) (hm : 1 ≤ m) : (a (m+1) : ℤ) = tr m := by
  rw [a_eq_ncard (by omega), ncard_cond m, card_chain m]

/-! ## Barker's conjectures -/

theorem barker_rec : ∀ n : ℕ, 5 < n →
    (a n : ℤ) = 2 * a (n - 1) + 11 * a (n - 2) + 4 * a (n - 3) - 4 * a (n - 4) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 6 := ⟨n - 6, by omega⟩
  rw [show j + 6 - 1 = (j + 4) + 1 by omega, show j + 6 - 2 = (j + 3) + 1 by omega,
    show j + 6 - 3 = (j + 2) + 1 by omega, show j + 6 - 4 = (j + 1) + 1 by omega,
    show j + 6 = (j + 5) + 1 by omega]
  rw [a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega), a_eq_tr _ (by omega),
    a_eq_tr _ (by omega), tr_rec]

theorem a_vals : a 2 = 18 ∧ a 3 = 102 ∧ a 4 = 418 ∧ a 5 = 2006 := by
  obtain ⟨h1, h2, h3, h4⟩ := tr_vals
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := a_eq_tr 1 le_rfl; rw [h1] at this; exact_mod_cast this
  · have := a_eq_tr 2 (by norm_num); rw [h2] at this; exact_mod_cast this
  · have := a_eq_tr 3 (by norm_num); rw [h3] at this; exact_mod_cast this
  · have := a_eq_tr 4 (by norm_num); rw [h4] at this; exact_mod_cast this

open PowerSeries in
theorem gf_test (A : PowerSeries ℚ) :
    A * ((1 + X) * (1 + 2 * X) * (1 - 5 * X + 2 * X ^ 2)) =
      C (1:ℚ) * A + C (-2:ℚ) * (A * X^1) + C (-11:ℚ) * (A * X^2) + C (-4:ℚ) * (A * X^3)
      + C (4:ℚ) * (A * X^4) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

open PowerSeries in
theorem num_test :
    (2 * X ^ 2 * (9 + 33 * X + 8 * X ^ 2 - 12 * X ^ 3) : PowerSeries ℚ) =
      C (18:ℚ) * X^2 + C (66:ℚ) * X^3 + C (16:ℚ) * X^4 + C (-24:ℚ) * X^5 := by
  simp only [map_neg, map_ofNat]
  ring

open PowerSeries in
theorem barker_gf :
    A * ((1 + X) * (1 + 2 * X) * (1 - 5 * X + 2 * X ^ 2)) =
      2 * X ^ 2 * (9 + 33 * X + 8 * X ^ 2 - 12 * X ^ 3) := by
  obtain ⟨h2, h3, h4, h5⟩ := a_vals
  rw [gf_test, num_test]
  ext k
  simp only [A, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C_mul_X_pow]
  by_cases hk : k < 6
  · interval_cases k <;> simp [h2, h3, h4, h5] <;> norm_num
  · push Not at hk
    have hr := congrArg (Int.cast : ℤ → ℚ) (barker_rec k (by omega))
    push_cast at hr
    simp only [coeff_C, (by omega : 1 ≤ k), (by omega : 2 ≤ k), (by omega : 3 ≤ k), (by omega : 4 ≤ k),
      (by omega : 2 ≤ k - 1), (by omega : 2 ≤ k - 2), (by omega : 2 ≤ k - 3), (by omega : 2 ≤ k - 4),
      (by omega : ¬ k = 2), (by omega : ¬ k = 3), (by omega : ¬ k = 4), (by omega : ¬ k = 5),
      if_true, if_false]
    split_ifs <;> first | omega | linarith

end OMA.A020881Proof

open OMA.A020881Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a020881.main := ⟨barker_gf, barker_rec⟩
