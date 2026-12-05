import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2
import Mathlib

namespace OMA.Rot
open Finset

theorem count_arc (p : ℕ) [NeZero p] (c : ZMod p) (W : ℕ) (hW : W ≤ p) :
    ((univ : Finset (ZMod p)).filter (fun θ => (c + θ).val < W)).card = W := by
  classical
  refine Eq.trans ?_ (card_range W)
  refine card_nbij' (fun θ => (c + θ).val) (fun k => ((k : ℕ) : ZMod p) - c) ?_ ?_ ?_ ?_
  · intro θ hθ
    exact mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hθ)).2)
  · intro k hk
    have hk' := mem_range.mp (mem_coe.mp hk)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
    rw [add_sub_cancel, ZMod.val_cast_of_lt (by omega)]
    exact hk'
  · intro θ _
    simp only
    rw [ZMod.natCast_zmod_val]
    ring
  · intro k hk
    have hk' := mem_range.mp (mem_coe.mp hk)
    simp only
    rw [add_sub_cancel, ZMod.val_cast_of_lt (by omega)]

/-- the three positions cannot all be in their arcs -/
theorem no_three (p : ℕ) [NeZero p] (P s : ZMod p) (w0 w1 w2 : ℕ)
    (h0 : 2 * w0 ≤ p + 1) (h1 : 2 * w1 ≤ p + 1) (h2 : 2 * w2 ≤ p + 1)
    (hw0 : w0 ≤ 2 * (-s).val) (hw2 : w2 ≤ 2 * s.val)
    (y0 : P.val < w0) (y1 : (P + s).val < w1) (y2 : (P + s + s).val < w2) : False := by
  have hp : 0 < p := NeZero.pos p
  by_cases hs : s = 0
  · rw [hs, neg_zero, ZMod.val_zero] at hw0
    omega
  have hσ := ZMod.val_lt s
  have hσpos : 0 < s.val := ZMod.val_pos.mpr hs
  have hneg : (-s).val = p - s.val := by rw [ZMod.neg_val, if_neg hs]
  rw [hneg] at hw0
  have hP := ZMod.val_lt P
  have e1 : (P + s).val = (P.val + s.val) % p := ZMod.val_add P s
  have e2 : (P + s + s).val = ((P + s).val + s.val) % p := ZMod.val_add (P + s) s
  by_cases c1 : P.val + s.val < p
  · rw [Nat.mod_eq_of_lt c1] at e1
    have c2 : (P + s).val + s.val < p := by omega
    rw [Nat.mod_eq_of_lt c2] at e2
    omega
  · push_neg at c1
    have e1' : (P.val + s.val) % p = P.val + s.val - p := by
      rw [Nat.mod_eq_sub_mod c1, Nat.mod_eq_of_lt (by omega)]
    rw [e1'] at e1
    by_cases c2 : (P + s).val + s.val < p
    · rw [Nat.mod_eq_of_lt c2] at e2
      omega
    · push_neg at c2
      have e2' : ((P + s).val + s.val) % p = (P + s).val + s.val - p := by
        rw [Nat.mod_eq_sub_mod c2, Nat.mod_eq_of_lt (by omega)]
      rw [e2'] at e2
      omega

end OMA.Rot

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  intro p m hp u A w hw hAP
  have : NeZero p := ⟨by omega⟩
  set Cθ : ZMod p → Finset ℕ := fun θ => A.filter (fun x => (u * (x : ZMod p) + θ).val < w x) with hC
  have hsum : ∑ θ : ZMod p, (Cθ θ).card = ∑ x ∈ A, w x := by
    simp only [hC, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    rw [← card_filter]
    exact OMA.Rot.count_arc p _ (w x) (by have := hw x hx; omega)
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ (univ : Finset (ZMod p)), ∑ x ∈ A, w x ≤ p * (Cθ θ).card := by
    by_contra hcon
    push_neg at hcon
    have h1 : ∑ θ : ZMod p, p * (Cθ θ).card < ∑ _θ : ZMod p, ∑ x ∈ A, w x :=
      sum_lt_sum_of_nonempty ⟨0, mem_univ _⟩ (fun θ hθ => hcon θ hθ)
    rw [sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum, hsum] at h1
    exact lt_irrefl _ h1
  refine ⟨Cθ θ, filter_subset _ _, ?_, hθ⟩
  intro a t ht hmt ha hat ha2t
  obtain ⟨haA, y0⟩ := mem_filter.mp ha
  obtain ⟨hatA, y1⟩ := mem_filter.mp hat
  obtain ⟨ha2A, y2⟩ := mem_filter.mp ha2t
  obtain ⟨hw0, hw2⟩ := hAP a t ht hmt haA hatA ha2A
  refine OMA.Rot.no_three p (u * (a : ZMod p) + θ) (u * (t : ZMod p)) (w a) (w (a + t)) (w (a + 2 * t))
    (hw a haA) (hw _ hatA) (hw _ ha2A) hw0 hw2 y0 ?_ ?_
  · have e : u * (a : ZMod p) + θ + u * (t : ZMod p) = u * ((a + t : ℕ) : ZMod p) + θ := by
      push_cast; ring
    rw [e]; exact y1
  · have e : u * (a : ZMod p) + θ + u * (t : ZMod p) + u * (t : ZMod p) =
        u * ((a + 2 * t : ℕ) : ZMod p) + θ := by
      push_cast; ring
    rw [e]; exact y2
