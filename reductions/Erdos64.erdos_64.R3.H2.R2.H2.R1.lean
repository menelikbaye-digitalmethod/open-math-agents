import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2
import Mathlib

/-!
# Odd order with one degree-2 vertex

The marked vertex has degree 2. If every other degree is 3, the handshaking
lemma makes the number of vertices odd. If some other degree is at least 4,
that case stays open. A cycle of length `2 ^ k` stays open on both sides.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: 7c4fdeee-03e3-465e-be34-fa744e3f2b42
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1

open SimpleGraph Finset

/-- Every other degree is 3, so the order is odd. The power-of-two cycle stays open. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∀ x, x ≠ r → G.degree x = 3) →
    Odd (Fintype.card V) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Some vertex other than the marked one has degree at least 4. The cycle stays open. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ x, G.Adj r x → G.degree x = 3) →
    (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∃ x, x ≠ r ∧ 4 ≤ G.degree x) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma odd_card {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V)
    (h2 : G.degree r = 2) (hrest : ∀ x, x ≠ r → G.degree x = 3) : Odd (Fintype.card V) := by
  classical
  letI : DecidableEq V := Classical.decEq V
  have hsplit := add_sum_erase univ (fun v => G.degree v) (mem_univ r)
  have htail : ∑ v ∈ univ.erase r, G.degree v = (Fintype.card V - 1) * 3 := by
    rw [sum_congr rfl (fun v hv => hrest v (mem_erase.mp hv).1)]
    rw [sum_const, card_erase_of_mem (mem_univ r), card_univ, smul_eq_mul]
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← hsplit, h2, htail] at hsum
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hmod : Fintype.card V % 2 = 1 := by omega
  exact Nat.odd_iff.mpr hmod

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2.H2 := by
  intro hCub hHigh V G _ _ r h2 hmin hcut hedge hnbr htouch
  by_cases h3 : ∀ x, x ≠ r → G.degree x = 3
  · exact hCub V G r h2 hmin hcut hedge hnbr htouch h3 (odd_card G r h2 h3)
  · have hex : ∃ x, x ≠ r ∧ 4 ≤ G.degree x := by
      by_contra hnone
      apply h3
      intro x hx
      have hge : 3 ≤ G.degree x := hmin x hx
      have hlt : ¬ 4 ≤ G.degree x := fun h => hnone ⟨x, hx, h⟩
      omega
    exact hHigh V G r h2 hmin hcut hedge hnbr htouch hex

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H2_R1
