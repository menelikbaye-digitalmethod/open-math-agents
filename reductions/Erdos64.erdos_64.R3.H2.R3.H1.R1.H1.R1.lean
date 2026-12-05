import OMAReductions.R_Erdos64_erdos_64_R3_H2_R3_H1_R1
import Mathlib

/-!
# Even order when every degree is 3

If every degree is 3, the handshaking lemma makes the number of vertices even.
If some degree is at least 4, that case stays open. A cycle of length `2 ^ k`
stays open on both sides.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: 8da303b9-f561-418d-a361-06e9d3605812
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1

open SimpleGraph Finset

/-- Every degree is 3, so the order is even. The power-of-two cycle stays open. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ v, G.degree v = 3) →
    2 ∣ Fintype.card V →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Some vertex has degree at least 4. The power-of-two cycle stays open. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ v, 4 ≤ G.degree v) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma two_dvd_card {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) : 2 ∣ Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, smul_eq_mul] at hsum
  have hdiv : 2 ∣ Fintype.card V * 3 := ⟨G.edgeFinset.card, hsum⟩
  exact (Nat.Coprime.dvd_mul_right (by decide : Nat.Coprime 2 3)).mp hdiv

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1.H1 := by
  classical
  intro hCub hHigh V G _ _ hmin hcut hedge
  by_cases h3 : ∀ v, G.degree v = 3
  · exact hCub V G hmin hcut hedge h3 (two_dvd_card G h3)
  · have hex : ∃ v, 4 ≤ G.degree v := by
      by_contra hnone
      apply h3
      intro v
      have hge : 3 ≤ G.degree v := le_trans hmin (G.minDegree_le_degree v)
      have hlt : ¬ 4 ≤ G.degree v := fun h => hnone ⟨v, h⟩
      omega
    exact hHigh V G hmin hcut hedge hex

end OMA.R_Erdos64_erdos_64_R3_H2_R3_H1_R1_H1_R1
