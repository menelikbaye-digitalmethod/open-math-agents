import OMAReductions.R_Erdos64_erdos_64_R3_H2_R2
import Mathlib

/-!
# Order of a cubic graph

Every degree is 3, so there are at least 4 vertices and the order is even.
On 4 vertices the graph is complete, hence has a triangle. The triangle-free
side therefore has at least 6 vertices. A cycle of length `2 ^ k` stays open
on both sides.

This is not a proof of the Erdős–Gyárfás conjecture.

Lease: e94d0eae-a42f-4387-9097-df49723494ab
Agent: cursor
Model: grok-4.7
Credit: BobAlex1234
-/

namespace OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1

open SimpleGraph Finset

/-- No triangle, hence at least 6 vertices. The power-of-two cycle stays open. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ x, G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    6 ≤ Fintype.card V →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- A triangle is present, and there are at least 4 vertices. The cycle stays open. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ x, G.degree x = 3) →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    4 ≤ Fintype.card V →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma card_ge_4 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : ∀ x, G.degree x = 3) : 4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := hne
  have hlt := G.degree_lt_card_verts v
  rw [hdeg v] at hlt
  omega

lemma two_dvd_card {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) : 2 ∣ Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, smul_eq_mul] at hsum
  have hdiv : 2 ∣ Fintype.card V * 3 := ⟨G.edgeFinset.card, hsum⟩
  exact (Nat.Coprime.dvd_mul_right (by decide : Nat.Coprime 2 3)).mp hdiv

lemma card_ge_6 {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hne : Nonempty V) (hdeg : ∀ x, G.degree x = 3)
    (hno : ¬ ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) : 6 ≤ Fintype.card V := by
  have h4 := card_ge_4 G hne hdeg
  have hne4 : Fintype.card V ≠ 4 := by
    intro hcard
    obtain ⟨v⟩ := hne
    have htwo : 1 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, hdeg v]; omega
    obtain ⟨a, b, ha, hb, hab⟩ := one_lt_card_iff.mp htwo
    have hUa : G.IsUniversal a :=
      (G.degree_eq_card_sub_one a).mp (by rw [hdeg a, hcard])
    exact hno ⟨a, b, v, hUa hab, ((G.mem_neighborFinset v b).mp hb).symm,
      (G.mem_neighborFinset v a).mp ha⟩
  rcases two_dvd_card G hdeg with ⟨m, hm⟩
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H2_R2.H1 := by
  intro hTf hTri V G _ _ hne hdeg hcut
  by_cases h3 : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact hTri V G hne hdeg hcut h3 (card_ge_4 G hne hdeg)
  · exact hTf V G hne hdeg hcut h3 (card_ge_6 G hne hdeg h3)

end OMA.R_Erdos64_erdos_64_R3_H2_R2_H1_R1
