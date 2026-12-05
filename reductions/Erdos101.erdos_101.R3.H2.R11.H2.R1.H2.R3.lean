import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1

/-!
# Two-round generation from fewer anchors

Starting with a quadratically dense family of four-point lines generated in
one round from O(n^(1/2)) anchors, retain half the lines with every incident
point generated in two rounds from O(n^(3/8)) of the original anchors.

Each pencil line uses at most eight witness anchors. Two candidates which share
five anchors have an endpoint on a secant through a prescribed anchor pair,
giving at most 256 such neighbors per candidate. A second-moment bound at
sampling rate proportional to n^(-1/8) recovers two distinct lines through
most high-degree points. The
remaining sparsity question keeps the original disjoint-witness and anchor
degree conditions and adds the smaller generating set.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- Two rounds of intersection recover a quadratic family from a small seed. -/
def H1 : Prop :=
  let close (S : Set ℝ²) : Set ℝ² := {p | p ∈ S ∨
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a ≠ b ∧ c ≠ d ∧
    line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]}
  ∀ s C : ℕ, 0 < s → ∃ N E : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B.card^2 ≤ C*T.card → (T : Set ℝ²) ⊆ close B →
    ∀ F : Finset (AffineSubspace ℝ ℝ²), (∀ L∈F, L∈linesWithPointsFor 4 (T : Set ℝ²)) →
    T.card^2 ≤ s*F.card →
    ∃ A ⊆ B, A.card^8 ≤ E*T.card^3 ∧ ∃ G ⊆ F, F.card ≤ 2*G.card ∧
      ∀ L∈G, ∀ p∈T, p∈L → p∈close (close A)

/-- Sparsity when all four points on every counted line have a common small
two-round generating set. -/
def H2 : Prop :=
  let close (S : Set ℝ²) : Set ℝ² := {p | p ∈ S ∨
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a ≠ b ∧ c ≠ d ∧
    line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]}
  ∀ s C q E : ℕ, 0 < s → ∃ N : ℕ, ∀ (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)), N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card^2 ≤ C*T.card →
    (∀ p ∈ T \ B, W p ⊆ B ∧ (W p).card ≤ 4 ∧
      ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ a ∈ B, B.card ≤ q*((T \ B).filter
      (fun p => ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ,a,b])).card) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ p ∈ B, p ∉ L) ∧ ((T.filter (fun p => p ∈ L)) : Set ℝ²).PairwiseDisjoint W) →
    (∃ A ⊆ B, A.card^8 ≤ E*T.card^3 ∧ ∀ L∈F, ∀ p∈T, p∈L → p∈close (close A)) →
    s*F.card < T.card^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1.H2 := by
  intro shrink sparse s C q hs
  obtain ⟨N,E,take⟩ := shrink s C hs
  obtain ⟨M,bound⟩ := sparse (2*s) C q E (by positivity)
  refine ⟨max N M,?_⟩
  intro T B W F size cap sub cheap gen load rich
  by_contra! dense
  obtain ⟨A,hA,cost,G,hG,count,recover⟩ := take T B ((le_max_left ..).trans size)
    cap cheap (by
      intro p hp
      by_cases h : p∈B
      · exact Or.inl h
      · obtain ⟨hW,_,a,ha,b,hb,c,hc,d,hd,hh⟩ := gen p (mem_sdiff.mpr ⟨hp,h⟩)
        exact Or.inr ⟨a,hW ha,b,hW hb,c,hW hc,d,hW hd,hh⟩) F
    (fun L hL => (rich L hL).1) dense
  have hh := bound T B W G ((le_max_right ..).trans size) cap sub cheap gen load
    (fun L hL => rich L (hG hL)) ⟨A,hA,cost,recover⟩
  have h := Nat.mul_le_mul_left s count
  nlinarith only [dense,hh,h]

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R3
