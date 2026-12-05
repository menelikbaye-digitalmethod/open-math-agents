import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3
import Mathlib

namespace E101P53960H2
open EuclideanGeometry Finset
open scoped Classical

lemma isLine_pair {a b : ℝ²} (hab : a ≠ b) : IsLine (line[ℝ, a, b]) := by
  unfold IsLine
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr hab)

lemma line_pair_eq {a b : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : IsLine L) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact (isLine_pair hab).trans hL.symm

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma isLine_of_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : IsLine L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  exact isLine_pair hab

lemma h2_sol : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3.H2 := by
  classical
  intro _ _ _
  refine ⟨0, 1, by positivity, 1, ?_⟩
  intro S _ _ T₀ _ _ hultra _ hinj hel
  exfalso
  let lineOf : (↥S × ↥S × ↥S) → AffineSubspace ℝ ℝ² :=
    fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]
  let A : Finset (AffineSubspace ℝ ℝ²) := T₀.image lineOf
  have hAcard : A.card = T₀.card := card_image_of_injOn hinj
  have hAmem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hL
    obtain ⟨e, he, rfl⟩ := mem_image.mp hL
    exact (hel e he).2.2.2
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hpairs_card : ∀ L ∈ A, (pairsOf L).card = 12 := by
    intro L hL
    dsimp only [pairsOf]
    rw [offDiag_card, four_points (hAmem L hL)]
  have hpairs_sub : A.biUnion pairsOf ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hmem⟩ := mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hmem
    exact mem_offDiag.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hq).1, hne⟩
  have hpairs_disj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L₁ hL₁ L₂ hL₂ hne
    change Disjoint (pairsOf L₁) (pairsOf L₂)
    rw [Finset.disjoint_left]
    intro pq hpq₁ hpq₂
    obtain ⟨hp₁, hq₁, hpq_ne⟩ := mem_offDiag.mp hpq₁
    obtain ⟨hp₂, hq₂, _⟩ := mem_offDiag.mp hpq₂
    have h1 : line[ℝ, pq.1, pq.2] = L₁ :=
      line_pair_eq (isLine_of_four (hAmem L₁ hL₁))
        (mem_filter.mp hp₁).2 (mem_filter.mp hq₁).2 hpq_ne
    have h2 : line[ℝ, pq.1, pq.2] = L₂ :=
      line_pair_eq (isLine_of_four (hAmem L₂ hL₂))
        (mem_filter.mp hp₂).2 (mem_filter.mp hq₂).2 hpq_ne
    exact hne (h1.symm.trans h2)
  have h12 : 12 * T₀.card ≤ S.card ^ 2 := by
    calc 12 * T₀.card
        = 12 * A.card := by rw [hAcard]
      _ = ∑ _L ∈ A, 12 := by simp [mul_comm]
      _ = ∑ L ∈ A, (pairsOf L).card := sum_congr rfl fun L hL => (hpairs_card L hL).symm
      _ = (A.biUnion pairsOf).card := (card_biUnion hpairs_disj).symm
      _ ≤ S.offDiag.card := card_le_card hpairs_sub
      _ = S.card * S.card - S.card := S.offDiag_card
      _ ≤ S.card * S.card := Nat.sub_le _ _
      _ = S.card ^ 2 := (sq S.card).symm
  omega

end E101P53960H2

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R3.H2 :=
  E101P53960H2.h2_sol
