import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3

namespace OMA.S101twelve

open EuclideanGeometry

/-- Two distinct points of the line through `a ≠ b` span that line. -/
theorem span_pair_eq {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

open scoped Classical in
/-- Every line with exactly four points of `S` is spanned by at least twelve ordered pairs. -/
theorem fibre_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 ≤ (S.offDiag.filter (fun v => line[ℝ, v.1, v.2] = L)).card := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hcard⟩ := hL
  have hPc : (S.filter (fun p => p ∈ line[ℝ, a, b])).card = 4 := by
    rw [← hcard, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [and_comm]
  have hsub : (S.filter (fun p => p ∈ line[ℝ, a, b])).offDiag ⊆
      S.offDiag.filter (fun v => line[ℝ, v.1, v.2] = line[ℝ, a, b]) := by
    intro v hv
    rw [Finset.mem_offDiag] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    rw [Finset.mem_filter] at h1 h2
    rw [Finset.mem_filter, Finset.mem_offDiag]
    exact ⟨⟨h1.1, h2.1, h3⟩, span_pair_eq hab h3 h1.2 h2.2⟩
  calc 12 = (S.filter (fun p => p ∈ line[ℝ, a, b])).offDiag.card := by
        rw [Finset.offDiag_card, hPc]
    _ ≤ _ := Finset.card_le_card hsub

end OMA.S101twelve

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R3.H3 := by
  intro S _ A hA
  have h1 : ∑ _L ∈ A, 12 ≤
      ∑ L ∈ A, (S.offDiag.filter (fun v => line[ℝ, v.1, v.2] = L)).card :=
    Finset.sum_le_sum (fun L hL => OMA.S101twelve.fibre_card (hA L hL))
  have h2 : ∑ L ∈ A, (S.offDiag.filter (fun v => line[ℝ, v.1, v.2] = L)).card ≤
      S.offDiag.card :=
    (Finset.sum_card_fiberwise_eq_card_filter S.offDiag A
      (fun v : ℝ² × ℝ² => line[ℝ, v.1, v.2])).trans_le (Finset.card_filter_le _ _)
  have h3 : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  rw [Finset.sum_const, smul_eq_mul] at h1
  rw [← h3]
  linarith
