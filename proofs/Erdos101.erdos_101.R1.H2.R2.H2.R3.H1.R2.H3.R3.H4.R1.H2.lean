import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R3_H4_R1

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R3.H4.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R3.H1.R2.H3.R3.H4.R1
-- Credit: @mburv
-- Proof: each four-point line carries 12 ordered pairs of distinct points of S, two distinct
-- points span a unique line, so these pair sets are disjoint inside S.offDiag.

open EuclideanGeometry

namespace Erdos101PairCount

theorem line_eq_of_two {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    {a b p q : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hL : affineSpan ℝ {a, b} = L)
    (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) : L = affineSpan ℝ {p, q} := by
  symm
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
  · apply Submodule.eq_of_le_of_finrank_eq
    · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
    · rw [← hL, direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
        finrank_span_singleton (vsub_ne_zero.mpr hpq),
        finrank_span_singleton (vsub_ne_zero.mpr hab)]
  · exact (affineSpan_nonempty ℝ).mpr (Set.insert_nonempty _ _)
  · exact affineSpan_pair_le_of_mem_of_mem hp hq

end Erdos101PairCount

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R2_H3_R3_H4_R1.H2 := by
  intro S A hA
  classical
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) →
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    fun L => (S.filter (fun x => x ∈ L)).offDiag
  have hmem : ∀ L ∈ A, (∃ a ∈ (S : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ b ∈ (S : Set (EuclideanSpace ℝ (Fin 2))), a ≠ b ∧ affineSpan ℝ {a, b} = L) ∧
      ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))).ncard = 4 := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, h⟩, hk⟩ := hA L hL
    exact ⟨⟨a, ha, b, hb, hab, h⟩, hk⟩
  have hcard : ∀ L ∈ A, (P L).card = 12 := by
    intro L hL
    have hk := (hmem L hL).2
    have hset : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (S : Set (EuclideanSpace ℝ (Fin 2)))) =
        ((S.filter (fun x => x ∈ L) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp [and_comm]
    rw [hset, Set.ncard_coe_finset] at hk
    simp only [P, Finset.offDiag_card, hk]
  have hdisj : (A : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))).PairwiseDisjoint P := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    obtain ⟨⟨a, -, b, -, hab, hLab⟩, -⟩ := hmem L hL
    obtain ⟨⟨a', -, b', -, hab', hLab'⟩, -⟩ := hmem L' hL'
    apply hne
    rw [Erdos101PairCount.line_eq_of_two hab hLab h1.2.2 h1.1.2 h1.2.1.2,
      Erdos101PairCount.line_eq_of_two hab' hLab' h2.2.2 h2.1.2 h2.2.1.2]
  have hsub : A.biUnion P ⊆ S.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, P, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨L, _, h⟩ := hx
    exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hle
  omega
