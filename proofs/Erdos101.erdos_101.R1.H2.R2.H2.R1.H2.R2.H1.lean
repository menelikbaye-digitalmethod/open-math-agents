import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2
import Mathlib

open EuclideanGeometry

namespace OMA.Fable

theorem four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidablePred fun p : ℝ² => p ∈ L]
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem line_thru {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [hcol.affineSpan_eq_of_ne (by simp) (by simp) hne,
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hab]

theorem pairs {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  classical
  let T : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun q => q ∈ L)).offDiag
  have hT : ∀ L ∈ A, (T L).card = 12 := by
    intro L hL
    simp only [T]
    rw [Finset.offDiag_card, four_pts (hA L hL)]
  have hdisj : ∀ L ∈ A, ∀ L' ∈ A, L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    exact hne ((line_thru (hA L hL) h1.1.2 h1.2.1.2 h1.2.2).symm.trans
      (line_thru (hA L' hL') h2.1.2 h2.2.1.2 h2.2.2))
  have hsub : A.biUnion T ⊆ S.offDiag := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨L, _, hx⟩ := hx
    simp only [T, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at hcard
  rw [Nat.mul_comm]
  exact hcard

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2.H1 := by
  intro S A hA
  exact OMA.Fable.pairs hA
