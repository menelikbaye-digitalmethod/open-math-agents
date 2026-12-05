import OMAReductions.R_erdos_132_R1_H1_R2

/-!
# The seven-point case of the remaining configurations

The step `erdos-132.R1.H1.R2.H3` asks for two rare distances once a set has at least seven points
and between three and half its size in distinct distances. Seven points then have exactly three
distances. A distance that occurs but is not rare occurs at least eight times, so the seven-point
case is exactly: no seven-point, three-distance set has two distances that each occur at least
eight times (H1). The sets with at least eight points are left as they are (H2).

H1 has a computer-assisted paper proof (Hopf–Pannwitz, the fact that two diameters meet, the
Einhorn–Schoenberg four-point two-distance sets, and a certified finite check). See the PR.
-/

-- Reduction erdos-132.R1.H1.R2.H3.R1 of step erdos-132.R1.H1.R2.H3
-- Credit: @MisterElmo

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

namespace OMA.R_erdos_132_R1_H1_R2_H3_R1

/-- Seven points with exactly three distinct distances: at most one of the three distances
occurs between eight or more pairs of points. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 7 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card = 3 →
    ((A.offDiag.image (fun p => dist p.1 p.2)).filter
      (fun d => 8 ≤ pairMultiplicity A d)).card ≤ 1

/-- The remaining configurations with at least eight points. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 8 ≤ A.card →
    3 ≤ (A.offDiag.image (fun p => dist p.1 p.2)).card →
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤ A.card / 2 →
    (∀ C : Finset (Finset (EuclideanSpace ℝ (Fin 2))), C.Nonempty → A ⊆ C.biUnion id →
      (∀ L ∈ C, Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) → A.card < 4*C.card^2) →
    2 ≤ (rareDistances A).card

/-- A realised distance occurs between at least one unordered pair. -/
lemma one_le_pairMultiplicity {A : Finset (EuclideanSpace ℝ (Fin 2))} {d : ℝ}
    (hd : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : 1 ≤ pairMultiplicity A d := by
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hp
  have hmem : p ∈ A.offDiag.filter (fun q => dist q.1 q.2 = dist p.1 p.2) :=
    Finset.mem_filter.mpr ⟨hp, rfl⟩
  have hmem' : p.swap ∈ A.offDiag.filter (fun q => dist q.1 q.2 = dist p.1 p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨h2, h1, hne.symm⟩, dist_comm _ _⟩
  have hswap : p ≠ p.swap := fun h => hne (congrArg Prod.fst h)
  have h2le : 2 ≤ (A.offDiag.filter (fun q => dist q.1 q.2 = dist p.1 p.2)).card :=
    Finset.one_lt_card.mpr ⟨p, hmem, p.swap, hmem', hswap⟩
  unfold pairMultiplicity
  omega

/-- Seven points: every realised distance is rare or occurs at least eight times. -/
lemma card_le_rare_add_big (A : Finset (EuclideanSpace ℝ (Fin 2))) (h7 : A.card = 7) :
    (A.offDiag.image (fun p => dist p.1 p.2)).card ≤
      (rareDistances A).card + ((A.offDiag.image (fun p => dist p.1 p.2)).filter
        (fun d => 8 ≤ pairMultiplicity A d)).card := by
  set D := A.offDiag.image (fun p => dist p.1 p.2)
  have hsub : D ⊆ rareDistances A ∪ D.filter (fun d => 8 ≤ pairMultiplicity A d) := by
    intro d hd
    rcases Nat.lt_or_ge (pairMultiplicity A d) 8 with h | h
    · refine Finset.mem_union_left _ ?_
      unfold rareDistances
      exact Finset.mem_filter.mpr ⟨hd, one_le_pairMultiplicity hd, by omega⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd, h⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem main : H1 → H2 → OMA.R_erdos_132_R1_H1_R2.H3 := by
  intro h1 h2 A hcard hlo hhi hcover
  rcases Nat.lt_or_ge A.card 8 with h | h
  · have h7 : A.card = 7 := by omega
    have hD : (A.offDiag.image (fun p => dist p.1 p.2)).card = 3 := by
      rw [h7] at hhi; omega
    have hbig := h1 A h7 hD
    have hsum := card_le_rare_add_big A h7
    omega
  · exact h2 A h hlo hhi hcover

end OMA.R_erdos_132_R1_H1_R2_H3_R1
