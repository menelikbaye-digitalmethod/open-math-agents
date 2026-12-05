import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R2
import Mathlib

/-!
# Steiner Four-Line Packing, Univariate Bézout Restriction, and Star Cap Lemmas
Shared proved hypotheses `H1`, `H2`, `H3` for `Erdos101.R1.H2.R2.H2.R3` and `Erdos101.R1.H2.R3.H2.R3`.
-/

-- Credit: @DPS0340

namespace Scratch101R1H2R2H2R3

open EuclideanGeometry Finset MvPolynomial
open scoped BigOperators Classical

private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma card_inter_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_filter, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

theorem h3_point_star_and_incidence :
    ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
      (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) := by
  intro S A hA
  refine ⟨?_, ?_⟩
  · have h1 : ∀ p ∈ S, (A.filter (fun L => p ∈ L)).card =
        ∑ L ∈ A, if p ∈ L then 1 else 0 := fun p _ => Finset.card_filter _ _
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ L ∈ A, (∑ p ∈ S, if p ∈ L then 1 else 0) = 4 := fun L hL => by
      rw [← Finset.card_filter]
      exact card_inter_eq_four (hA L hL)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    set Ap := A.filter (fun L => p ∈ L)
    let E : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
    have hE3 : ∀ L ∈ Ap, (E L).card = 3 := fun L hL => by
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      dsimp only [E]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), card_inter_eq_four (hA L hLA)]
    have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint E := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hqS1⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hqS2⟩ := Finset.mem_erase.mp hq2
      obtain ⟨hA1, hp1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
      obtain ⟨hA2, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
      exact hne (line_eq_of_two_pts (hA L1 hA1) (hA L2 hA2) hqp.symm
        hp1 (Finset.mem_filter.mp hqS1).2 hp2 (Finset.mem_filter.mp hqS2).2)
    have hsub : Ap.biUnion E ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hqSL⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqSL).1⟩
    have hbi : (Ap.biUnion E).card = 3 * Ap.card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hE3, Finset.sum_const, smul_eq_mul, mul_comm]
    calc
      3 * Ap.card = (Ap.biUnion E).card := hbi.symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp

end Scratch101R1H2R2H2R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R2.H2 := Scratch101R1H2R2H2R3.h3_point_star_and_incidence
