import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3

/-!
# Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H3

Each `L = line[q4, p]` (`p ∈ W4`) is a four-point line through `q4`, so its points other than `q4` form a 3-set `R_L ⊆ S.erase q4`; the fibre `{p ∈ W4 : line[q4, p] = L}` lies in `R_L` (as `q4 ∉ W4`), giving fibres of size `≤ 3` and `|W4| ≤ 3 |P4|`. Distinct lines through `q4` have disjoint `R_L` (a common `r` gives `L = line[q4, r] = L'`), so `3 |P4| ≤ |S| - 1`.
-/

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3
-- Credit: @SulkBash

open EuclideanGeometry

namespace Erdos101FourLine

/-- A four-point line of `S` is a line through two points, carrying exactly four points of `S`. -/
lemma mem_L4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) [DecidablePred (fun x => x ∈ L)] :
    (∃ a b : ℝ², a ≠ b ∧ L = line[ℝ, a, b]) ∧ (S.filter (fun x => x ∈ L)).card = 4 := by
  simp only [linesWithPointsFor, Set.mem_setOf_eq] at h
  obtain ⟨⟨a, -, b, -, hab, hL⟩, hcard⟩ := h
  refine ⟨⟨a, b, hab, hL.symm⟩, ?_⟩
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset] at hcard
  exact hcard

/-- Two distinct points of a four-point line span that line. -/
lemma line_eq {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p r : ℝ²} (hp : p ∈ L) (hr : r ∈ L) (hpr : p ≠ r) :
    line[ℝ, p, r] = L := by
  classical
  obtain ⟨⟨a, b, _, hLab⟩, _⟩ := mem_L4 h
  rw [hLab] at hp hr ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hr hpr

end Erdos101FourLine

open scoped Classical in
open Finset EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H3 := by
  intro S W4 hWS q4 hq4S hq4W hL4
  dsimp only
  let RL : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase q4
  have hP4 : ∀ L ∈ W4.image (fun p => line[ℝ, q4, p]), L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ q4 ∈ L := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hL
    exact ⟨hL4 p hp, left_mem_affineSpan_pair ℝ q4 p⟩
  have hRL_card : ∀ L ∈ W4.image (fun p => line[ℝ, q4, p]), (RL L).card = 3 := by
    intro L hL
    have h4 := (Erdos101FourLine.mem_L4 (hP4 L hL).1).2
    have hqL : q4 ∈ S.filter (fun x => x ∈ L) := mem_filter.mpr ⟨hq4S, (hP4 L hL).2⟩
    simp only [RL]
    rw [card_erase_of_mem hqL, h4]
  have hline : ∀ L ∈ W4.image (fun p => line[ℝ, q4, p]), ∀ r ∈ RL L, line[ℝ, q4, r] = L := by
    intro L hL r hr
    have hr' := mem_erase.mp hr
    exact Erdos101FourLine.line_eq (hP4 L hL).1 (hP4 L hL).2 (mem_filter.mp hr'.2).2 (Ne.symm hr'.1)
  have hfib : ∀ L ∈ W4.image (fun p => line[ℝ, q4, p]),
      (W4.filter (fun p => line[ℝ, q4, p] = L)) ⊆ RL L := by
    intro L hL p hp
    obtain ⟨hpW, hpL⟩ := mem_filter.mp hp
    refine mem_erase.mpr ⟨fun h => hq4W (h ▸ hpW), mem_filter.mpr ⟨hWS hpW, ?_⟩⟩
    rw [← hpL]
    exact right_mem_affineSpan_pair ℝ q4 p
  have h1 : ∀ L ∈ W4.image (fun p => line[ℝ, q4, p]),
      (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3 := by
    intro L hL
    exact (card_le_card (hfib L hL)).trans (hRL_card L hL).le
  refine ⟨h1, card_le_mul_card_image W4 3 h1, ?_⟩
  have hdisj : ((W4.image (fun p => line[ℝ, q4, p]) : Finset _) : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint RL := by
    intro L hL L' hL' hne
    rw [Function.onFun, disjoint_left]
    intro r hr hr'
    exact hne ((hline L hL r hr).symm.trans (hline L' hL' r hr'))
  have hsub : (W4.image (fun p => line[ℝ, q4, p])).biUnion RL ⊆ S.erase q4 := by
    intro r hr
    obtain ⟨L, _, hrL⟩ := mem_biUnion.mp hr
    have hr' := mem_erase.mp hrL
    exact mem_erase.mpr ⟨hr'.1, (mem_filter.mp hr'.2).1⟩
  have hcardU : ((W4.image (fun p => line[ℝ, q4, p])).biUnion RL).card =
      3 * (W4.image (fun p => line[ℝ, q4, p])).card := by
    rw [card_biUnion hdisj, sum_congr rfl hRL_card, sum_const, smul_eq_mul, mul_comm]
  have := card_le_card hsub
  rw [hcardU, card_erase_of_mem hq4S] at this
  exact this
