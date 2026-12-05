import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3

/-!
# Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H1

For `p ∈ W` take the `≥ η |S|` four-point lines `L ∋ p`. Each carries exactly three points `r ≠ p` of `S`, and for each such `r`, `line[p, r] = L` is a four-point line. Distinct lines through `p` share no other point, so these `3 |A|` points are distinct and `3 η |S| ≤ 3 |A| ≤ #{r ≠ p : line[p, r] four-point}`.
-/

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R3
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
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H1 := by
  intro η hη S W hWS hA p hpW
  obtain ⟨A, hAcard, hAL⟩ := hA p hpW
  have hpS : p ∈ S := hWS hpW
  let RL : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
  have hRL_card : ∀ L ∈ A, (RL L).card = 3 := by
    intro L hL
    have h4 := (Erdos101FourLine.mem_L4 (hAL L hL).2).2
    have hpL : p ∈ S.filter (fun x => x ∈ L) := mem_filter.mpr ⟨hpS, (hAL L hL).1⟩
    simp only [RL]
    rw [card_erase_of_mem hpL, h4]
  have hline : ∀ L ∈ A, ∀ r ∈ RL L, line[ℝ, p, r] = L := by
    intro L hL r hr
    have hr' := mem_erase.mp hr
    exact Erdos101FourLine.line_eq (hAL L hL).2 (hAL L hL).1 (mem_filter.mp hr'.2).2 (Ne.symm hr'.1)
  have hsub : A.biUnion RL ⊆
      S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²)) := by
    intro r hr
    obtain ⟨L, hL, hrL⟩ := mem_biUnion.mp hr
    have hr' := mem_erase.mp hrL
    refine mem_filter.mpr ⟨(mem_filter.mp hr'.2).1, hr'.1, ?_⟩
    rw [hline L hL r hrL]
    exact (hAL L hL).2
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint RL := by
    intro L hL L' hL' hne
    rw [Function.onFun, disjoint_left]
    intro r hr hr'
    exact hne ((hline L hL r hr).symm.trans (hline L' hL' r hr'))
  have hcardU : (A.biUnion RL).card = 3 * A.card := by
    rw [card_biUnion hdisj, sum_congr rfl hRL_card, sum_const, smul_eq_mul, mul_comm]
  have hle : 3 * A.card ≤
      (S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card :=
    hcardU ▸ card_le_card hsub
  have hle' : (3 : ℝ) * (A.card : ℝ) ≤
      ((S.filter (fun r => r ≠ p ∧ line[ℝ, p, r] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) := by
    exact_mod_cast hle
  linarith
