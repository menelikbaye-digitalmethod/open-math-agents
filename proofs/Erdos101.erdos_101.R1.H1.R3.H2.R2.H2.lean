import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
/-!
# Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H2
The three product bounds are `focal_web_coord_card` (distinct rays through `p` from two distinct vertices meet only at `p`). Choose for each `p ∈ W` its family `A' p` and let `A0` be their union. Double counting incidences: each `L ∈ A0` is a four-point line, so at most `4` points `p ∈ W ⊆ S` have `L ∈ A' p`, giving `(η |S| - 3) |W| ≤ ∑ |A' p| ≤ 4 |A0|`.
-/
-- Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R2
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
end Erdos101FourLine
open scoped Classical in
open Finset EuclideanGeometry OMA.R_Erdos101_erdos_101_R1_H1_R3 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H2 := by
  intro η hη S W hWS q1 q2 q3 hnc hW hA
  obtain ⟨h12, h23, h31⟩ := focal_vertices_pairwise_ne hnc
  refine ⟨focal_web_coord_card h12 (fun p hp => (hW p hp).1),
    focal_web_coord_card h23 (fun p hp => (hW p hp).2.1),
    focal_web_coord_card h31 (fun p hp => (hW p hp).2.2), ?_⟩
  choose! A' hA'c hA'L using hA
  refine ⟨W.biUnion A', ?_, ?_⟩
  · intro L hL
    obtain ⟨p, hp, hLp⟩ := mem_biUnion.mp hL
    obtain ⟨_, h1, h2, h3, h4⟩ := hA'L p hp L hLp
    exact ⟨h1, h2, h3, h4⟩
  · have hcount : ∑ p ∈ W, (A' p).card ≤ 4 * (W.biUnion A').card := by
      calc ∑ p ∈ W, (A' p).card
          = ∑ p ∈ W, ∑ L ∈ W.biUnion A', (if L ∈ A' p then 1 else 0) := by
            refine sum_congr rfl (fun p hp => ?_)
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one, filter_mem_eq_inter,
              inter_eq_right.mpr (subset_biUnion_of_mem A' hp)]
        _ = ∑ L ∈ W.biUnion A', ∑ p ∈ W, (if L ∈ A' p then 1 else 0) := sum_comm
        _ ≤ ∑ _L ∈ W.biUnion A', 4 := by
            refine sum_le_sum (fun L hL => ?_)
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            obtain ⟨p0, hp0, hLp0⟩ := mem_biUnion.mp hL
            have h4 := (Erdos101FourLine.mem_L4 (hA'L p0 hp0 L hLp0).2.2.2.2).2
            calc (W.filter (fun p => L ∈ A' p)).card ≤ (S.filter (fun x => x ∈ L)).card :=
                  card_le_card (fun p hp => by
                    obtain ⟨hpW, hLp⟩ := mem_filter.mp hp
                    exact mem_filter.mpr ⟨hWS hpW, (hA'L p hpW L hLp).1⟩)
              _ = 4 := h4
        _ = 4 * (W.biUnion A').card := by rw [sum_const, smul_eq_mul, mul_comm]
    have hsum : (η * S.card - 3) * W.card ≤ ∑ p ∈ W, ((A' p).card : ℝ) := by
      calc (η * S.card - 3) * W.card = ∑ _p ∈ W, (η * S.card - 3) := by
            rw [sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ p ∈ W, ((A' p).card : ℝ) := sum_le_sum hA'c
    have hcount' : (∑ p ∈ W, ((A' p).card : ℝ)) ≤ 4 * ((W.biUnion A').card : ℝ) := by
      exact_mod_cast hcount
    linarith