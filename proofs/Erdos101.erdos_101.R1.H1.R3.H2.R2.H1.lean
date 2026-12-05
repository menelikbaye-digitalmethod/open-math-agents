import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2

/-!
# Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H1

The three pencil bounds are `focal_pencil_upper_bound` from the parent reduction. For `p ∈ W` keep the lines of `A` avoiding `q1, q2, q3`: a four-point line through `p` containing `qᵢ` (and `p ≠ qᵢ`, as `p` is off the triangle sides) equals `line[qᵢ, p]`, so at most three lines are dropped.
-/

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R2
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
open Finset EuclideanGeometry OMA.R_Erdos101_erdos_101_R1_H1_R3 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H1 := by
  intro η hη S W hWS q1 q2 q3 hq1 hq2 hq3 hnc hW hA
  refine ⟨focal_pencil_upper_bound hq1 (fun p hp => (hW p hp).2.2.2.1),
    focal_pencil_upper_bound hq2 (fun p hp => (hW p hp).2.2.2.2.1),
    focal_pencil_upper_bound hq3 (fun p hp => (hW p hp).2.2.2.2.2), ?_⟩
  intro p hp
  obtain ⟨A, hAc, hAL⟩ := hA p hp
  obtain ⟨hp1, hp2, hp3⟩ :=
    focal_vertex_ne_of_not_mem_side (hW p hp).1 (hW p hp).2.1 (hW p hp).2.2.1
  refine ⟨A.filter (fun L => q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L), ?_, ?_⟩
  · have hsub : A.filter (fun L => ¬ (q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L)) ⊆
        {line[ℝ, q1, p], line[ℝ, q2, p], line[ℝ, q3, p]} := by
      intro L hL
      obtain ⟨hLA, hq⟩ := mem_filter.mp hL
      have hpL := (hAL L hLA).1
      have hL4 := (hAL L hLA).2
      simp only [not_and_or, not_not] at hq
      rcases hq with h | h | h
      · rw [← Erdos101FourLine.line_eq hL4 h hpL (Ne.symm hp1)]
        exact mem_insert_self _ _
      · rw [← Erdos101FourLine.line_eq hL4 h hpL (Ne.symm hp2)]
        exact mem_insert_of_mem (mem_insert_self _ _)
      · rw [← Erdos101FourLine.line_eq hL4 h hpL (Ne.symm hp3)]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hsplit := card_filter_add_card_filter_not (s := A) (fun L => q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L)
    have h3 : (A.filter (fun L => ¬ (q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L))).card ≤ 3 :=
      (card_le_card hsub).trans card_le_three
    have hle : A.card ≤ (A.filter (fun L => q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L)).card + 3 := by omega
    have hle' : (A.card : ℝ) ≤ ((A.filter (fun L => q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L)).card : ℝ) + 3 := by
      exact_mod_cast hle
    linarith
  · intro L hL
    obtain ⟨hLA, h1, h2, h3⟩ := mem_filter.mp hL
    exact ⟨(hAL L hLA).1, h1, h2, h3, (hAL L hLA).2⟩
