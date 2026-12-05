import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-!
# Step Erdos101.erdos_101.R2.H1.R2.H2.R1.H2.R2.H1

Double count ordered pairs. A line `L` of `linesWithPointsFor 4 S` contains exactly four points of
`S`, so its ordered pairs of distinct points of `S` number `4 * 4 - 4 = 12`. Two distinct points
determine the line through them (`affineSpan_pair_eq_of_mem_of_mem_of_ne`), so these pair sets
are disjoint for distinct lines. All of them lie in `S.offDiag`, of size `|S| * |S| - |S|`.

An earlier PR for this step, #48979 (by DPS0340), was turned away by the static gate before the
reduction was merged, so its Lean was never compiled.
-/

-- Credit: @596050

open EuclideanGeometry
open scoped Classical

namespace OMAPairCountR2H1

/-- Unpack membership in `linesWithPointsFor 4`. -/
theorem mem_lines4 {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ line[ℝ, a, b] = L) ∧
      (S.filter (fun p => p ∈ L)).card = 4 := by
  obtain ⟨⟨a, ha, b, hb, hab, hL⟩, hc⟩ := h
  refine ⟨⟨a, Finset.mem_coe.mp ha, b, Finset.mem_coe.mp hb, hab, hL⟩, ?_⟩
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    first
      | (ext z
         simp only [Finset.coe_filter, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe,
           Finset.mem_coe]
         try exact And.comm
         done)
      | (ext z; simp [and_comm])
      | (ext z; constructor <;> intro hz <;> simp_all)
  rw [← Set.ncard_coe_finset, hset]
  exact hc

theorem offDiag_card_eq (s : Finset ℝ²) : s.offDiag.card = s.card * s.card - s.card := by
  first
    | exact Finset.offDiag_card s
    | exact Finset.offDiag_card
    | exact Finset.card_offDiag s
    | exact Finset.card_offDiag
    | simp [Finset.offDiag_card]

theorem pair_count : ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card := by
  intro S A hA
  let pts : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
  have h12 : ∀ L ∈ A, (pts L).offDiag.card = 12 := by
    intro L hL
    have hc : (pts L).card = 4 := (mem_lines4 (hA L hL)).2
    rw [offDiag_card_eq, hc] <;> norm_num
  have hsum : ∑ L ∈ A, (pts L).offDiag.card = 12 * A.card := by
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint (fun L => (pts L).offDiag) := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro x hxL hxM
    obtain ⟨huL, hvL, huv⟩ := Finset.mem_offDiag.mp hxL
    obtain ⟨huM, hvM, -⟩ := Finset.mem_offDiag.mp hxM
    have hu1 : x.1 ∈ L := (Finset.mem_filter.mp huL).2
    have hv1 : x.2 ∈ L := (Finset.mem_filter.mp hvL).2
    have hu2 : x.1 ∈ M := (Finset.mem_filter.mp huM).2
    have hv2 : x.2 ∈ M := (Finset.mem_filter.mp hvM).2
    obtain ⟨⟨a, -, b, -, -, hLab⟩, -⟩ := mem_lines4 (hA L (Finset.mem_coe.mp hL))
    obtain ⟨⟨c, -, d, -, -, hMcd⟩, -⟩ := mem_lines4 (hA M (Finset.mem_coe.mp hM))
    subst hLab
    subst hMcd
    apply hne
    have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hu1 hv1 huv
    have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hu2 hv2 huv
    first
      | exact e1.symm.trans e2
      | exact e1.trans e2.symm
      | (rw [← e1, ← e2])
      | (rw [e1, e2])
  have hsub : A.biUnion (fun L => (pts L).offDiag) ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, -, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hxL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hv).1, huv⟩
  calc 12 * A.card = ∑ L ∈ A, (pts L).offDiag.card := hsum.symm
    _ = (A.biUnion (fun L => (pts L).offDiag)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := offDiag_card_eq S

end OMAPairCountR2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R2.H1 :=
  OMAPairCountR2H1.pair_count
