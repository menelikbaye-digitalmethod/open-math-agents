import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1

/-! Count the four points on each of the disjoint vertical lines. -/
open EuclideanGeometry
open scoped Classical

namespace VerticalElimination

-- The coordinate description is from the merged Erdos101.R1.H2.R1.H1.R1 reduction.
lemma vertical_line_eq {p q : ℝ²} (hpq : p ≠ q) (h0 : p 0 = q 0) :
    (line[ℝ, p, q] : Set ℝ²) = {z : ℝ² | z 0 = p 0} := by
  have h1 : p 1 ≠ q 1 := fun he => hpq (by ext i; fin_cases i <;> assumption)
  ext z
  constructor
  · intro hz
    have hmem := AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan ℝ ({p, q} : Set ℝ²), vectorSpan_pair ℝ p q] at hmem
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hzp : z = t • (p -ᵥ q) +ᵥ p := by rw [ht, vsub_vadd]
    simp [hzp, h0]
  · intro hz
    change z 0 = p 0 at hz
    let t : ℝ := (z 1 - p 1) / (q 1 - p 1)
    have hline : t • (q -ᵥ p) +ᵥ p = z := by
      ext i
      fin_cases i
      · simp [h0, hz]
      · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.sub_apply]
        dsimp [t]
        field_simp [sub_ne_zero.mpr h1.symm]
        ring
    rw [← hline]
    exact AffineSubspace.smul_vsub_vadd_mem line[ℝ, p, q] t
      (right_mem_affineSpan_pair ℝ p q) (left_mem_affineSpan_pair ℝ p q)
      (left_mem_affineSpan_pair ℝ p q)


lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  simpa [← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def, and_comm] using hL.2

end VerticalElimination


private lemma vertical_count (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card := by
  classical
  let V := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let pts (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  have fiber (L) (hL : L ∈ V) : ∃ x : ℝ, (L : Set ℝ²) = {z : ℝ² | z 0 = x} := by
    obtain ⟨ha,p,_,q,_,hp,hq,hne,heq⟩ := Finset.mem_filter.mp hL
    obtain ⟨⟨a,_,b,_,_,rfl⟩,_⟩ := hA L ha
    exact ⟨p 0, (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne) ▸
      VerticalElimination.vertical_line_eq hne heq⟩
  have disj : (V : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pts := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro z hzL hzM
    obtain ⟨a,ha⟩ := fiber L hL
    obtain ⟨b,hb⟩ := fiber M hM
    have hl : z ∈ (L : Set ℝ²) := (Finset.mem_filter.mp hzL).2
    have hm : z ∈ (M : Set ℝ²) := (Finset.mem_filter.mp hzM).2
    rw [ha] at hl
    rw [hb] at hm
    have hab : a = b := (show z 0 = a from hl).symm.trans hm
    exact hne (SetLike.coe_injective (ha.trans (hab ▸ hb.symm)))
  calc
    4 * V.card = ∑ _ ∈ V, 4 := by simp [Nat.mul_comm]
    _ = ∑ L ∈ V, (pts L).card := Finset.sum_congr rfl (fun L hL =>
      (VerticalElimination.four_points (hA L (Finset.mem_filter.mp hL).1)).symm)
    _ = (V.biUnion pts).card := (Finset.card_biUnion disj).symm
    _ ≤ S.card := Finset.card_le_card (fun z hz => by
      obtain ⟨L,_,hzL⟩ := Finset.mem_biUnion.mp hz
      exact (Finset.mem_filter.mp hzL).1)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1.H1 := by
  exact vertical_count
