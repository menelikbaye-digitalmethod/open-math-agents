import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R2

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R2

/-! A shared anchor gives a cubic bound on the number of lines. Each of its
secants contains at most two candidate points, and a pair determines a line. -/

private theorem anchor_bound (V B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (cap : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter fun p => p ∈ line[ℝ,a,b]).card ≤ 2)
    (hw : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V:Set ℝ²) ∧
      ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
        ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧ p ∈ line[ℝ,a,b] ∧ q ∈ line[ℝ,a,c]) :
    A.card ≤ 4 * B.card^3 := by
  classical
  let P (a : ℝ²) := (B.erase a).biUnion fun b => V.filter fun p => p ∈ line[ℝ,a,b]
  let lines (a : ℝ²) := ((P a) ×ˢ (P a)).image fun x => line[ℝ,x.1,x.2]
  have hP {a} (ha : a ∈ B) : (P a).card ≤ B.card*2 := calc
    _ ≤ ∑ b ∈ B.erase a, (V.filter fun p => p ∈ line[ℝ,a,b]).card := card_biUnion_le
    _ ≤ ∑ _b ∈ B.erase a, 2 := sum_le_sum fun b hb =>
      cap a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
    _ ≤ _ := by simpa using Nat.mul_le_mul_right 2 (card_erase_le (s := B) (a := a))
  have hsub : A ⊆ B.biUnion lines := by
    intro L hl
    obtain ⟨rich,p,hp,q,hq,hpl,hql,hpq,a,ha,b,hb,c,hc,hab,hac,hpb,hqc⟩ := hw L hl
    have hp' : p ∈ P a := mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨hab.symm,hb⟩,mem_filter.mpr ⟨hp,hpb⟩⟩
    have hq' : q ∈ P a := mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨hac.symm,hc⟩,mem_filter.mpr ⟨hq,hqc⟩⟩
    exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp',hq'⟩,
      (line_of_mem_lines rich hpq hpl hql).symm⟩⟩
  calc
    A.card ≤ (B.biUnion lines).card := card_le_card hsub
    _ ≤ ∑ a ∈ B, (lines a).card := card_biUnion_le
    _ ≤ ∑ _a ∈ B, ((B.card*2)*(B.card*2)) := by
      apply sum_le_sum
      intro a ha
      exact card_image_le.trans ((card_product (P a) (P a)).le.trans (Nat.mul_le_mul (hP ha) (hP ha)))
    _ = _ := by simp; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R2.H1 := by
  classical
  intro _ _ K η hη
  obtain ⟨N,hN⟩ := exists_nat_gt (16*(K:ℝ)^3/η^2)
  refine ⟨N,?_⟩
  intro V B hn _ _ hB cap _ V0 V1 V2 V3 _ _ _ _ _ _ A dense rich shared _ _
  have bound := anchor_bound V B A cap (fun l hl => ⟨(rich l hl).1,(shared l hl).2⟩)
  have hlarge : 16*(K:ℝ)^3 < η^2*V.card := by
    have h := hN.trans_le (by exact_mod_cast hn : (N:ℝ) ≤ V.card)
    simpa [mul_comm] using (div_lt_iff₀ (sq_pos_of_pos hη)).mp h
  have hnpos : 0 < (V.card:ℝ) := by
    by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg η) h
    have hk : 0 ≤ 16*(K:ℝ)^3 := by positivity
    linarith
  have hD : η * (V.card:ℝ)^2 ≤ 4*(B.card:ℝ)^3 := dense.trans (by exact_mod_cast bound)
  have hb' : (B.card:ℝ)^2 ≤ (K:ℝ)*V.card := by exact_mod_cast hB
  have upper : η^2*(V.card:ℝ)^4 ≤ 16*(K:ℝ)^3*(V.card:ℝ)^3 := calc
    _ = (η*(V.card:ℝ)^2)^2 := by ring
    _ ≤ (4*(B.card:ℝ)^3)^2 := pow_le_pow_left₀ (by positivity) hD _
    _ = 16*((B.card:ℝ)^2)^3 := by ring
    _ ≤ 16*((K:ℝ)*V.card)^3 := by gcongr
    _ = _ := by ring
  nlinarith only [upper, mul_lt_mul_of_pos_right hlarge (pow_pos hnpos 3)]
