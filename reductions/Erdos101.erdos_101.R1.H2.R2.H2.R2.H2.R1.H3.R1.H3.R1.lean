import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1

-- Reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R1.H3.R1 of step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R1.H3
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private def HasSlopeSign (σ : ℝ) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → 0 < σ * (x 0 - y 0) * (x 1 - y 1)

private lemma line_eq_of_mem_pair {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := fun h => hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i; simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]; ring

private lemma twelve_mul_card_le_offDiag {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have h12 : ∀ L ∈ A, (pairs L).card = 12 := by
    intro L hL
    have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 := by
      have heset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, heset]
      exact (hA L hL).2
    dsimp [pairs]
    rw [Finset.offDiag_card, hcard4]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq h1 h2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    obtain ⟨⟨a₁, _, b₁, _, _, rfl⟩, _⟩ := hA L₁ hL₁
    obtain ⟨⟨a₂, _, b₂, _, _, rfl⟩, _⟩ := hA L₂ hL₂
    have hl1 := line_eq_of_mem_pair hpqne (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
    have hl2 := line_eq_of_mem_pair hpqne (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2
    exact hne (hl1.symm.trans hl2)
  have hsub : A.biUnion pairs ⊆ S.offDiag := by
    refine Finset.biUnion_subset.mpr (fun L _ pq hpq => ?_)
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 12 * A.card = ∑ _L ∈ A, 12 := by simp [mul_comm]
    _ = ∑ L ∈ A, (pairs L).card := Finset.sum_congr rfl (fun L hL => (h12 L hL).symm)
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * (S.card - 1) := hoff

private lemma oblique_slope_dichotomy {p₁ p₂ : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hLeq : L = line[ℝ, p₁, p₂]) (h0 : p₁ 0 ≠ p₂ 0) (h1 : p₁ 1 ≠ p₂ 1) :
    HasSlopeSign 1 L ∨ HasSlopeSign (-1) L := by
  have hdiff : ∀ x ∈ L, ∀ y ∈ L, ∃ d : ℝ,
      (x ≠ y → d ≠ 0) ∧ x 0 - y 0 = d * (p₂ 0 - p₁ 0) ∧ x 1 - y 1 = d * (p₂ 1 - p₁ 1) := by
    intro x hx y hy
    rw [hLeq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
    rcases hx with ⟨tx, rfl⟩
    rcases hy with ⟨ty, rfl⟩
    refine ⟨tx - ty, ?_, ?_, ?_⟩
    · intro hne h0'; exact hne (by rw [sub_eq_zero.mp h0'])
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hne0 : p₂ 0 - p₁ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h0)
  have hne1 : p₂ 1 - p₁ 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rcases lt_or_gt_of_ne (mul_ne_zero hne0 hne1) with hneg | hpos
  · right
    intro x hx y hy hne; obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
    rw [hd0, hd1]; have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne); nlinarith
  · left
    intro x hx y hy hne; obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
    rw [hd0, hd1]; have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne); nlinarith

private def DirStep (σ : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
        (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
        ∀ Adir : Finset (AffineSubspace ℝ ℝ²),
          12 * Adir.card ≤ S.card * (S.card - 1) →
          (∀ L ∈ Adir, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (∀ G ∈ C, ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) G ≠ 0) ∧
            HasSlopeSign σ L ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
          (Adir.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2

/-- Positive-slope oblique transversal 4-point lines (`1 ≤ d`, `0 < ε < 1 / 12`, `12 * Adir.card ≤ S.card * (S.card - 1)`). -/
def H1 : Prop := DirStep 1

/-- Negative-slope oblique transversal 4-point lines (`1 ≤ d`, `0 < ε < 1 / 12`, `12 * Adir.card ≤ S.card * (S.card - 1)`). -/
def H2 : Prop := DirStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1.H3 := by
  intro h1 h2 _ _ d ε hε
  by_cases hd : 1 ≤ d
  · by_cases hε_lt : ε < 1 / 12
    · obtain ⟨N₁, hN₁⟩ := h1 d hd ε hε hε_lt
      obtain ⟨N₂, hN₂⟩ := h2 d hd ε hε hε_lt
      refine ⟨max N₁ N₂, ?_⟩
      intro n hn S hSn h5 C hCd hC hSC A hA
      have h12A : 12 * A.card ≤ S.card * (S.card - 1) :=
        twelve_mul_card_le_offDiag (fun L hL => (hA L hL).1)
      let Apos := A.filter (fun L => HasSlopeSign 1 L)
      let Aneg := A.filter (fun L => HasSlopeSign (-1) L)
      have hcov : A ⊆ Apos ∪ Aneg := by
        intro L hL
        obtain ⟨⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq⟩, _⟩, _, hob⟩ := hA L hL
        have hp₁L : p₁ ∈ L := hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂
        have hp₂L : p₂ ∈ L := hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂
        obtain ⟨h0, h1'⟩ := hob p₁ hp₁ p₂ hp₂ hp₁L hp₂L hne
        simp only [Finset.mem_union, Apos, Aneg, Finset.mem_filter]
        rcases oblique_slope_dichotomy hLeq.symm h0 h1' with hp | hng
        · left; exact ⟨hL, hp⟩
        · right; exact ⟨hL, hng⟩
      have hcard_le : (A.card : ℝ) ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
        have hN : A.card ≤ Apos.card + Aneg.card :=
          le_trans (Finset.card_le_card hcov) (Finset.card_union_le Apos Aneg)
        exact_mod_cast hN
      have hpos_le : (Apos.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
        apply hN₁ n (le_trans (le_max_left N₁ N₂) hn) S hSn h5 C hCd hC hSC Apos
        · exact le_trans (Nat.mul_le_mul_left 12 (Finset.card_le_card (Finset.filter_subset _ _))) h12A
        · intro L hL
          have hLA := (Finset.mem_filter.mp hL).1
          exact ⟨(hA L hLA).1, (hA L hLA).2.1, (Finset.mem_filter.mp hL).2, (hA L hLA).2.2⟩
      have hneg_le : (Aneg.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
        apply hN₂ n (le_trans (le_max_right N₁ N₂) hn) S hSn h5 C hCd hC hSC Aneg
        · exact le_trans (Nat.mul_le_mul_left 12 (Finset.card_le_card (Finset.filter_subset _ _))) h12A
        · intro L hL
          have hLA := (Finset.mem_filter.mp hL).1
          exact ⟨(hA L hLA).1, (hA L hLA).2.1, (Finset.mem_filter.mp hL).2, (hA L hLA).2.2⟩
      linarith
    · refine ⟨0, ?_⟩
      intro n _ S hSn _ C _ _ _ A hA
      have h12A : 12 * A.card ≤ S.card * (S.card - 1) :=
        twelve_mul_card_le_offDiag (fun L hL => (hA L hL).1)
      have h12n : 12 * A.card ≤ n * n :=
        le_trans h12A (le_trans (Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1))
          (Nat.mul_le_mul hSn hSn))
      have h12R : (12 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h' : (12 * A.card : ℝ) ≤ (n * n : ℝ) := by exact_mod_cast h12n
        linarith [sq (n : ℝ)]
      have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      have hε_ge : 1 / 12 ≤ ε := le_of_not_gt hε_lt
      nlinarith
  · refine ⟨0, ?_⟩
    intro n _ S _ _ C hCd _ hSC A hA
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS0 : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hpS
      obtain ⟨G, hGC, _⟩ := hSC p hpS
      rw [hC0] at hGC
      exact Finset.notMem_empty _ hGC
    have hA0 : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro L hLA
      obtain ⟨⟨p₁, hp₁, _⟩, _⟩ := (hA L hLA).1
      rw [hS0] at hp₁
      exact Finset.notMem_empty _ hp₁
    rw [hA0, Finset.card_empty, Nat.cast_zero]
    positivity

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R1
