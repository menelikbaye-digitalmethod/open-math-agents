import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R1

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2.H3.R1.H2.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R1_H2_R1

open EuclideanGeometry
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

private lemma twelve_mul_card_le_offDiag {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    12 * A.card ≤ U.card * (U.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (U.filter (fun p => p ∈ L)).offDiag
  have h12 : ∀ L ∈ A, (pairs L).card = 12 := by
    intro L hL
    have hcard4 : (U.filter (fun p => p ∈ L)).card = 4 := by
      have heset : ((U.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ U := by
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
  have hsub : A.biUnion pairs ⊆ U.offDiag := by
    refine Finset.biUnion_subset.mpr (fun L _ pq hpq => ?_)
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpq
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hoff : U.offDiag.card = U.card * (U.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 12 * A.card = ∑ _L ∈ A, 12 := by simp [mul_comm]
    _ = ∑ L ∈ A, (pairs L).card := Finset.sum_congr rfl (fun L hL => (h12 L hL).symm)
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.offDiag.card := Finset.card_le_card hsub
    _ = U.card * (U.card - 1) := hoff

private lemma line_coord_eq_of_pair {p₁ p₂ : ℝ²} (hne : p₁ ≠ p₂) (j : Fin 2)
    (hj : p₁ j = p₂ j) : ∀ q : ℝ², q ∈ line[ℝ, p₁, p₂] ↔ q j = p₁ j := by
  intro q
  constructor
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hq
    rcases hq with ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hj]; ring
  · intro hq
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hj hq
    · have h1 : p₂ 1 - p₁ 1 ≠ 0 := by
        intro h0; apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact hj
        · linarith
      refine ⟨(q 1 - p₁ 1) / (p₂ 1 - p₁ 1), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · rw [hq, ← hj]; ring
      · field_simp [h1]; ring
    · have h0 : p₂ 0 - p₁ 0 ≠ 0 := by
        intro h0; apply hne; ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · linarith
        · exact hj
      refine ⟨(q 0 - p₁ 0) / (p₂ 0 - p₁ 0), ?_⟩
      ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, AffineMap.lineMap_apply_module,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      · field_simp [h0]; ring
      · rw [hq, ← hj]; ring

private lemma axis_lines_card_le {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} (j : Fin 2)
    (hA : ∀ L ∈ A, ∃ p₁ ∈ U, ∃ p₂ ∈ U, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂]) :
    (A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)).card ≤ U.card := by
  let S := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x j = y j)
  let f : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ A then (hA L h).choose j else 0
  have hf_mem : ∀ L ∈ S, f L ∈ U.image (fun p => p j) := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_filter.mp hL).1
    dsimp [f]; rw [dif_pos hLA]
    exact Finset.mem_image_of_mem _ (hA L hLA).choose_spec.1
  have hf_inj : Set.InjOn f S := by
    intro L₁ hL₁ L₂ hL₂ hfeq
    have hL₁A : L₁ ∈ A := (Finset.mem_filter.mp hL₁).1
    have hL₂A : L₂ ∈ A := (Finset.mem_filter.mp hL₂).1
    have hconst₁ := (Finset.mem_filter.mp hL₁).2
    have hconst₂ := (Finset.mem_filter.mp hL₂).2
    dsimp [f] at hfeq
    rw [dif_pos hL₁A, dif_pos hL₂A] at hfeq
    set p₁ := (hA L₁ hL₁A).choose
    set p₂ := (hA L₁ hL₁A).choose_spec.2.choose
    obtain ⟨hne₁, hLeq₁⟩ := (hA L₁ hL₁A).choose_spec.2.choose_spec.2
    set q₁ := (hA L₂ hL₂A).choose
    set q₂ := (hA L₂ hL₂A).choose_spec.2.choose
    obtain ⟨hne₂, hLeq₂⟩ := (hA L₂ hL₂A).choose_spec.2.choose_spec.2
    have hp₁L : p₁ ∈ L₁ := hLeq₁.symm ▸ left_mem_affineSpan_pair ℝ p₁ p₂
    have hp₂L : p₂ ∈ L₁ := hLeq₁.symm ▸ right_mem_affineSpan_pair ℝ p₁ p₂
    have hq₁L : q₁ ∈ L₂ := hLeq₂.symm ▸ left_mem_affineSpan_pair ℝ q₁ q₂
    have hq₂L : q₂ ∈ L₂ := hLeq₂.symm ▸ right_mem_affineSpan_pair ℝ q₁ q₂
    ext r
    rw [hLeq₁, hLeq₂,
      line_coord_eq_of_pair hne₁ j (hconst₁ p₁ hp₁L p₂ hp₂L),
      line_coord_eq_of_pair hne₂ j (hconst₂ q₁ hq₁L q₂ hq₂L), hfeq]
  calc S.card ≤ (U.image (fun p => p j)).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ ≤ U.card := Finset.card_image_le

private lemma slope_trichotomy {p₁ p₂ : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hLeq : L = line[ℝ, p₁, p₂]) :
    (∀ x ∈ L, ∀ y ∈ L, x 0 = y 0) ∨
    (∀ x ∈ L, ∀ y ∈ L, x 1 = y 1) ∨
    HasSlopeSign 1 L ∨ HasSlopeSign (-1) L := by
  have hdiff : ∀ x ∈ L, ∀ y ∈ L, ∃ d : ℝ,
      (x ≠ y → d ≠ 0) ∧ x 0 - y 0 = d * (p₂ 0 - p₁ 0) ∧ x 1 - y 1 = d * (p₂ 1 - p₁ 1) := by
    intro x hx y hy
    rw [hLeq, mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
    rcases hx with ⟨tx, rfl⟩
    rcases hy with ⟨ty, rfl⟩
    refine ⟨tx - ty, ?_, ?_, ?_⟩
    · intro hne h0; exact hne (by rw [sub_eq_zero.mp h0])
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  by_cases h0 : p₂ 0 - p₁ 0 = 0
  · left; intro x hx y hy; obtain ⟨d, -, hd0, -⟩ := hdiff x hx y hy; rw [h0, mul_zero] at hd0; linarith
  · by_cases h1 : p₂ 1 - p₁ 1 = 0
    · right; left; intro x hx y hy; obtain ⟨d, -, -, hd1⟩ := hdiff x hx y hy; rw [h1, mul_zero] at hd1; linarith
    · rcases lt_or_gt_of_ne (mul_ne_zero h0 h1) with hneg | hpos
      · right; right; right
        intro x hx y hy hne; obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]; have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne); nlinarith
      · right; right; left
        intro x hx y hy hne; obtain ⟨d, hd, hd0, hd1⟩ := hdiff x hx y hy
        rw [hd0, hd1]; have hd2 : 0 < d ^ 2 := sq_pos_of_ne_zero (hd hne); nlinarith

private def DirStep (σ : ℝ) : Prop :=
  ∀ s C : ℕ, 10 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    B.card ≤ U.card → B.card ^ 2 ≤ 2 * C * U.card →
    U.card ≤ 2 * B.card ^ 2 → NonCollinearFor 5 (U : Set ℝ²) →
    ∀ Adir : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ Adir, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ HasSlopeSign σ L) →
      U.card ^ 2 ≤ 4 * s * Adir.card → False

/-- Positive-slope oblique 4-point lines in `U` (`10 ≤ s`, `1 ≤ C`, `U.card ^ 2 ≤ 4 * s * Adir.card`). -/
def H1 : Prop := DirStep 1

/-- Negative-slope oblique 4-point lines in `U` (`10 ≤ s`, `1 ≤ C`, `U.card ^ 2 ≤ 4 * s * Adir.card`). -/
def H2 : Prop := DirStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2 s C hs
  by_cases hs10 : 10 ≤ s
  · by_cases hC1 : 1 ≤ C
    · obtain ⟨N₁, hN₁⟩ := h1 s C hs10 hC1
      obtain ⟨N₂, hN₂⟩ := h2 s C hs10 hC1
      refine ⟨max (max N₁ N₂) (16 * s + 2), ?_⟩
      intro T B hT h5 hSG hBT hB2 hgen hG hT4 U hT2U h3T4U hsec hUcov hBU hB2U h3U4U hUB2 h5U
      let allLines := (U ×ˢ U).image (fun pq => line[ℝ, pq.1, pq.2])
      let A := allLines.filter (fun L => L ∈ linesWithPointsFor 4 (U : Set ℝ²))
      have hA_coe : (A : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (U : Set ℝ²) := by
        ext L
        simp only [Finset.mem_coe, A, allLines, Finset.mem_filter, Finset.mem_image,
          Finset.mem_product, Prod.exists]
        constructor
        · exact And.right
        · intro hL
          obtain ⟨p₁, hp₁, p₂, hp₂, -, hLeq⟩ := hL.1
          exact ⟨⟨p₁, p₂, ⟨hp₁, hp₂⟩, hLeq⟩, hL⟩
      have hncard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = A.card := by
        rw [← hA_coe, Set.ncard_coe_finset]
      have hA_pts : ∀ L ∈ A, ∃ p₁ ∈ U, ∃ p₂ ∈ U, p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
        intro L hL
        obtain ⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq⟩, -⟩ := (Finset.mem_filter.mp hL).2
        exact ⟨p₁, hp₁, p₂, hp₂, hne, hLeq.symm⟩
      let Av := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 0 = y 0)
      let Ah := A.filter (fun L => ∀ x ∈ L, ∀ y ∈ L, x 1 = y 1)
      let Apos := A.filter (fun L => HasSlopeSign 1 L)
      let Aneg := A.filter (fun L => HasSlopeSign (-1) L)
      have hAv : Av.card ≤ U.card := axis_lines_card_le 0 hA_pts
      have hAh : Ah.card ≤ U.card := axis_lines_card_le 1 hA_pts
      have hcov : A ⊆ Av ∪ Ah ∪ Apos ∪ Aneg := by
        intro L hL
        obtain ⟨p₁, -, p₂, -, -, hLeq⟩ := hA_pts L hL
        simp only [Finset.mem_union, Av, Ah, Apos, Aneg, Finset.mem_filter]
        rcases slope_trichotomy hLeq with hv | hh | hp | hn
        · left; left; left; exact ⟨hL, hv⟩
        · left; left; right; exact ⟨hL, hh⟩
        · left; right; exact ⟨hL, hp⟩
        · right; exact ⟨hL, hn⟩
      have hcard_cov : A.card ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
        calc A.card ≤ (Av ∪ Ah ∪ Apos ∪ Aneg).card := Finset.card_le_card hcov
          _ ≤ (Av ∪ Ah ∪ Apos).card + Aneg.card := Finset.card_union_le _ _
          _ ≤ (Av ∪ Ah).card + Apos.card + Aneg.card := by
              have := Finset.card_union_le (Av ∪ Ah) Apos; omega
          _ ≤ Av.card + Ah.card + Apos.card + Aneg.card := by
              have := Finset.card_union_le Av Ah; omega
      have hU_ge : 8 * s ≤ U.card := by
        have h16 : 16 * s + 2 ≤ T.card := le_trans (le_max_right _ _) hT
        omega
      have h8sU : 8 * s * U.card ≤ U.card ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_right U.card hU_ge
      have h3U : 3 * U.card ^ 2 ≤ 4 * s * A.card := by
        rw [← hncard]; exact h3U4U
      have h2U : 2 * U.card ^ 2 ≤ 4 * s * Apos.card + 4 * s * Aneg.card := by
        have h1' : 4 * s * A.card ≤ 4 * s * (Av.card + Ah.card + Apos.card + Aneg.card) :=
          Nat.mul_le_mul_left (4 * s) hcard_cov
        have h2' : 4 * s * (Av.card + Ah.card) ≤ 8 * s * U.card := by
          calc 4 * s * (Av.card + Ah.card) ≤ 4 * s * (U.card + U.card) :=
                Nat.mul_le_mul_left (4 * s) (Nat.add_le_add hAv hAh)
            _ = 8 * s * U.card := by ring
        have h3' : 4 * s * (Av.card + Ah.card + Apos.card + Aneg.card) =
            4 * s * (Av.card + Ah.card) + 4 * s * Apos.card + 4 * s * Aneg.card := by ring
        omega
      have hN1T : N₁ ≤ T.card := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hT
      have hN2T : N₂ ≤ T.card := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hT
      by_cases hpos_big : U.card ^ 2 ≤ 4 * s * Apos.card
      · exact hN₁ T B hN1T h5 hSG hBT hB2 hgen hG hT4 hT2U hsec hUcov hBU hB2U hUB2 h5U Apos
          (fun L hL => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2,
                        (Finset.mem_filter.mp hL).2⟩) hpos_big
      · have hneg_big : U.card ^ 2 ≤ 4 * s * Aneg.card := by omega
        exact hN₂ T B hN2T h5 hSG hBT hB2 hgen hG hT4 hT2U hsec hUcov hBU hB2U hUB2 h5U Aneg
          (fun L hL => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2,
                        (Finset.mem_filter.mp hL).2⟩) hneg_big
    · refine ⟨1, ?_⟩
      intro T B hT _ _ _ hB2 _ _ _ U hT2U _ _ _ _ _ _ hUB2 _
      have hC0 : C = 0 := by omega
      rw [hC0, zero_mul] at hB2
      have hB0 : B.card = 0 := by
        by_contra hne
        have : 1 ≤ B.card ^ 2 := by nlinarith
        omega
      rw [hB0] at hUB2
      omega
  · refine ⟨2, ?_⟩
    intro T B hT _ _ _ _ _ _ _ U hT2U _ _ _ _ _ h3U4U _ _
    let allLines := (U ×ˢ U).image (fun pq => line[ℝ, pq.1, pq.2])
    let A := allLines.filter (fun L => L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    have hA_coe : (A : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (U : Set ℝ²) := by
      ext L
      simp only [Finset.mem_coe, A, allLines, Finset.mem_filter, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · exact And.right
      · intro hL
        obtain ⟨p₁, hp₁, p₂, hp₂, -, hLeq⟩ := hL.1
        exact ⟨⟨p₁, p₂, ⟨hp₁, hp₂⟩, hLeq⟩, hL⟩
    have hncard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = A.card := by
      rw [← hA_coe, Set.ncard_coe_finset]
    have h12A : 12 * A.card ≤ U.card * (U.card - 1) :=
      twelve_mul_card_le_offDiag (fun L hL => (Finset.mem_filter.mp hL).2)
    have h3U : 3 * U.card ^ 2 ≤ 4 * s * A.card := by rw [← hncard]; exact h3U4U
    have h9U : 9 * U.card ^ 2 ≤ s * (U.card * (U.card - 1)) := by
      calc 9 * U.card ^ 2 = 3 * (3 * U.card ^ 2) := by ring
        _ ≤ 3 * (4 * s * A.card) := Nat.mul_le_mul_left 3 h3U
        _ = s * (12 * A.card) := by ring
        _ ≤ s * (U.card * (U.card - 1)) := Nat.mul_le_mul_left s h12A
    have hUpos : 1 ≤ U.card := by omega
    have hs9 : s ≤ 9 := by omega
    have hlt : U.card * (U.card - 1) < U.card ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hle : s * (U.card * (U.card - 1)) ≤ 9 * (U.card * (U.card - 1)) :=
      Nat.mul_le_mul_right _ hs9
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2_H3_R1_H2_R1
