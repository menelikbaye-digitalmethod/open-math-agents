import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1

-- Reduction Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1 of step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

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

private lemma card_lines_le_mul {X Y : Finset ℝ²} {G : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint X Y)
    (hspan : ∀ L ∈ G, ∃ p₁ p₂ : ℝ², p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂])
    (hX : ∀ L ∈ G, ∃ p ∈ X, p ∈ L)
    (hY : ∀ L ∈ G, ∃ p ∈ Y, p ∈ L) :
    G.card ≤ X.card * Y.card := by
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : L ∈ G then ((hX L h).choose, (hY L h).choose) else (0, 0)
  have hf_mem : ∀ L ∈ G, f L ∈ X ×ˢ Y := by
    intro L hL
    dsimp [f]; rw [dif_pos hL]
    exact Finset.mem_product.mpr ⟨(hX L hL).choose_spec.1, (hY L hL).choose_spec.1⟩
  have hf_inj : Set.InjOn f G := by
    intro L₁ hL₁ L₂ hL₂ hfeq
    rw [Finset.mem_coe] at hL₁ hL₂
    dsimp [f] at hfeq
    rw [dif_pos hL₁, dif_pos hL₂] at hfeq
    obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hfeq
    set x₁ := (hX L₁ hL₁).choose
    set y₁ := (hY L₁ hL₁).choose
    have hx₁X : x₁ ∈ X := (hX L₁ hL₁).choose_spec.1
    have hx₁L : x₁ ∈ L₁ := (hX L₁ hL₁).choose_spec.2
    have hy₁Y : y₁ ∈ Y := (hY L₁ hL₁).choose_spec.1
    have hy₁L : y₁ ∈ L₁ := (hY L₁ hL₁).choose_spec.2
    have hx₁L₂ : x₁ ∈ L₂ := hx_eq ▸ (hX L₂ hL₂).choose_spec.2
    have hy₁L₂ : y₁ ∈ L₂ := hy_eq ▸ (hY L₂ hL₂).choose_spec.2
    have hxy : x₁ ≠ y₁ := fun h => Finset.disjoint_left.mp hdisj hx₁X (h ▸ hy₁Y)
    obtain ⟨p₁, p₂, -, hL₁eq⟩ := hspan L₁ hL₁
    obtain ⟨q₁, q₂, -, hL₂eq⟩ := hspan L₂ hL₂
    have h1 := line_eq_of_mem_pair hxy (hL₁eq ▸ hx₁L) (hL₁eq ▸ hy₁L)
    have h2 := line_eq_of_mem_pair hxy (hL₂eq ▸ hx₁L₂) (hL₂eq ▸ hy₁L₂)
    exact hL₁eq.trans (h1.symm.trans (h2.trans hL₂eq.symm))
  calc G.card ≤ (X ×ˢ Y).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ = X.card * Y.card := Finset.card_product X Y

private lemma sixteen_mul_card_le_sq {V : Finset ℝ²} {U : Fin 4 → Finset ℝ²}
    {G : Finset (AffineSubspace ℝ ℝ²)}
    (hU : ∀ i, U i ⊆ V) (hdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) :
    16 * G.card ≤ V.card ^ 2 := by
  have hspan : ∀ L ∈ G, ∃ p₁ p₂ : ℝ², p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
    intro L hL
    obtain ⟨⟨⟨p₁, _, p₂, _, hne, hLeq⟩, _⟩, -⟩ := hG L hL
    exact ⟨p₁, p₂, hne, hLeq.symm⟩
  have h01 := card_lines_le_mul (hdisj 0 1 (by decide)) hspan
    (fun L hL => (hG L hL).2 0) (fun L hL => (hG L hL).2 1)
  have h02 := card_lines_le_mul (hdisj 0 2 (by decide)) hspan
    (fun L hL => (hG L hL).2 0) (fun L hL => (hG L hL).2 2)
  have h03 := card_lines_le_mul (hdisj 0 3 (by decide)) hspan
    (fun L hL => (hG L hL).2 0) (fun L hL => (hG L hL).2 3)
  have h12 := card_lines_le_mul (hdisj 1 2 (by decide)) hspan
    (fun L hL => (hG L hL).2 1) (fun L hL => (hG L hL).2 2)
  have h13 := card_lines_le_mul (hdisj 1 3 (by decide)) hspan
    (fun L hL => (hG L hL).2 1) (fun L hL => (hG L hL).2 3)
  have h23 := card_lines_le_mul (hdisj 2 3 (by decide)) hspan
    (fun L hL => (hG L hL).2 2) (fun L hL => (hG L hL).2 3)
  have hd01 : Disjoint (U 0) (U 1) := hdisj 0 1 (by decide)
  have hd012 : Disjoint (U 0 ∪ U 1) (U 2) :=
    Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩
  have hd0123 : Disjoint (U 0 ∪ U 1 ∪ U 2) (U 3) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj 0 3 (by decide), hdisj 1 3 (by decide)⟩,
       hdisj 2 3 (by decide)⟩
  have hsum_le : (U 0).card + (U 1).card + (U 2).card + (U 3).card ≤ V.card := by
    have hsub : U 0 ∪ U 1 ∪ U 2 ∪ U 3 ⊆ V :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset (hU 0) (hU 1)) (hU 2)) (hU 3)
    calc (U 0).card + (U 1).card + (U 2).card + (U 3).card
        = (U 0 ∪ U 1 ∪ U 2 ∪ U 3).card := by
            rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
                Finset.card_union_of_disjoint hd01]
      _ ≤ V.card := Finset.card_le_card hsub
  zify
  have h01Z : (G.card : ℤ) ≤ (U 0).card * (U 1).card := by exact_mod_cast h01
  have h02Z : (G.card : ℤ) ≤ (U 0).card * (U 2).card := by exact_mod_cast h02
  have h03Z : (G.card : ℤ) ≤ (U 0).card * (U 3).card := by exact_mod_cast h03
  have h12Z : (G.card : ℤ) ≤ (U 1).card * (U 2).card := by exact_mod_cast h12
  have h13Z : (G.card : ℤ) ≤ (U 1).card * (U 3).card := by exact_mod_cast h13
  have h23Z : (G.card : ℤ) ≤ (U 2).card * (U 3).card := by exact_mod_cast h23
  have hsumZ : ((U 0).card : ℤ) + (U 1).card + (U 2).card + (U 3).card ≤ V.card := by exact_mod_cast hsum_le
  have hsq : (((U 0).card : ℤ) + (U 1).card + (U 2).card + (U 3).card) ^ 2 ≤ (V.card : ℤ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (((U 0).card : ℤ) - (U 1).card), sq_nonneg (((U 0).card : ℤ) - (U 2).card),
    sq_nonneg (((U 0).card : ℤ) - (U 3).card), sq_nonneg (((U 1).card : ℤ) - (U 2).card),
    sq_nonneg (((U 1).card : ℤ) - (U 3).card), sq_nonneg (((U 2).card : ℤ) - (U 3).card)]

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
  ∀ K : ℕ, 1 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 16 → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ Gdir : Finset (AffineSubspace ℝ ℝ²),
    16 * Gdir.card ≤ V.card ^ 2 →
    (∀ L ∈ Gdir, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i, p ∈ L) ∧
      HasSlopeSign σ L ∧
      ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
    (Gdir.card : ℝ) < (ε / 2) * (V.card : ℝ) ^ 2

/-- Positive-slope oblique lines (`1 ≤ K`, `0 < ε ≤ 1 / 16`, `16 * Gpos.card ≤ V.card ^ 2`). -/
def H1 : Prop := DirStep 1

/-- Negative-slope oblique lines (`1 ≤ K`, `0 < ε ≤ 1 / 16`, `16 * Gneg.card ≤ V.card ^ 2`). -/
def H2 : Prop := DirStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 _ _ K ε hε
  by_cases hK : 1 ≤ K
  · by_cases hε_le : ε ≤ 1 / 16
    · obtain ⟨N₁, hN₁⟩ := h1 K hK ε hε hε_le
      obtain ⟨N₂, hN₂⟩ := h2 K hK ε hε hε_le
      refine ⟨max N₁ N₂, ?_⟩
      intro V B hV hVB h5 hB2 χ U hU hUdisj hUw G hG
      have h16G : 16 * G.card ≤ V.card ^ 2 :=
        sixteen_mul_card_le_sq hU hUdisj (fun L hL => ⟨(hG L hL).1, (hG L hL).2.1⟩)
      let Gpos := G.filter (fun L => HasSlopeSign 1 L)
      let Gneg := G.filter (fun L => HasSlopeSign (-1) L)
      have hcov : G ⊆ Gpos ∪ Gneg := by
        intro L hL
        obtain ⟨⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq⟩, _⟩, _, hob⟩ := hG L hL
        have hp₁L : p₁ ∈ L := hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂
        have hp₂L : p₂ ∈ L := hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂
        obtain ⟨h0, h1'⟩ := hob p₁ hp₁ p₂ hp₂ hp₁L hp₂L hne
        simp only [Finset.mem_union, Gpos, Gneg, Finset.mem_filter]
        rcases oblique_slope_dichotomy hLeq.symm h0 h1' with hp | hng
        · left; exact ⟨hL, hp⟩
        · right; exact ⟨hL, hng⟩
      have hcard_le : (G.card : ℝ) ≤ (Gpos.card : ℝ) + (Gneg.card : ℝ) := by
        have hN : G.card ≤ Gpos.card + Gneg.card :=
          le_trans (Finset.card_le_card hcov) (Finset.card_union_le Gpos Gneg)
        exact_mod_cast hN
      have hpos_lt : (Gpos.card : ℝ) < (ε / 2) * (V.card : ℝ) ^ 2 := by
        apply hN₁ V B (le_trans (le_max_left N₁ N₂) hV) hVB h5 hB2 χ U hU hUdisj hUw Gpos
        · exact le_trans (Nat.mul_le_mul_left 16 (Finset.card_le_card (Finset.filter_subset _ _))) h16G
        · intro L hL
          have hLG := (Finset.mem_filter.mp hL).1
          exact ⟨(hG L hLG).1, (hG L hLG).2.1, (Finset.mem_filter.mp hL).2, (hG L hLG).2.2⟩
      have hneg_lt : (Gneg.card : ℝ) < (ε / 2) * (V.card : ℝ) ^ 2 := by
        apply hN₂ V B (le_trans (le_max_right N₁ N₂) hV) hVB h5 hB2 χ U hU hUdisj hUw Gneg
        · exact le_trans (Nat.mul_le_mul_left 16 (Finset.card_le_card (Finset.filter_subset _ _))) h16G
        · intro L hL
          have hLG := (Finset.mem_filter.mp hL).1
          exact ⟨(hG L hLG).1, (hG L hLG).2.1, (Finset.mem_filter.mp hL).2, (hG L hLG).2.2⟩
      linarith
    · refine ⟨1, ?_⟩
      intro V B hV _ _ _ χ U hU hUdisj _ G hG
      have h16G : 16 * G.card ≤ V.card ^ 2 :=
        sixteen_mul_card_le_sq hU hUdisj (fun L hL => ⟨(hG L hL).1, (hG L hL).2.1⟩)
      have h16R : (16 : ℝ) * (G.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast h16G
      have hV1 : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV
      have hV2 : (0 : ℝ) < (V.card : ℝ) ^ 2 := by positivity
      have hε_gt : 1 / 16 < ε := lt_of_not_ge hε_le
      nlinarith
  · refine ⟨1, ?_⟩
    intro V B hV _ _ hB2 χ U _ _ hUw G hG
    have hK0 : K = 0 := by omega
    rw [hK0, zero_mul] at hB2
    have hB0 : B.card = 0 := by
      by_contra hne
      have : 1 ≤ B.card ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hne)
      omega
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
    have hGempty : G = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro L hL
      obtain ⟨p, hpU, _⟩ := (hG L hL).2.1 0
      obtain ⟨w, hw, _⟩ := hUw 0 p hpU
      have : w 0 ∈ B := (hw 0).1
      rw [hBempty] at this
      exact Finset.notMem_empty _ this
    rw [hGempty, Finset.card_empty, Nat.cast_zero]
    have hV1 : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV
    positivity

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
