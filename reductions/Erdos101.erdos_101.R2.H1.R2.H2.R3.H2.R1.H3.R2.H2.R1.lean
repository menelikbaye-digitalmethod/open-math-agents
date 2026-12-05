import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R2

-- Reduction Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R1.H3.R2.H2.R1 of step Erdos101.erdos_101.R2.H1.R2.H2.R3.H2.R1.H3.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R2_H2_R1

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

private lemma card_lines_le_mul {X Y : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint X Y)
    (hspan : ∀ L ∈ A, ∃ p₁ p₂ : ℝ², p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂])
    (hX : ∀ L ∈ A, (X.filter (fun p => p ∈ L)).Nonempty)
    (hY : ∀ L ∈ A, (Y.filter (fun p => p ∈ L)).Nonempty) :
    A.card ≤ X.card * Y.card := by
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L =>
    if h : L ∈ A then ((hX L h).choose, (hY L h).choose) else (0, 0)
  have hf_mem : ∀ L ∈ A, f L ∈ X ×ˢ Y := by
    intro L hL
    dsimp [f]; rw [dif_pos hL]
    exact Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp (hX L hL).choose_spec).1,
       (Finset.mem_filter.mp (hY L hL).choose_spec).1⟩
  have hf_inj : Set.InjOn f A := by
    intro L₁ hL₁ L₂ hL₂ hfeq
    rw [Finset.mem_coe] at hL₁ hL₂
    dsimp [f] at hfeq
    rw [dif_pos hL₁, dif_pos hL₂] at hfeq
    obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj hfeq
    set x₁ := (hX L₁ hL₁).choose
    set y₁ := (hY L₁ hL₁).choose
    have hx₁X : x₁ ∈ X := (Finset.mem_filter.mp (hX L₁ hL₁).choose_spec).1
    have hx₁L : x₁ ∈ L₁ := (Finset.mem_filter.mp (hX L₁ hL₁).choose_spec).2
    have hy₁Y : y₁ ∈ Y := (Finset.mem_filter.mp (hY L₁ hL₁).choose_spec).1
    have hy₁L : y₁ ∈ L₁ := (Finset.mem_filter.mp (hY L₁ hL₁).choose_spec).2
    have hx₁L₂ : x₁ ∈ L₂ := hx_eq ▸ (Finset.mem_filter.mp (hX L₂ hL₂).choose_spec).2
    have hy₁L₂ : y₁ ∈ L₂ := hy_eq ▸ (Finset.mem_filter.mp (hY L₂ hL₂).choose_spec).2
    have hxy : x₁ ≠ y₁ := fun h => Finset.disjoint_left.mp hdisj hx₁X (h ▸ hy₁Y)
    obtain ⟨p₁, p₂, -, hL₁eq⟩ := hspan L₁ hL₁
    obtain ⟨q₁, q₂, -, hL₂eq⟩ := hspan L₂ hL₂
    have h1 := line_eq_of_mem_pair hxy (hL₁eq ▸ hx₁L) (hL₁eq ▸ hy₁L)
    have h2 := line_eq_of_mem_pair hxy (hL₂eq ▸ hx₁L₂) (hL₂eq ▸ hy₁L₂)
    exact hL₁eq.trans (h1.symm.trans (h2.trans hL₂eq.symm))
  calc A.card ≤ (X ×ˢ Y).card := Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ = X.card * Y.card := Finset.card_product X Y

private lemma sixteen_mul_card_le_sq {S V0 V1 V2 V3 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hV0 : V0 ⊆ S) (hV1 : V1 ⊆ S) (hV2 : V2 ⊆ S) (hV3 : V3 ⊆ S)
    (hd01 : Disjoint V0 V1) (hd02 : Disjoint V0 V2) (hd03 : Disjoint V0 V3)
    (hd12 : Disjoint V1 V2) (hd13 : Disjoint V1 V3) (hd23 : Disjoint V2 V3)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1) :
    16 * A.card ≤ S.card ^ 2 := by
  have hspan : ∀ L ∈ A, ∃ p₁ p₂ : ℝ², p₁ ≠ p₂ ∧ L = line[ℝ, p₁, p₂] := by
    intro L hL
    obtain ⟨⟨⟨p₁, _, p₂, _, hne, hLeq⟩, _⟩, -⟩ := hA L hL
    exact ⟨p₁, p₂, hne, hLeq.symm⟩
  have hne0 : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)).Nonempty :=
    fun L hL => Finset.card_pos.mp (by rw [(hA L hL).2.1]; omega)
  have hne1 : ∀ L ∈ A, (V1.filter (fun p => p ∈ L)).Nonempty :=
    fun L hL => Finset.card_pos.mp (by rw [(hA L hL).2.2.1]; omega)
  have hne2 : ∀ L ∈ A, (V2.filter (fun p => p ∈ L)).Nonempty :=
    fun L hL => Finset.card_pos.mp (by rw [(hA L hL).2.2.2.1]; omega)
  have hne3 : ∀ L ∈ A, (V3.filter (fun p => p ∈ L)).Nonempty :=
    fun L hL => Finset.card_pos.mp (by rw [(hA L hL).2.2.2.2]; omega)
  have h01 := card_lines_le_mul hd01 hspan hne0 hne1
  have h02 := card_lines_le_mul hd02 hspan hne0 hne2
  have h03 := card_lines_le_mul hd03 hspan hne0 hne3
  have h12 := card_lines_le_mul hd12 hspan hne1 hne2
  have h13 := card_lines_le_mul hd13 hspan hne1 hne3
  have h23 := card_lines_le_mul hd23 hspan hne2 hne3
  have hsum_le : V0.card + V1.card + V2.card + V3.card ≤ S.card := by
    have hd012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have hd0123 : Disjoint (V0 ∪ V1 ∪ V2) V3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
    have hsub : V0 ∪ V1 ∪ V2 ∪ V3 ⊆ S :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hV0 hV1) hV2) hV3
    calc V0.card + V1.card + V2.card + V3.card
        = (V0 ∪ V1 ∪ V2 ∪ V3).card := by
            rw [Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
                Finset.card_union_of_disjoint hd01]
      _ ≤ S.card := Finset.card_le_card hsub
  zify
  have h01Z : (A.card : ℤ) ≤ V0.card * V1.card := by exact_mod_cast h01
  have h02Z : (A.card : ℤ) ≤ V0.card * V2.card := by exact_mod_cast h02
  have h03Z : (A.card : ℤ) ≤ V0.card * V3.card := by exact_mod_cast h03
  have h12Z : (A.card : ℤ) ≤ V1.card * V2.card := by exact_mod_cast h12
  have h13Z : (A.card : ℤ) ≤ V1.card * V3.card := by exact_mod_cast h13
  have h23Z : (A.card : ℤ) ≤ V2.card * V3.card := by exact_mod_cast h23
  have hsumZ : (V0.card : ℤ) + V1.card + V2.card + V3.card ≤ S.card := by exact_mod_cast hsum_le
  have hsq : ((V0.card : ℤ) + V1.card + V2.card + V3.card) ^ 2 ≤ (S.card : ℤ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg ((V0.card : ℤ) - V1.card), sq_nonneg ((V0.card : ℤ) - V2.card),
    sq_nonneg ((V0.card : ℤ) - V3.card), sq_nonneg ((V1.card : ℤ) - V2.card),
    sq_nonneg ((V1.card : ℤ) - V3.card), sq_nonneg ((V2.card : ℤ) - V3.card)]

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
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 16 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ Adir : Finset (AffineSubspace ℝ ℝ²), (ρ / 2) * (S.card : ℝ) ^ 2 ≤ Adir.card →
        16 * Adir.card ≤ S.card ^ 2 →
        (∀ L ∈ Adir, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          HasSlopeSign σ L ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ Adir, ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        ∃ B ⊆ Adir, η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y →
                  z = (1 - t2) • x + t2 • w2 →
                  z = (1 - t3) • w3 + t3 • y →
                  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

/-- Positive-slope oblique branch with `0 < ρ ≤ 1 / 16`, `16 * Adir.card ≤ S.card ^ 2`, and density `ρ / 2`. -/
def H1 : Prop := DirStep 1

/-- Negative-slope oblique branch with `0 < ρ ≤ 1 / 16`, `16 * Adir.card ≤ S.card ^ 2`, and density `ρ / 2`. -/
def H2 : Prop := DirStep (-1)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R2.H2 := by
  intro h1 h2 ρ hρ
  by_cases hρ_le : ρ ≤ 1 / 16
  · obtain ⟨k₁, η₁, hη₁, N₁, hN₁⟩ := h1 ρ hρ hρ_le
    obtain ⟨k₂, η₂, hη₂, N₂, hN₂⟩ := h2 ρ hρ hρ_le
    refine ⟨max k₁ k₂, min η₁ η₂, lt_min hη₁ hη₂, max N₁ N₂, ?_⟩
    intro S hS h5 hSG V0 V1 V2 V3 hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
      hc0 hc1 hc2 hc3 A' hA'c hA' hA'ob
    have h16A : 16 * A'.card ≤ S.card ^ 2 :=
      sixteen_mul_card_le_sq hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23 hA'
    let Apos := A'.filter (fun L => HasSlopeSign 1 L)
    let Aneg := A'.filter (fun L => HasSlopeSign (-1) L)
    have hcov : A' ⊆ Apos ∪ Aneg := by
      intro L hL
      obtain ⟨⟨⟨p₁, hp₁, p₂, hp₂, hne, hLeq⟩, _⟩, -⟩ := hA' L hL
      have hp₁L : p₁ ∈ L := hLeq ▸ left_mem_affineSpan_pair ℝ p₁ p₂
      have hp₂L : p₂ ∈ L := hLeq ▸ right_mem_affineSpan_pair ℝ p₁ p₂
      obtain ⟨h0, h1'⟩ := hA'ob L hL p₁ hp₁ p₂ hp₂ hp₁L hp₂L hne
      simp only [Finset.mem_union, Apos, Aneg, Finset.mem_filter]
      rcases oblique_slope_dichotomy hLeq.symm h0 h1' with hp | hng
      · left; exact ⟨hL, hp⟩
      · right; exact ⟨hL, hng⟩
    have hsum : (A'.card : ℝ) ≤ (Apos.card : ℝ) + (Aneg.card : ℝ) := by
      have hN : A'.card ≤ Apos.card + Aneg.card :=
        le_trans (Finset.card_le_card hcov) (Finset.card_union_le Apos Aneg)
      exact_mod_cast hN
    have hN1S : N₁ ≤ S.card := le_trans (le_max_left N₁ N₂) hS
    have hN2S : N₂ ≤ S.card := le_trans (le_max_right N₁ N₂) hS
    have hpos_sub : Apos ⊆ A' := Finset.filter_subset _ _
    have hneg_sub : Aneg ⊆ A' := Finset.filter_subset _ _
    by_cases hpos_big : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (Apos.card : ℝ)
    · have h16pos : 16 * Apos.card ≤ S.card ^ 2 :=
        le_trans (Nat.mul_le_mul_left 16 (Finset.card_le_card hpos_sub)) h16A
      obtain ⟨B, hBpos, hBcard, K, hKcard, hB⟩ :=
        hN₁ S hN1S h5 hSG V0 V1 V2 V3 hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
          hc0 hc1 hc2 hc3 Apos hpos_big h16pos
          (fun L hL => by
            have hLA := (Finset.mem_filter.mp hL).1
            obtain ⟨h4, hv0, hv1, hv2, hv3⟩ := hA' L hLA
            exact ⟨h4, (Finset.mem_filter.mp hL).2, hv0, hv1, hv2, hv3⟩)
          (fun L hL => hA'ob L (hpos_sub hL))
      refine ⟨B, Finset.Subset.trans hBpos hpos_sub, ?_, K, le_trans hKcard (le_max_left k₁ k₂), hB⟩
      have hmin : min η₁ η₂ ≤ η₁ := min_le_left η₁ η₂
      have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
      nlinarith
    · have hneg_big : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (Aneg.card : ℝ) := by linarith
      have h16neg : 16 * Aneg.card ≤ S.card ^ 2 :=
        le_trans (Nat.mul_le_mul_left 16 (Finset.card_le_card hneg_sub)) h16A
      obtain ⟨B, hBneg, hBcard, K, hKcard, hB⟩ :=
        hN₂ S hN2S h5 hSG V0 V1 V2 V3 hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
          hc0 hc1 hc2 hc3 Aneg hneg_big h16neg
          (fun L hL => by
            have hLA := (Finset.mem_filter.mp hL).1
            obtain ⟨h4, hv0, hv1, hv2, hv3⟩ := hA' L hLA
            exact ⟨h4, (Finset.mem_filter.mp hL).2, hv0, hv1, hv2, hv3⟩)
          (fun L hL => hA'ob L (hneg_sub hL))
      refine ⟨B, Finset.Subset.trans hBneg hneg_sub, ?_, K, le_trans hKcard (le_max_right k₁ k₂), hB⟩
      have hmin : min η₁ η₂ ≤ η₂ := min_le_right η₁ η₂
      have hS2 : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := by positivity
      nlinarith
  · refine ⟨0, 1, by norm_num, 1, ?_⟩
    intro S hS _ _ V0 V1 V2 V3 hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23
      _ _ _ _ A' hA'c hA' _
    have h16A : 16 * A'.card ≤ S.card ^ 2 :=
      sixteen_mul_card_le_sq hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23 hA'
    have h16R : (16 : ℝ) * (A'.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by exact_mod_cast h16A
    have hS1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
    have hS2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
    have hρ_gt : 1 / 16 < ρ := lt_of_not_ge hρ_le
    exfalso
    nlinarith

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R2_H2_R1
