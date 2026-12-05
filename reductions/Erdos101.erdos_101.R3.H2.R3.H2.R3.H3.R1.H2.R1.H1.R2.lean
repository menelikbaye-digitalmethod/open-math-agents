import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1

/-! Reduction upgrading five-edge-clean plus rich-sixth-edge diamonds to complete clean K4 cliques.
H1 bounds tip pairs (y, z) whose joining line hits B or hosts a witness collision.
H2 isolates the symmetric K4 clique bound where all four triangles lie in the clean family. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Bad sixth-edge pairs (y, z) in V = T \ B hitting B or hosting a witness collision. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²),
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
    let V := T \ B
    ((V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧
      ((∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2]) ∨
       (∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
         ¬ Disjoint (W p) (W q))))).card ≤ 260 * V.card * B.card

/-- Complete clean K4 clique bound where all four triangles belong to the clean family. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        let V := T \ B
        let L (v x : ℝ²) := V.filter (fun y => {v,x,y} ∈ Δ)
        let K4 (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz =>
          {v,yz.1,yz.2} ∈ Δ ∧ {x,yz.1,yz.2} ∈ Δ)
        2 * c^2 * (∑ v ∈ V, ∑ x ∈ V, (K4 v x).card) ≤ T.card^4

lemma ne_of_triple_card_eq_three {a b c : ℝ²} (h : ({a, b, c} : Finset ℝ²).card = 3) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hsub : ({a, a, c} : Finset ℝ²) ⊆ {a, c} := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢; tauto
    have hle := (card_le_card hsub).trans card_le_two
    omega
  · rintro rfl
    have hsub : ({a, b, a} : Finset ℝ²) ⊆ {a, b} := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢; tauto
    have hle := (card_le_card hsub).trans card_le_two
    omega
  · rintro rfl
    have hsub : ({a, b, b} : Finset ℝ²) ⊆ {a, b} := by
      intro u hu; simp only [mem_insert, mem_singleton] at hu ⊢; tauto
    have hle := (card_le_card hsub).trans card_le_two
    omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 c C hc
  obtain ⟨K, N₀, hK4⟩ := h2 c C hc
  let M := 1040 * c ^ 2
  refine ⟨K, max N₀ (max (32 * c ^ 2) (M ^ 2 * C + 1)), ?_⟩
  intro T B hN hcap hmel hBT hsize hord W hW
  let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  let V := T \ B
  let L (v x : ℝ²) := V.filter (fun y => {v, x, y} ∈ Δ)
  let E (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz => Disjoint (W yz.1) (W yz.2))
  let S (v x : ℝ²) := (E v x).filter (fun yz => line[ℝ, yz.1, yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let K4 (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz =>
    {v, yz.1, yz.2} ∈ Δ ∧ {x, yz.1, yz.2} ∈ Δ)
  let Deg (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz =>
    Collinear ℝ ({v, yz.1, yz.2} : Set ℝ²) ∨ Collinear ℝ ({x, yz.1, yz.2} : Set ℝ²))
  let Bad := (V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧
    ((∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2]) ∨
     (∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
       ¬ Disjoint (W p) (W q))))
  have hK4_bound : 2 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (K4 v x).card) ≤ T.card ^ 4 :=
    hK4 T B (by omega) hcap hmel hBT hsize hord W hW
  have hBad_bound : Bad.card ≤ 260 * V.card * B.card :=
    h1 T B W hcap hBT hW
  have hV_le : V.card ≤ T.card := card_le_card sdiff_subset
  have hcover : ∀ v ∈ V, ∀ x ∈ V, S v x ⊆ K4 v x ∪ Deg v x ∪ Bad := by
    intro v hv x hx yz hyz
    obtain ⟨hE, hrich⟩ := mem_filter.mp hyz
    obtain ⟨hLL, hdisj⟩ := mem_filter.mp hE
    obtain ⟨hyL, hzL⟩ := mem_product.mp hLL
    obtain ⟨hyV, hvxy⟩ := mem_filter.mp hyL
    obtain ⟨hzV, hvxz⟩ := mem_filter.mp hzL
    by_cases hdeg : Collinear ℝ ({v, yz.1, yz.2} : Set ℝ²) ∨ Collinear ℝ ({x, yz.1, yz.2} : Set ℝ²)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hLL, hdeg⟩))
    · push Not at hdeg
      obtain ⟨hnc_vyz, hnc_xyz⟩ := hdeg
      have hyne : yz.1 ≠ yz.2 := by
        intro heq
        have h0 : W yz.1 = ∅ := disjoint_self.mp (heq ▸ hdisj)
        have h4 := (hW yz.1 hyV).1
        simp [h0] at h4
      by_cases hbad : (∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2]) ∨
          (∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
            ¬ Disjoint (W p) (W q))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hyV, hzV⟩, hyne, hbad⟩)
      · push Not at hbad
        obtain ⟨hnoB, hWok⟩ := hbad
        have hmem_vxy := mem_filter.mp hvxy
        have hmem_vxz := mem_filter.mp hvxz
        have hne_vxy := ne_of_triple_card_eq_three (mem_powersetCard.mp hmem_vxy.1).2
        have hne_vxz := ne_of_triple_card_eq_three (mem_powersetCard.mp hmem_vxz.1).2
        have h_yz_edge : line[ℝ, yz.1, yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, yz.1, yz.2]) ∧
            (∀ p ∈ V, ∀ q ∈ V, p ≠ q → p ∈ line[ℝ, yz.1, yz.2] → q ∈ line[ℝ, yz.1, yz.2] →
              Disjoint (W p) (W q)) := ⟨hrich, hnoB, hWok⟩
        have h_vyz : {v, yz.1, yz.2} ∈ Δ := by
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
          · intro u hu
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · exact card_eq_three.mpr ⟨v, yz.1, yz.2, hne_vxy.2.1, hne_vxz.2.1, hyne, rfl⟩
          · simpa only [coe_insert, coe_singleton] using hnc_vyz
          · intro a ha b hb hab
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact hmem_vxy.2.2 _ (by simp) _ (by simp) hab
            · exact hmem_vxz.2.2 _ (by simp) _ (by simp) hab
            · exact hmem_vxy.2.2 _ (by simp) _ (by simp) hab
            · exact absurd rfl hab
            · exact h_yz_edge
            · exact hmem_vxz.2.2 _ (by simp) _ (by simp) hab
            · simpa only [Set.pair_comm yz.2 yz.1] using h_yz_edge
            · exact absurd rfl hab
        have h_xyz : {x, yz.1, yz.2} ∈ Δ := by
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
          · intro u hu
            simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> assumption
          · exact card_eq_three.mpr ⟨x, yz.1, yz.2, hne_vxy.2.2, hne_vxz.2.2, hyne, rfl⟩
          · simpa only [coe_insert, coe_singleton] using hnc_xyz
          · intro a ha b hb hab
            simp only [mem_insert, mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact hmem_vxy.2.2 _ (by simp) _ (by simp) hab
            · exact hmem_vxz.2.2 _ (by simp) _ (by simp) hab
            · exact hmem_vxy.2.2 _ (by simp) _ (by simp) hab
            · exact absurd rfl hab
            · exact h_yz_edge
            · exact hmem_vxz.2.2 _ (by simp) _ (by simp) hab
            · simpa only [Set.pair_comm yz.2 yz.1] using h_yz_edge
            · exact absurd rfl hab
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hLL, h_vyz, h_xyz⟩))
  have hDeg_bound : ∀ v ∈ V, ∀ x ∈ V, (Deg v x).card ≤ 8 * T.card := by
    intro v _ x _
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := L v x)
      (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)]
    calc ∑ y ∈ L v x, ((Deg v x).filter (fun p => p.1 = y)).card
        ≤ ∑ _ ∈ L v x, 8 := by
          apply sum_le_sum
          intro y hy
          have hy_tri := (mem_filter.mp hy).2
          have hne := ne_of_triple_card_eq_three (mem_powersetCard.mp (mem_filter.mp hy_tri).1).2
          have hinj : Set.InjOn Prod.snd (((Deg v x).filter (fun p => p.1 = y) : Finset _) : Set (ℝ² × ℝ²)) := by
            intro p hp q hq heq
            exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) heq
          rw [← card_image_of_injOn hinj]
          have hsub : ((Deg v x).filter (fun p => p.1 = y)).image Prod.snd ⊆
              T.filter (fun q => q ∈ line[ℝ, v, y]) ∪ T.filter (fun q => q ∈ line[ℝ, x, y]) := by
            intro z hz
            obtain ⟨⟨y', z⟩, hp, rfl⟩ := mem_image.mp hz
            obtain ⟨hD, hy'⟩ := mem_filter.mp hp
            dsimp only at hy'
            subst hy'
            obtain ⟨hLL, hcol⟩ := mem_filter.mp hD
            have hzT : z ∈ T := (mem_sdiff.mp (mem_filter.mp (mem_product.mp hLL).2).1).1
            rcases hcol with hcv | hcx
            · exact mem_union_left _ (mem_filter.mpr ⟨hzT,
                hcv.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne.2.1⟩)
            · exact mem_union_right _ (mem_filter.mpr ⟨hzT,
                hcx.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne.2.2⟩)
          calc (((Deg v x).filter (fun p => p.1 = y)).image Prod.snd).card
              ≤ (T.filter (fun q => q ∈ line[ℝ, v, y]) ∪ T.filter (fun q => q ∈ line[ℝ, x, y])).card :=
                card_le_card hsub
            _ ≤ (T.filter (fun q => q ∈ line[ℝ, v, y])).card +
                (T.filter (fun q => q ∈ line[ℝ, x, y])).card := card_union_le _ _
            _ ≤ 4 + 4 := Nat.add_le_add
                (OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1.line_cap T hcap v y)
                (OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1.line_cap T hcap x y)
            _ = 8 := rfl
      _ = (L v x).card * 8 := by simp
      _ ≤ V.card * 8 := Nat.mul_le_mul_right 8 (card_le_card (filter_subset _ _))
      _ ≤ 8 * T.card := by nlinarith
  have hS_le : ∀ v ∈ V, ∀ x ∈ V, (S v x).card ≤ (K4 v x).card + (Deg v x).card + Bad.card := by
    intro v hv x hx
    calc (S v x).card
        ≤ (K4 v x ∪ Deg v x ∪ Bad).card := card_le_card (hcover v hv x hx)
      _ ≤ (K4 v x ∪ Deg v x).card + Bad.card := card_union_le _ _
      _ ≤ (K4 v x).card + (Deg v x).card + Bad.card :=
          Nat.add_le_add_right (card_union_le _ _) _
  have hsum_le :
      ∑ v ∈ V, ∑ x ∈ V, (S v x).card ≤
      (∑ v ∈ V, ∑ x ∈ V, (K4 v x).card) +
      (∑ v ∈ V, ∑ x ∈ V, (Deg v x).card) +
      (∑ _ ∈ V, ∑ _ ∈ V, Bad.card) := by
    calc ∑ v ∈ V, ∑ x ∈ V, (S v x).card
        ≤ ∑ v ∈ V, ∑ x ∈ V, ((K4 v x).card + (Deg v x).card + Bad.card) :=
          sum_le_sum fun v hv => sum_le_sum fun x hx => hS_le v hv x hx
      _ = _ := by simp only [sum_add_distrib]
  have hDeg_sum : ∑ v ∈ V, ∑ x ∈ V, (Deg v x).card ≤ 8 * T.card ^ 3 := by
    calc ∑ v ∈ V, ∑ x ∈ V, (Deg v x).card
        ≤ ∑ _ ∈ V, ∑ _ ∈ V, (8 * T.card) :=
          sum_le_sum fun v hv => sum_le_sum fun x hx => hDeg_bound v hv x hx
      _ = V.card * (V.card * (8 * T.card)) := by simp
      _ ≤ T.card * (T.card * (8 * T.card)) := by gcongr
      _ = 8 * T.card ^ 3 := by ring
  have hBad_sum : (∑ _ ∈ V, ∑ _ ∈ V, Bad.card) ≤ 260 * T.card ^ 3 * B.card := by
    calc (∑ _ ∈ V, ∑ _ ∈ V, Bad.card)
        = V.card * (V.card * Bad.card) := by simp
      _ ≤ V.card * (V.card * (260 * V.card * B.card)) := by gcongr
      _ ≤ T.card * (T.card * (260 * T.card * B.card)) := by gcongr
      _ = 260 * T.card ^ 3 * B.card := by ring
  have hM_small : M * B.card ≤ T.card := by
    by_contra! hbig
    have h1' := Nat.pow_le_pow_left hbig.le 2
    have h2' := Nat.mul_le_mul_left (M ^ 2) hsize
    have h3' : M ^ 2 * C < T.card := by omega
    have h4' := Nat.mul_lt_mul_of_pos_right h3' (by omega : 0 < T.card)
    nlinarith
  have hDeg_term : 4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (Deg v x).card) ≤ T.card ^ 4 := by
    calc 4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (Deg v x).card)
        ≤ 4 * c ^ 2 * (8 * T.card ^ 3) := Nat.mul_le_mul_left _ hDeg_sum
      _ = (32 * c ^ 2) * T.card ^ 3 := by ring
      _ ≤ T.card * T.card ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = T.card ^ 4 := by ring
  have hBad_term : 4 * c ^ 2 * (∑ _ ∈ V, ∑ _ ∈ V, Bad.card) ≤ T.card ^ 4 := by
    calc 4 * c ^ 2 * (∑ _ ∈ V, ∑ _ ∈ V, Bad.card)
        ≤ 4 * c ^ 2 * (260 * T.card ^ 3 * B.card) := Nat.mul_le_mul_left _ hBad_sum
      _ = (M * B.card) * T.card ^ 3 := by dsimp [M]; ring
      _ ≤ T.card * T.card ^ 3 := Nat.mul_le_mul_right _ hM_small
      _ = T.card ^ 4 := by ring
  have h4 : 4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (S v x).card) ≤ 4 * T.card ^ 4 := by
    calc 4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (S v x).card)
        ≤ 4 * c ^ 2 * ((∑ v ∈ V, ∑ x ∈ V, (K4 v x).card) +
            (∑ v ∈ V, ∑ x ∈ V, (Deg v x).card) +
            (∑ _ ∈ V, ∑ _ ∈ V, Bad.card)) := Nat.mul_le_mul_left _ hsum_le
      _ = 2 * (2 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (K4 v x).card)) +
          4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (Deg v x).card) +
          4 * c ^ 2 * (∑ _ ∈ V, ∑ _ ∈ V, Bad.card) := by ring
      _ ≤ 2 * T.card ^ 4 + T.card ^ 4 + T.card ^ 4 := by linarith
      _ = 4 * T.card ^ 4 := by ring
  change c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (S v x).card) ≤ T.card ^ 4
  have h4' : 4 * (c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (S v x).card)) ≤ 4 * T.card ^ 4 := by
    calc 4 * (c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (S v x).card))
        = 4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (S v x).card) := by ring
      _ ≤ 4 * T.card ^ 4 := h4
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2
