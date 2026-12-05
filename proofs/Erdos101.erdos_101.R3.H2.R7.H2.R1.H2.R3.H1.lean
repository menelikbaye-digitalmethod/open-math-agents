import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3

open EuclideanGeometry

theorem OMAl3_line (U : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (p q : ℝ²) (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  obtain ⟨⟨p', hp', q', hq', hne, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ {p, q, p', q'} := collinear_insert_insert_of_mem_affineSpan_pair hp hq
  have h1 : line[ℝ, p', q'] = affineSpan ℝ {p, q, p', q'} :=
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hne
  rw [h1]
  exact (hcol.affineSpan_eq_of_ne (by simp) (by simp) hpq).symm

open scoped Classical in
theorem OMAl3_two (T B U : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hU : U ⊆ T \ B) (a b : ℝ²) (ha : a ∈ B) (hb : b ∈ B) (hab : a ≠ b) :
    (U.filter (fun x => x ∈ line[ℝ, a, b])).card ≤ 2 := by
  by_contra hcon
  rw [not_le, Finset.two_lt_card_iff] at hcon
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := hcon
  obtain ⟨hxU, hxl⟩ := Finset.mem_filter.1 hx
  obtain ⟨hyU, hyl⟩ := Finset.mem_filter.1 hy
  obtain ⟨hzU, hzl⟩ := Finset.mem_filter.1 hz
  have hxT := Finset.mem_sdiff.1 (hU hxU)
  have hyT := Finset.mem_sdiff.1 (hU hyU)
  have hzT := Finset.mem_sdiff.1 (hU hzU)
  have hcol : Collinear ℝ ({x, y, z, a, b} : Set ℝ²) :=
    collinear_insert_insert_insert_of_mem_affineSpan_pair hxl hyl hzl
  have hset : (({x, y, z, a, b} : Finset ℝ²) : Set ℝ²) = ({x, y, z, a, b} : Set ℝ²) := by
    push_cast
    rfl
  have hcard : ({x, y, z, a, b} : Finset ℝ²).card = 5 := by
    have hxa : x ≠ a := fun h => hxT.2 (h ▸ ha)
    have hxb : x ≠ b := fun h => hxT.2 (h ▸ hb)
    have hya : y ≠ a := fun h => hyT.2 (h ▸ ha)
    have hyb : y ≠ b := fun h => hyT.2 (h ▸ hb)
    have hza : z ≠ a := fun h => hzT.2 (h ▸ ha)
    have hzb : z ≠ b := fun h => hzT.2 (h ▸ hb)
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hxa, hxb]),
      Finset.card_insert_of_notMem (by simp [hyz, hya, hyb]),
      Finset.card_insert_of_notMem (by simp [hza, hzb]),
      Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  refine hT (({x, y, z, a, b} : Finset ℝ²) : Set ℝ²) ?_ (Finset.finite_toSet _) ?_ ?_
  · intro w hw
    rw [Finset.mem_coe] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hxT.1
    · exact hyT.1
    · exact hzT.1
    · exact hBT ha
    · exact hBT hb
  · rw [Set.ncard_coe_finset, hcard]
  · rw [hset]; exact hcol

open scoped Classical in
theorem OMAl3_main (T B U : Finset ℝ²) (hT : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hU : U ⊆ T \ B) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
        p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c])).card ≤ 4 * B.card ^ 3 := by
  have hsub : A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ≠ q ∧ p ∈ L ∧ q ∈ L ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
        p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c]) ⊆
      ((B ×ˢ B ×ˢ B).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2)).biUnion (fun t =>
        ((U.filter (fun x => x ∈ line[ℝ, t.1, t.2.1])) ×ˢ
          (U.filter (fun x => x ∈ line[ℝ, t.1, t.2.2]))).image
            (fun z => line[ℝ, z.1, z.2])) := by
    intro L hL
    obtain ⟨hLA, p, hp, q, hq, hpq, hpL, hqL, a, ha, b, hb, c, hc, hab, hac, hpab, hqac⟩ :=
      Finset.mem_filter.1 hL
    rw [Finset.mem_biUnion]
    refine ⟨(a, b, c), ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_product.2 ⟨ha, Finset.mem_product.2 ⟨hb, hc⟩⟩, hab, hac⟩
    · rw [Finset.mem_image]
      refine ⟨(p, q), ?_, ?_⟩
      · rw [Finset.mem_product]
        exact ⟨Finset.mem_filter.2 ⟨hp, hpab⟩, Finset.mem_filter.2 ⟨hq, hqac⟩⟩
      · exact (OMAl3_line U L (hA L hLA) p q hpL hqL hpq).symm
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_biUnion_le_card_mul _ _ 4 ?_).trans ?_
  · intro t ht
    obtain ⟨htB, h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨hta, htbc⟩ := Finset.mem_product.1 htB
    obtain ⟨htb, htc⟩ := Finset.mem_product.1 htbc
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have e1 := OMAl3_two T B U hT hBT hU t.1 t.2.1 hta htb h1
    have e2 := OMAl3_two T B U hT hBT hU t.1 t.2.2 hta htc h2
    calc _ ≤ 2 * 2 := Nat.mul_le_mul e1 e2
      _ = 4 := by norm_num
  · have h3 : ((B ×ˢ B ×ˢ B).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2)).card ≤ B.card ^ 3 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_product]
      exact le_of_eq (by ring)
    calc _ ≤ B.card ^ 3 * 4 := Nat.mul_le_mul_right 4 h3
      _ = 4 * B.card ^ 3 := by ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3.H1 := by
  intro T B U hT hBT hU A hA
  exact OMAl3_main T B U hT hBT hU A hA
