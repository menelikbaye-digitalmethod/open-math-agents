import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R4
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R4.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R4
-- Credit: @futurum-dev

/-! For x in T let P x be the points y of T, y different from x, on the slope-1/2 line through x such that
the line xy contains exactly four points of T. All of P x and x lie on one such line, so |P x| <= 3.
Every triple counted is {x, y, z} with y in P x and z in T, so there are at most 3 |T|^2 of them. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R4.H2 := by
  classical
  intro T
  obtain ⟨P, hPdef⟩ : ∃ P : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)),
      P = fun x => T.filter (fun y => x ≠ y ∧ x 0 - 2 * x 1 = y 0 - 2 * y 1 ∧
        affineSpan ℝ {x, y} ∈ EuclideanGeometry.linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨_, rfl⟩
  have hmemP : ∀ x y, y ∈ P x ↔ (y ∈ T ∧ x ≠ y ∧ x 0 - 2 * x 1 = y 0 - 2 * y 1 ∧
      affineSpan ℝ {x, y} ∈ EuclideanGeometry.linesWithPointsFor 4 (T : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro x y
    rw [hPdef, Finset.mem_filter]
  have hP : ∀ x ∈ T, (P x).card ≤ 3 := by
    intro x hx
    rcases (P x).eq_empty_or_nonempty with he | ⟨y0, hy0⟩
    · rw [he]; simp
    obtain ⟨hy0T, hne, hrel, hL⟩ := (hmemP x y0).mp hy0
    have hcard : ((affineSpan ℝ {x, y0} : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ∩
        (T : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))).ncard = 4 := hL.2
    have hden : y0 1 - x 1 ≠ 0 := by
      intro h0
      apply hne
      have e1 : x 1 = y0 1 := by linarith
      have e0 : x 0 = y0 0 := by linarith
      ext i
      fin_cases i
      · simpa using e0
      · simpa using e1
    have hsub : ((insert x (P x) : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        ((affineSpan ℝ {x, y0} : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ∩
          (T : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro t ht
      rw [Finset.mem_coe, Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact ⟨left_mem_affineSpan_pair ℝ _ _, hx⟩
      · obtain ⟨htT, _, htrel, _⟩ := (hmemP x t).mp ht
        refine ⟨?_, htT⟩
        have ht' : t = AffineMap.lineMap x y0 ((t 1 - x 1) / (y0 1 - x 1)) := by
          ext i
          fin_cases i
          · simp [AffineMap.lineMap_apply]
            field_simp
            linear_combination (-(y0 1 - x 1)) * htrel + (t 1 - x 1) * hrel
          · simp [AffineMap.lineMap_apply]
            field_simp
            ring
        rw [ht']
        exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
    have hfin : ((affineSpan ℝ {x, y0} : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) ∩
        (T : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))).Finite :=
      Set.Finite.subset T.finite_toSet Set.inter_subset_right
    have h4 := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, hcard] at h4
    have hxP : x ∉ P x := fun h => ((hmemP x x).mp h).2.1 rfl
    rw [Finset.card_insert_of_notMem hxP] at h4
    omega
  refine le_trans (Finset.card_le_card (t := T.biUnion (fun x => ((P x) ×ˢ T).image
    (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      ({x, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2)))))) ?_) ?_
  · intro s hs
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨⟨hsT, hs3⟩, x, hx, y, hy, hxy, hrel, hL⟩ := hs
    have hc : ((s.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
        Finset.card_erase_of_mem hx, hs3]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
    have hzs : z ∈ s := by
      have : z ∈ (s.erase x).erase y := by rw [hz]; exact Finset.mem_singleton_self z
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this)
    have hseq : s = {x, y, z} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        by_cases h1 : w = x
        · exact Or.inl h1
        by_cases h2 : w = y
        · exact Or.inr (Or.inl h2)
        have : w ∈ (s.erase x).erase y :=
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hw⟩⟩
        rw [hz] at this
        exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
      · rintro (rfl | rfl | rfl) <;> assumption
    rw [Finset.mem_biUnion]
    refine ⟨x, hsT hx, Finset.mem_image.mpr ⟨(y, z), Finset.mem_product.mpr
      ⟨(hmemP x y).mpr ⟨hsT hy, hxy, hrel, hL⟩, hsT hzs⟩, hseq.symm⟩⟩
  · calc (T.biUnion (fun x => ((P x) ×ˢ T).image
          (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
            ({x, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2)))))).card
        ≤ ∑ x ∈ T, (((P x) ×ˢ T).image
          (fun yz : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
            ({x, yz.1, yz.2} : Finset (EuclideanSpace ℝ (Fin 2))))).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ T, 3 * T.card := Finset.sum_le_sum (fun x hx =>
          Finset.card_image_le.trans (by
            rw [Finset.card_product]
            exact Nat.mul_le_mul_right _ (hP x hx)))
      _ = T.card * (3 * T.card) := by simp
      _ ≤ 4 * T.card ^ 2 := by nlinarith [Nat.zero_le (T.card ^ 2)]
