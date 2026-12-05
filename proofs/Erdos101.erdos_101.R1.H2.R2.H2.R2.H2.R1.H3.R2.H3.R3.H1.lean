import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R3

/-!
# Proof of Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R2.H3.R3.H1

Probabilistic 4-partite rainbow averaging: averaging over all `4 ^ |S|` colorings `S → Fin 4`,
each four-point line is rainbow on `24 * 4 ^ (|S| - 4) = (3 / 32) * 4 ^ |S|` colorings, so some
4-partition `P : Fin 4 → Finset ℝ²` captures at least `(3 / 32) * |A|` rainbow lines.
-/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R2_H3_R3.H1 := by
  intro S A hA
  by_cases hA0 : A.card = 0
  · refine ⟨fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ _ => Finset.disjoint_empty_left _, ?_⟩
    omega
  · let isR : (S → Fin 4) → AffineSubspace ℝ ℝ² → Prop :=
      fun f L => ∀ i : Fin 4, ∃ p : S, (p : ℝ²) ∈ L ∧ f p = i
    have hline_cnt : ∀ L ∈ A,
        3 * 4 ^ S.card ≤ 32 * ((Finset.univ : Finset (S → Fin 4)).filter (fun f => isR f L)).card := by
      intro L hL
      let SL : Finset S := Finset.univ.filter (fun p : S => (p : ℝ²) ∈ L)
      have himg : SL.image Subtype.val = S.filter (fun p => p ∈ L) := by
        ext x
        simp only [SL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.exists]
        constructor
        · rintro ⟨a, haS, haL, rfl⟩; exact ⟨haS, haL⟩
        · rintro ⟨hxS, hxL⟩; exact ⟨x, hxS, hxL, rfl⟩
      have hSL_card : SL.card = 4 := by
        have hcoe : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
            (↑L : Set ℝ²) ∩ (S : Set ℝ²) := by
          ext x
          simp [Set.mem_inter_iff, and_comm]
        have hnc := (hA L hL).2
        rw [← hcoe, Set.ncard_coe_finset] at hnc
        rw [← Finset.card_image_of_injective SL Subtype.val_injective, himg, hnc]
      have h4le : 4 ≤ S.card := by
        have hle : SL.card ≤ (Finset.univ : Finset S).card := Finset.card_le_univ SL
        simpa [hSL_card, Finset.card_univ, Fintype.card_coe] using hle
      let T : Finset S := Finset.univ.filter (fun p : S => p ∉ SL)
      have hT_card : T.card = S.card - 4 := by
        have hadd : SL.card + T.card = (Finset.univ : Finset S).card := by
          have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset S)
            (fun p => p ∈ SL) (fun _ => (1 : ℕ))
          have h1 : (Finset.univ : Finset S).filter (fun p => p ∈ SL) = SL := by
            ext x; simp
          rw [h1] at h
          simpa [T] using h
        have huniv : (Finset.univ : Finset S).card = S.card := by
          rw [Finset.card_univ, Fintype.card_coe]
        omega
      let e0 : SL ≃ Fin 4 :=
        Fintype.equivOfCardEq (by rw [Fintype.card_coe, hSL_card, Fintype.card_fin])
      have hbij_card : Fintype.card (SL ≃ Fin 4) = 24 := by
        rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin 4)))]
        change Fintype.card (Equiv.Perm (Fin 4)) = 24
        rw [Fintype.card_perm, Fintype.card_fin]
        decide
      have hTfun_card : Fintype.card (T → Fin 4) = 4 ^ (S.card - 4) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hT_card]
      let Φ : (SL ≃ Fin 4) × (T → Fin 4) → (S → Fin 4) := fun eg p =>
        if h : p ∈ SL then eg.1 ⟨p, h⟩ else eg.2 ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩⟩
      have hle_cnt : Fintype.card ((SL ≃ Fin 4) × (T → Fin 4)) ≤
          ((Finset.univ : Finset (S → Fin 4)).filter (fun f => isR f L)).card := by
        rw [← Finset.card_univ]
        apply Finset.card_le_card_of_injOn Φ
        · intro eg _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro i
          let q : SL := eg.1.symm i
          refine ⟨q.1, (Finset.mem_filter.mp q.2).2, ?_⟩
          simp only [Φ, q.2, dite_true, Subtype.coe_eta]
          exact eg.1.apply_symm_apply i
        · intro eg₁ _ eg₂ _ heq
          apply Prod.ext
          · apply Equiv.ext
            intro ⟨p, hp⟩
            have h := congrFun heq p
            simpa [Φ, hp] using h
          · funext ⟨p, hp⟩
            have hnot : p ∉ SL := (Finset.mem_filter.mp hp).2
            have h := congrFun heq p
            simpa [Φ, hnot] using h
      rw [Fintype.card_prod, hbij_card, hTfun_card] at hle_cnt
      have hpow : 4 ^ S.card = 256 * 4 ^ (S.card - 4) := by
        calc 4 ^ S.card = 4 ^ (4 + (S.card - 4)) := by congr 1; omega
          _ = 4 ^ 4 * 4 ^ (S.card - 4) := pow_add 4 4 (S.card - 4)
          _ = 256 * 4 ^ (S.card - 4) := by norm_num
      rw [hpow]
      omega
    have hsum_lb : 3 * A.card * 4 ^ S.card ≤
        ∑ f : S → Fin 4, 32 * (A.filter (fun L => isR f L)).card := by
      have h1 : 3 * A.card * 4 ^ S.card = ∑ _L ∈ A, 3 * 4 ^ S.card := by
        rw [Finset.sum_const, smul_eq_mul]
        ring
      have h2 : ∑ _L ∈ A, 3 * 4 ^ S.card ≤
          ∑ L ∈ A, 32 * ((Finset.univ : Finset (S → Fin 4)).filter (fun f => isR f L)).card :=
        Finset.sum_le_sum hline_cnt
      have h3 : ∑ L ∈ A, 32 * ((Finset.univ : Finset (S → Fin 4)).filter (fun f => isR f L)).card =
          ∑ f : S → Fin 4, 32 * (A.filter (fun L => isR f L)).card := by
        simp only [Finset.card_filter, ← Finset.mul_sum]
        rw [Finset.sum_comm]
      linarith
    have hex : ∃ f : S → Fin 4, 3 * A.card ≤ 32 * (A.filter (fun L => isR f L)).card := by
      by_contra hall
      push Not at hall
      have hne : (Finset.univ : Finset (S → Fin 4)).Nonempty :=
        ⟨fun _ => 0, Finset.mem_univ _⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hne (fun f _ => hall f)
      have hrhs : ∑ _f : S → Fin 4, 3 * A.card = 3 * A.card * 4 ^ S.card := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_coe]
        ring
      omega
    obtain ⟨f, hf⟩ := hex
    let P : Fin 4 → Finset ℝ² := fun i => S.filter (fun p => ∃ hp : p ∈ S, f ⟨p, hp⟩ = i)
    refine ⟨P, fun i => Finset.filter_subset _ S, ?_, ?_⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, hfi⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, _, hfj⟩ := Finset.mem_filter.mp hp₂
      exact hij (hfi.symm.trans hfj)
    · have hsub : A.filter (fun L => isR f L) ⊆
          A.filter (fun L => ∀ i : Fin 4, ∃ p ∈ P i, p ∈ L) := by
        intro L hL
        obtain ⟨hLA, hLr⟩ := Finset.mem_filter.mp hL
        refine Finset.mem_filter.mpr ⟨hLA, fun i => ?_⟩
        obtain ⟨p, hpL, hfp⟩ := hLr i
        exact ⟨p.1, Finset.mem_filter.mpr ⟨p.2, p.2, hfp⟩, hpL⟩
      exact le_trans hf (Nat.mul_le_mul_left 32 (Finset.card_le_card hsub))
