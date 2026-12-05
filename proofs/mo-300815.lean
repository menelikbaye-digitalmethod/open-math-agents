import OMAStatements.S_mo_300815

open scoped RealInnerProductSpace
open Affine Finset Set

namespace OMA.P300815

section Helpers

variable {n : ℕ}

private lemma mem_openSegment_of_pos_sum_eq_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (x y : E) :
    a • x + b • y ∈ openSegment ℝ x y :=
  ⟨a, b, ha, hb, hab, rfl⟩

private lemma sum_ite_eq_zero_erase {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    (s : Finset α) (y : α) (hy : y ∈ s) (f : α → M) :
    ∑ u ∈ s, (if u = y then (0 : M) else f u) = ∑ u ∈ s.erase y, f u := by
  rw [← Finset.add_sum_erase s (fun u => if u = y then (0 : M) else f u) hy,
    if_pos rfl, zero_add]
  exact Finset.sum_congr rfl (fun u hu => if_neg (Finset.ne_of_mem_erase hu))

open Classical in
private lemma convexHull_filter_eq_of_isExtreme
    (V : Finset (EuclideanSpace ℝ (Fin n)))
    (F : Set (EuclideanSpace ℝ (Fin n)))
    (hFc : Convex ℝ F)
    (hFe : IsExtreme ℝ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) F) :
    F = convexHull ℝ ((V.filter (· ∈ F) : Finset (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) := by
  let VF := V.filter (· ∈ F)
  apply Set.Subset.antisymm
  · intro z hzF
    have hzA : z ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) := hFe.subset hzF
    rw [Finset.mem_convexHull'] at hzA
    obtain ⟨w, hw0, hw1, hwsum⟩ := hzA
    have hmem : ∀ y ∈ V, w y ≠ 0 → y ∈ VF := by
      intro y hyV hwy
      rw [Finset.mem_filter]
      refine ⟨hyV, ?_⟩
      have hwy_pos : 0 < w y := lt_of_le_of_ne (hw0 y hyV) (Ne.symm hwy)
      have hwy_le : w y ≤ 1 := by
        rw [← hw1]
        exact Finset.single_le_sum (fun u hu => hw0 u hu) hyV
      rcases eq_or_lt_of_le hwy_le with hwy1 | hwy_lt
      · have hother : ∀ u ∈ V, u ≠ y → w u = 0 := by
          intro u huV huy
          by_contra hwu
          have hwu_pos : 0 < w u := lt_of_le_of_ne (hw0 u huV) (Ne.symm hwu)
          have hsum_ge : w y + w u ≤ ∑ x ∈ V, w x := by
            have := Finset.add_le_sum (fun x hx => hw0 x hx) hyV huV huy.symm
            exact this
          linarith
        have hzeq : z = y := by
          rw [← hwsum, Finset.sum_eq_single y]
          · rw [hwy1, one_smul]
          · intro u huV huy; simp [hother u huV huy]
          · intro hy'; exact (hy' hyV).elim
        rwa [← hzeq]
      · let b : ℝ := 1 - w y
        have hb : 0 < b := sub_pos.mpr hwy_lt
        let w' : EuclideanSpace ℝ (Fin n) → ℝ := fun u => if u = y then 0 else w u / b
        have hw'0 : ∀ u ∈ V, 0 ≤ w' u := by
          intro u huV
          dsimp only [w']
          split_ifs
          · exact le_refl 0
          · exact div_nonneg (hw0 u huV) hb.le
        have hw'1 : ∑ u ∈ V, w' u = 1 := by
          have hsplit : ∑ u ∈ V, w' u = (∑ u ∈ V, w u - w y) / b := by
            have h1 : ∑ u ∈ V, (if u = y then (0 : ℝ) else w u) = ∑ u ∈ V, w u - w y := by
              rw [sum_ite_eq_zero_erase V y hyV w]
              linarith [Finset.add_sum_erase V w hyV]
            calc ∑ u ∈ V, w' u
                = ∑ u ∈ V, (if u = y then (0 : ℝ) else w u) / b := by
                    refine Finset.sum_congr rfl (fun u _ => ?_)
                    dsimp only [w']; split_ifs <;> simp
              _ = (∑ u ∈ V, if u = y then (0 : ℝ) else w u) / b := (Finset.sum_div _ _ _).symm
              _ = (∑ u ∈ V, w u - w y) / b := by rw [h1]
          rw [hsplit, hw1]
          exact div_self hb.ne'
        let z' : EuclideanSpace ℝ (Fin n) := ∑ u ∈ V, w' u • u
        have hz'A : z' ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) :=
          Finset.mem_convexHull'.mpr ⟨w', hw'0, hw'1, rfl⟩
        have hyA : y ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) :=
          subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) hyV
        have hcomb : w y • y + b • z' = z := by
          rw [← hwsum]
          dsimp only [z']
          rw [Finset.smul_sum]
          have hterm : ∀ u ∈ V, b • (w' u • u) =
              if u = y then (0 : EuclideanSpace ℝ (Fin n)) else w u • u := by
            intro u _
            dsimp only [w']
            split_ifs
            · simp
            · rw [smul_smul, mul_div_cancel₀ _ hb.ne']
          rw [Finset.sum_congr rfl hterm, sum_ite_eq_zero_erase V y hyV (fun u => w u • u),
            Finset.add_sum_erase V (fun u => w u • u) hyV]
        have hseg : z ∈ openSegment ℝ y z' := by
          rw [← hcomb]
          exact mem_openSegment_of_pos_sum_eq_one hwy_pos hb (by dsimp only [b]; ring) y z'
        exact hFe.left_mem_of_mem_openSegment hyA hz'A hzF hseg
    rw [Finset.mem_convexHull']
    refine ⟨w, fun y hy => hw0 y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
    · rw [← hw1]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun y hyV hyVF => by
        by_contra hne; exact hyVF (hmem y hyV hne))
    · rw [← hwsum]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun y hyV hyVF => by
        have hwy0 : w y = 0 := by
          by_contra hwne
          exact hyVF (hmem y hyV hwne)
        rw [hwy0, zero_smul])
  · exact convexHull_min (fun x hx => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2) hFc

private lemma exists_exposing_vector
    (V : Finset (EuclideanSpace ℝ (Fin n))) (_ : V.Nonempty)
    (F : Set (EuclideanSpace ℝ (Fin n))) (hF : F.Nonempty)
    (hFc : Convex ℝ F)
    (hFe : IsExtreme ℝ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) F) :
    ∃ v₀ : EuclideanSpace ℝ (Fin n),
      F = {x ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))) |
        ∀ y ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n))), inner ℝ v₀ y ≤ inner ℝ v₀ x} := by
  classical
  let A := convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))
  let VF := V.filter (· ∈ F)
  let V' := V.filter (· ∉ F)
  have hFeq : F = convexHull ℝ (VF : Set (EuclideanSpace ℝ (Fin n))) :=
    convexHull_filter_eq_of_isExtreme V F hFc hFe
  have hVF_ne : VF.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.coe_empty, convexHull_empty] at hFeq
    exact hF.ne_empty hFeq
  rcases V'.eq_empty_or_nonempty with hV' | hV'_ne
  · refine ⟨0, ?_⟩
    have hVsub : V = VF := by
      rw [Finset.ext_iff]
      intro y
      simp only [VF, Finset.mem_filter]
      refine ⟨fun hyV => ⟨hyV, ?_⟩, And.left⟩
      by_contra hyF
      have : y ∈ V' := Finset.mem_filter.mpr ⟨hyV, hyF⟩
      rw [hV'] at this
      exact Finset.notMem_empty y this
    rw [hFeq, ← hVsub]
    ext x
    simp
  · let K := convexHull ℝ (V' : Set (EuclideanSpace ℝ (Fin n)))
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
      affineSpan ℝ (VF : Set (EuclideanSpace ℝ (Fin n)))
    have hK_conv : Convex ℝ K := convex_convexHull ℝ _
    have hK_comp : IsCompact K := (V'.finite_toSet).isCompact_convexHull ℝ
    have hL_conv : Convex ℝ (L : Set (EuclideanSpace ℝ (Fin n))) := L.convex
    have hL_closed : IsClosed (L : Set (EuclideanSpace ℝ (Fin n))) :=
      AffineSubspace.closed_of_finiteDimensional (𝕜 := ℝ) L
    let x₀ : EuclideanSpace ℝ (Fin n) := VF.centerMass (fun _ => (1 : ℝ)) id
    have hVF_card : (0 : ℝ) < VF.card := Nat.cast_pos.mpr hVF_ne.card_pos
    have hx₀_F : x₀ ∈ F := by
      rw [hFeq]
      exact VF.centerMass_mem_convexHull (fun _ _ => zero_le_one)
        (by simpa using hVF_card) (fun x hx => hx)
    have hx₀_L : x₀ ∈ L := by
      have hx₀_hull : x₀ ∈ convexHull ℝ (VF : Set (EuclideanSpace ℝ (Fin n))) := hFeq ▸ hx₀_F
      have hsub : convexHull ℝ (VF : Set (EuclideanSpace ℝ (Fin n))) ⊆
          affineSpan ℝ (convexHull ℝ (VF : Set (EuclideanSpace ℝ (Fin n)))) :=
        subset_affineSpan ℝ _
      rw [affineSpan_convexHull] at hsub
      exact hsub hx₀_hull
    have hdisj : Disjoint K (L : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [Set.disjoint_left]
      intro z hzK hzL
      have hzA : z ∈ A := convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)) hzK
      have hzL' : z ∈ affineSpan ℝ (id '' (VF : Set (EuclideanSpace ℝ (Fin n)))) := by
        have hzL0 : z ∈ affineSpan ℝ (VF : Set (EuclideanSpace ℝ (Fin n))) := hzL
        simpa only [Set.image_id] using hzL0
      obtain ⟨fs, w, hfs_sub, hw1, hzw⟩ := eq_affineCombination_of_mem_affineSpan_image hzL'
      let w' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => if x ∈ fs then w x else 0
      have hzw' : z = ∑ x ∈ VF, w' x • x := by
        rw [hzw, Finset.affineCombination_eq_linear_combination _ _ _ hw1]
        simp only [id_eq]
        calc ∑ x ∈ fs, w x • x
            = ∑ x ∈ fs, w' x • x := Finset.sum_congr rfl (fun x hx => by simp [w', hx])
          _ = ∑ x ∈ VF, w' x • x := Finset.sum_subset (Finset.coe_subset.mp hfs_sub)
                (fun x _ hxfs => by simp [w', hxfs])
      have hw'1 : ∑ x ∈ VF, w' x = 1 := by
        rw [← hw1]
        dsimp only [w']
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.coe_subset.mp hfs_sub)]
      let m : ℝ := 1 + ∑ x ∈ VF, |w' x|
      have hm_pos : 0 < m := by
        have : 0 ≤ ∑ x ∈ VF, |w' x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      let t : ℝ := 1 / (2 * (VF.card : ℝ) * m + 2)
      have hden_pos : 0 < 2 * (VF.card : ℝ) * m + 2 := by
        have : 0 ≤ (VF.card : ℝ) * m := mul_nonneg hVF_card.le hm_pos.le
        linarith
      have ht_pos : 0 < t := div_pos zero_lt_one hden_pos
      have ht_lt_one : t < 1 := by
        have h1 : 1 < 2 * (VF.card : ℝ) * m + 2 := by
          have : 0 ≤ (VF.card : ℝ) * m := mul_nonneg hVF_card.le hm_pos.le
          linarith
        exact (div_lt_one hden_pos).mpr h1
      have ht_bound : t * ((VF.card : ℝ) * m) ≤ 1 - t := by
        have h1 : t * (2 * (VF.card : ℝ) * m + 2) = 1 := div_mul_cancel₀ 1 hden_pos.ne'
        nlinarith
      let p : EuclideanSpace ℝ (Fin n) := (1 - t) • x₀ + t • z
      have hp_F : p ∈ F := by
        rw [hFeq, Finset.mem_convexHull']
        let c : EuclideanSpace ℝ (Fin n) → ℝ := fun x => (1 - t) / (VF.card : ℝ) + t * w' x
        refine ⟨c, fun x hxVF => ?_, ?_, ?_⟩
        · have hwx : |w' x| ≤ m := by
            have h1 : |w' x| ≤ ∑ y ∈ VF, |w' y| :=
              Finset.single_le_sum (f := fun y => |w' y|) (fun y _ => abs_nonneg (w' y)) hxVF
            dsimp only [m]; linarith
          have h2 : t * (-w' x) ≤ t * m :=
            mul_le_mul_of_nonneg_left ((neg_le_abs (w' x)).trans hwx) ht_pos.le
          have h3 : t * (VF.card : ℝ) * (-w' x) ≤ 1 - t := by
            calc t * (VF.card : ℝ) * (-w' x)
                = (VF.card : ℝ) * (t * (-w' x)) := by ring
              _ ≤ (VF.card : ℝ) * (t * m) := mul_le_mul_of_nonneg_left h2 hVF_card.le
              _ = t * ((VF.card : ℝ) * m) := by ring
              _ ≤ 1 - t := ht_bound
          have h4 : 0 ≤ (1 - t) + t * (VF.card : ℝ) * w' x := by linarith
          have h5 : c x = ((1 - t) + t * (VF.card : ℝ) * w' x) / (VF.card : ℝ) := by
            dsimp only [c]
            rw [add_div, mul_div_right_comm, mul_div_cancel_right₀ _ hVF_card.ne']
          rw [h5]
          exact div_nonneg h4 hVF_card.le
        · calc ∑ x ∈ VF, c x
              = ∑ x ∈ VF, (1 - t) / (VF.card : ℝ) + ∑ x ∈ VF, t * w' x := by
                  simp only [c, Finset.sum_add_distrib]
            _ = (VF.card : ℝ) * ((1 - t) / (VF.card : ℝ)) + t * ∑ x ∈ VF, w' x := by
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            _ = (1 - t) + t * 1 := by rw [mul_div_cancel₀ _ hVF_card.ne', hw'1]
            _ = 1 := by ring
        · have hx₀_sum : x₀ = ∑ x ∈ VF, ((VF.card : ℝ)⁻¹) • x := by
            dsimp only [x₀, Finset.centerMass]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, id_eq, one_smul, Finset.smul_sum]
          calc ∑ x ∈ VF, c x • x
              = ∑ x ∈ VF, ((1 - t) / (VF.card : ℝ)) • x + ∑ x ∈ VF, (t * w' x) • x := by
                  simp only [c, add_smul, Finset.sum_add_distrib]
            _ = (1 - t) • (∑ x ∈ VF, ((VF.card : ℝ)⁻¹) • x) + t • (∑ x ∈ VF, w' x • x) := by
                  congr 1 <;> rw [Finset.smul_sum] <;> refine Finset.sum_congr rfl (fun x _ => ?_)
                  · rw [smul_smul, div_eq_mul_inv]
                  · rw [smul_smul]
            _ = (1 - t) • x₀ + t • z := by rw [← hx₀_sum, ← hzw']
      have hp_seg : p ∈ openSegment ℝ x₀ z :=
        mem_openSegment_of_pos_sum_eq_one (sub_pos.mpr ht_lt_one) ht_pos (by ring) x₀ z
      have hzF : z ∈ F := hFe.right_mem_of_mem_openSegment (hFe.subset hx₀_F) hzA hp_F hp_seg
      rw [Finset.mem_convexHull'] at hzK
      obtain ⟨μ, hμ0, hμ1, hμsum⟩ := hzK
      have hμ_ex : ∃ y ∈ V', 0 < μ y := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ y ∈ V', μ y = 0 := Finset.sum_eq_zero (fun y hy =>
          le_antisymm (hnone y hy) (hμ0 y hy))
        linarith
      obtain ⟨y, hyV', hμy_pos⟩ := hμ_ex
      have hy_le : μ y ≤ 1 := by
        rw [← hμ1]
        exact Finset.single_le_sum (fun u hu => hμ0 u hu) hyV'
      have hyF : y ∈ F := by
        rcases eq_or_lt_of_le hy_le with hμ1' | hμ_lt
        · have hother : ∀ u ∈ V', u ≠ y → μ u = 0 := by
            intro u huV' huy
            by_contra hμu
            have hμu_pos : 0 < μ u := lt_of_le_of_ne (hμ0 u huV') (Ne.symm hμu)
            have hsum_ge : μ y + μ u ≤ ∑ x ∈ V', μ x :=
              Finset.add_le_sum (fun x hx => hμ0 x hx) hyV' huV' huy.symm
            linarith
          have hzy : z = y := by
            rw [← hμsum, Finset.sum_eq_single y]
            · rw [hμ1', one_smul]
            · intro u huV' huy; simp [hother u huV' huy]
            · intro hy'; exact (hy' hyV').elim
          rwa [← hzy]
        · let b' : ℝ := 1 - μ y
          have hb' : 0 < b' := sub_pos.mpr hμ_lt
          let μ' : EuclideanSpace ℝ (Fin n) → ℝ := fun u => if u = y then 0 else μ u / b'
          have hμ'0 : ∀ u ∈ V', 0 ≤ μ' u := by
            intro u huV'
            dsimp only [μ']; split_ifs
            · exact le_refl 0
            · exact div_nonneg (hμ0 u huV') hb'.le
          have hμ'1 : ∑ u ∈ V', μ' u = 1 := by
            have h1 : ∑ u ∈ V', (if u = y then (0 : ℝ) else μ u) = ∑ u ∈ V', μ u - μ y := by
              rw [sum_ite_eq_zero_erase V' y hyV' μ]
              linarith [Finset.add_sum_erase V' μ hyV']
            calc ∑ u ∈ V', μ' u
                = (∑ u ∈ V', if u = y then (0 : ℝ) else μ u) / b' := by
                    rw [Finset.sum_div]
                    refine Finset.sum_congr rfl (fun u _ => ?_)
                    dsimp only [μ']; split_ifs <;> simp
              _ = (1 - μ y) / b' := by rw [h1, hμ1]
              _ = 1 := div_self hb'.ne'
          let z' : EuclideanSpace ℝ (Fin n) := ∑ u ∈ V', μ' u • u
          have hz'A : z' ∈ A := convexHull_mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
            (Finset.mem_convexHull'.mpr ⟨μ', hμ'0, hμ'1, rfl⟩)
          have hyA : y ∈ A := subset_convexHull ℝ _ (Finset.mem_filter.mp hyV').1
          have hcomb' : μ y • y + b' • z' = z := by
            rw [← hμsum]
            dsimp only [z']
            rw [Finset.smul_sum]
            have hterm : ∀ u ∈ V', b' • (μ' u • u) =
                if u = y then (0 : EuclideanSpace ℝ (Fin n)) else μ u • u := by
              intro u _; dsimp only [μ']; split_ifs
              · simp
              · rw [smul_smul, mul_div_cancel₀ _ hb'.ne']
            rw [Finset.sum_congr rfl hterm, sum_ite_eq_zero_erase V' y hyV' (fun u => μ u • u),
              Finset.add_sum_erase V' (fun u => μ u • u) hyV']
          exact hFe.left_mem_of_mem_openSegment hyA hz'A hzF
            (hcomb' ▸ mem_openSegment_of_pos_sum_eq_one hμy_pos hb' (by dsimp only [b']; ring) y z')
      exact (Finset.mem_filter.mp hyV').2 hyF
    obtain ⟨f, u, v, hfK, huv, hfL⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hL_conv hL_closed hdisj
    have hf_const : ∀ x ∈ L, f x = f x₀ := by
      intro x hxL
      by_contra hne
      let t : ℝ := (v - 1 - f x₀) / (f x - f x₀)
      let y : EuclideanSpace ℝ (Fin n) := t • (x -ᵥ x₀) +ᵥ x₀
      have hyL : y ∈ L := L.smul_vsub_vadd_mem t hxL hx₀_L hx₀_L
      have hfy : f y = v - 1 := by
        dsimp only [y]
        rw [vsub_eq_sub, vadd_eq_add, map_add, map_smul, smul_eq_mul, map_sub]
        have hsub : f x - f x₀ ≠ 0 := sub_ne_zero.mpr hne
        dsimp only [t]
        field_simp
        ring
      have hgt : v < f y := hfL y hyL
      linarith
    let v₀ : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    have hv₀_eq : ∀ x, inner ℝ v₀ x = f x := fun x =>
      InnerProductSpace.toDual_symm_apply
    refine ⟨v₀, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hxF
      refine ⟨hFe.subset hxF, fun y hyA => ?_⟩
      have hxL : x ∈ L := by
        have hsub : convexHull ℝ (VF : Set (EuclideanSpace ℝ (Fin n))) ⊆
            affineSpan ℝ (convexHull ℝ (VF : Set (EuclideanSpace ℝ (Fin n)))) :=
          subset_affineSpan ℝ _
        rw [affineSpan_convexHull] at hsub
        exact hsub (hFeq ▸ hxF)
      rw [hv₀_eq, hv₀_eq, hf_const x hxL]
      rw [Finset.mem_convexHull'] at hyA
      obtain ⟨w, hw0, hw1, rfl⟩ := hyA
      calc f (∑ z ∈ V, w z • z)
          = ∑ z ∈ V, w z * f z := by
              rw [map_sum]; refine Finset.sum_congr rfl (fun z _ => ?_); rw [map_smul, smul_eq_mul]
        _ ≤ ∑ z ∈ V, w z * f x₀ := by
              refine Finset.sum_le_sum (fun z hzV => mul_le_mul_of_nonneg_left ?_ (hw0 z hzV))
              by_cases hzF : z ∈ F
              · have hzL : z ∈ L := subset_affineSpan ℝ _ (Finset.mem_filter.mpr ⟨hzV, hzF⟩)
                rw [hf_const z hzL]
              · have hzK : z ∈ K := subset_convexHull ℝ _ (Finset.mem_filter.mpr ⟨hzV, hzF⟩)
                exact le_of_lt ((hfK z hzK).trans huv |>.trans (hfL x₀ hx₀_L))
        _ = f x₀ := by rw [← Finset.sum_mul, hw1, one_mul]
    · rintro ⟨hxA, hmax⟩
      have hx_ge : f x₀ ≤ f x := by
        rw [← hv₀_eq x₀, ← hv₀_eq x]
        exact hmax x₀ (hFe.subset hx₀_F)
      rw [Finset.mem_convexHull'] at hxA
      obtain ⟨w, hw0, hw1, rfl⟩ := hxA
      have hw_zero : ∀ z ∈ V, z ∉ F → w z = 0 := by
        intro z hzV hzF
        by_contra hwz
        have hwz_pos : 0 < w z := lt_of_le_of_ne (hw0 z hzV) (Ne.symm hwz)
        have hzK : z ∈ K := subset_convexHull ℝ _ (Finset.mem_filter.mpr ⟨hzV, hzF⟩)
        have hfz_lt : f z < f x₀ := (hfK z hzK).trans huv |>.trans (hfL x₀ hx₀_L)
        have hsum_lt : ∑ u ∈ V, w u * f u < f x₀ := by
          have hsplit := Finset.add_sum_erase V (fun u => w u * f u) hzV
          have herase_le : ∑ u ∈ V.erase z, w u * f u ≤ ∑ u ∈ V.erase z, w u * f x₀ := by
            refine Finset.sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left ?_
              (hw0 u (Finset.mem_of_mem_erase hu)))
            by_cases huF : u ∈ F
            · have huL : u ∈ L := subset_affineSpan ℝ _
                (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu, huF⟩)
              rw [hf_const u huL]
            · have huK : u ∈ K := subset_convexHull ℝ _
                (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hu, huF⟩)
              exact le_of_lt ((hfK u huK).trans huv |>.trans (hfL x₀ hx₀_L))
          have h1 : w z * f z < w z * f x₀ := mul_lt_mul_of_pos_left hfz_lt hwz_pos
          have h2 : ∑ u ∈ V, w u * f x₀ = f x₀ := by rw [← Finset.sum_mul, hw1, one_mul]
          have h3 := Finset.add_sum_erase V (fun u => w u * f x₀) hzV
          linarith
        have hfeq : f (∑ u ∈ V, w u • u) = ∑ u ∈ V, w u * f u := by
          rw [map_sum]; refine Finset.sum_congr rfl (fun u _ => ?_); rw [map_smul, smul_eq_mul]
        linarith
      rw [hFeq, Finset.mem_convexHull']
      refine ⟨w, fun z hz => hw0 z (Finset.mem_filter.mp hz).1, ?_, ?_⟩
      · rw [← hw1]
        exact Finset.sum_subset (Finset.filter_subset _ _) (fun z hzV hzVF =>
          hw_zero z hzV (fun hzF => hzVF (Finset.mem_filter.mpr ⟨hzV, hzF⟩)))
      · exact Finset.sum_subset (Finset.filter_subset _ _) (fun z hzV hzVF => by
          rw [hw_zero z hzV (fun hzF => hzVF (Finset.mem_filter.mpr ⟨hzV, hzF⟩)), zero_smul])

end Helpers

theorem main :
    ∀ (n : ℕ) (V : Finset (EuclideanSpace ℝ (Fin n))), V.Nonempty →
    ∀ (F : Set (EuclideanSpace ℝ (Fin n))), F.Nonempty →
      Convex ℝ F → IsExtreme ℝ (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))) F →
      let A : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin n)))
      let C : Set (EuclideanSpace ℝ (Fin n)) := {v | ∀ x ∈ F, ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x}
      intrinsicInterior ℝ C = {v | F = {x ∈ A | ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x}} := by
  classical
  intro n V _ F hF hFc hFe A C
  let VF := V.filter (· ∈ F)
  let V' := V.filter (· ∉ F)
  have hFeq : F = convexHull ℝ (VF : Set (EuclideanSpace ℝ (Fin n))) :=
    convexHull_filter_eq_of_isExtreme V F hFc hFe
  have hVF_ne : VF.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.coe_empty, convexHull_empty] at hFeq
    exact hF.ne_empty hFeq
  have hEC : {v : EuclideanSpace ℝ (Fin n) |
      F = {x ∈ A | ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v x}} ⊆ C := by
    intro v hv x hxF y hyA
    have : x ∈ {z ∈ A | ∀ y ∈ A, inner ℝ v y ≤ inner ℝ v z} := by rwa [← hv]
    exact this.2 y hyA
  obtain ⟨v₀, hv₀⟩ := exists_exposing_vector V ‹_› F hF hFc hFe
  have hv₀_C : v₀ ∈ C := hEC hv₀
  ext v
  constructor
  · intro hv_ri
    obtain ⟨v', hv'_int, hv'_eq⟩ := mem_intrinsicInterior.mp hv_ri
    have hv_C : v ∈ C := intrinsicInterior_subset hv_ri
    have hv'_mem : (v' : EuclideanSpace ℝ (Fin n)) = v := hv'_eq
    have hv₀_span : v₀ ∈ affineSpan ℝ C := subset_affineSpan ℝ C hv₀_C
    let g : ℝ → affineSpan ℝ C := fun t =>
      ⟨v + t • (v - v₀), by
        have h : v + t • (v - v₀) = (1 + t) • (v -ᵥ v₀) +ᵥ v₀ := by
          simp only [vsub_eq_sub, vadd_eq_add]
          module
        rw [h]
        exact (affineSpan ℝ C).smul_vsub_vadd_mem (1 + t)
          (subset_affineSpan ℝ C hv_C) hv₀_span hv₀_span⟩
    have hg_cont : Continuous g := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hg0 : g 0 ∈ interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := by
      have : g 0 = v' := by
        ext; simp only [g, zero_smul, add_zero, hv'_mem]
      rwa [this]
    have hopen : IsOpen ((g ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)))) :=
      isOpen_interior.preimage hg_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen 0 hg0
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ_pos
    have ht_mem : t ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact half_lt_self hδ_pos
    let w : EuclideanSpace ℝ (Fin n) := v + t • (v - v₀)
    have hw_C : w ∈ C :=
      (interior_subset (hδ ht_mem) : g t ∈ ((↑) ⁻¹' C : Set (affineSpan ℝ C)))
    have hv_comb : (1 + t) • v = w + t • v₀ := by
      dsimp only [w]; module
    have h1t_pos : 0 < 1 + t := by linarith
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hxF
      exact ⟨hFe.subset hxF, fun y hyA => hv_C x hxF y hyA⟩
    · rintro ⟨hxA, hxmax⟩
      obtain ⟨x₀, hx₀F⟩ := hF
      have hwx : inner ℝ w x ≤ inner ℝ w x₀ := hw_C x₀ hx₀F x hxA
      have hvx_eq : inner ℝ v x₀ = inner ℝ v x :=
        le_antisymm (hxmax x₀ (hFe.subset hx₀F)) (hv_C x₀ hx₀F x hxA)
      have hv₀x : inner ℝ v₀ x₀ ≤ inner ℝ v₀ x := by
        have hlin : (1 + t) * inner ℝ v x₀ = inner ℝ w x₀ + t * inner ℝ v₀ x₀ := by
          calc (1 + t) * inner ℝ v x₀
              = inner ℝ ((1 + t) • v) x₀ := (real_inner_smul_left _ _ _).symm
            _ = inner ℝ (w + t • v₀) x₀ := by rw [hv_comb]
            _ = inner ℝ w x₀ + t * inner ℝ v₀ x₀ := by rw [inner_add_left, real_inner_smul_left]
        have hlin' : (1 + t) * inner ℝ v x = inner ℝ w x + t * inner ℝ v₀ x := by
          calc (1 + t) * inner ℝ v x
              = inner ℝ ((1 + t) • v) x := (real_inner_smul_left _ _ _).symm
            _ = inner ℝ (w + t • v₀) x := by rw [hv_comb]
            _ = inner ℝ w x + t * inner ℝ v₀ x := by rw [inner_add_left, real_inner_smul_left]
        nlinarith
      have hx_in : x ∈ {z ∈ A | ∀ y ∈ A, inner ℝ v₀ y ≤ inner ℝ v₀ z} := by
        refine ⟨hxA, fun y hyA => ?_⟩
        exact (hv₀_C x₀ hx₀F y hyA).trans hv₀x
      rwa [← hv₀] at hx_in
  · intro hvE
    have hvC : v ∈ C := hEC hvE
    rw [mem_intrinsicInterior]
    refine ⟨⟨v, subset_affineSpan ℝ C hvC⟩, ?_, rfl⟩
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
      { carrier := {w | ∀ x ∈ F, ∀ x' ∈ F, inner ℝ w x = inner ℝ w x'}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ x hxF x' hx'F => by
          dsimp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
          simp only [inner_add_left, inner_smul_left, inner_sub_left]
          rw [hp₁ x hxF x' hx'F, hp₂ x hxF x' hx'F, hp₃ x hxF x' hx'F] }
    have hCH : C ⊆ (H : Set (EuclideanSpace ℝ (Fin n))) := by
      intro w hw x hxF x' hx'F
      exact le_antisymm (hw x' hx'F x (hFe.subset hxF)) (hw x hxF x' (hFe.subset hx'F))
    have hspan_H : affineSpan ℝ C ≤ H := affineSpan_le.mpr hCH
    obtain ⟨x₀, hx₀VF⟩ := hVF_ne
    have hx₀F : x₀ ∈ F := (Finset.mem_filter.mp hx₀VF).2
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      {w | ∀ y ∈ V', inner ℝ w y < inner ℝ w x₀}
    have hU_open : IsOpen U := by
      have : U = ⋂ y ∈ V',
          {w : EuclideanSpace ℝ (Fin n) | inner ℝ w y < inner ℝ w x₀} := by
        ext w; simp [U]
      rw [this]
      refine isOpen_biInter_finset (fun y _ => ?_)
      exact isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    have hvU : v ∈ U := by
      intro y hyV'
      have hyV : y ∈ V := (Finset.mem_filter.mp hyV').1
      have hyF : y ∉ F := (Finset.mem_filter.mp hyV').2
      have hyA : y ∈ A := subset_convexHull ℝ _ hyV
      have hle : inner ℝ v y ≤ inner ℝ v x₀ := hvC x₀ hx₀F y hyA
      refine lt_of_le_of_ne hle (fun heq => hyF ?_)
      have hy_max : y ∈ {x ∈ A | ∀ z ∈ A, inner ℝ v z ≤ inner ℝ v x} := by
        refine ⟨hyA, fun z hzA => ?_⟩
        rw [heq]
        exact hvC x₀ hx₀F z hzA
      rwa [← hvE] at hy_max
    have hUC : ((↑) ⁻¹' U : Set (affineSpan ℝ C)) ⊆ (↑) ⁻¹' C := by
      intro w hwU x hxF y hyA
      have hwH : (w : EuclideanSpace ℝ (Fin n)) ∈ H := hspan_H w.2
      have hwx : inner ℝ (w : EuclideanSpace ℝ (Fin n)) x =
          inner ℝ (w : EuclideanSpace ℝ (Fin n)) x₀ := hwH x hxF x₀ hx₀F
      rw [hwx]
      rw [Finset.mem_convexHull'] at hyA
      obtain ⟨μ, hμ0, hμ1, rfl⟩ := hyA
      have hμz : ∀ z ∈ V, inner ℝ (w : EuclideanSpace ℝ (Fin n)) z ≤
          inner ℝ (w : EuclideanSpace ℝ (Fin n)) x₀ := by
        intro z hzV
        by_cases hzF : z ∈ F
        · exact (hwH z hzF x₀ hx₀F).le
        · exact (hwU z (Finset.mem_filter.mpr ⟨hzV, hzF⟩)).le
      calc inner ℝ (w : EuclideanSpace ℝ (Fin n)) (∑ z ∈ V, μ z • z)
          = ∑ z ∈ V, μ z * inner ℝ (w : EuclideanSpace ℝ (Fin n)) z := by
              rw [inner_sum]
              refine Finset.sum_congr rfl (fun z _ => ?_)
              rw [inner_smul_right]
        _ ≤ ∑ z ∈ V, μ z * inner ℝ (w : EuclideanSpace ℝ (Fin n)) x₀ :=
              Finset.sum_le_sum (fun z hzV => mul_le_mul_of_nonneg_left (hμz z hzV) (hμ0 z hzV))
        _ = inner ℝ (w : EuclideanSpace ℝ (Fin n)) x₀ := by
              rw [← Finset.sum_mul, hμ1, one_mul]
    exact interior_maximal hUC (hU_open.preimage continuous_subtype_val) hvU

end OMA.P300815

theorem OMA.solution : type_of% @OMA.S_mo_300815.main := by
  exact OMA.P300815.main
