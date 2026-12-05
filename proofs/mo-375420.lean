import OMAStatements.S_mo_375420

open OMA.S_mo_375420 Metric Set EuclideanGeometry Topology

theorem OMA.solution : type_of% @OMA.S_mo_375420.main := by
  intro E _ _ _ _ c r hr
  have hExt (x : Exterior c r) : r ≤ dist x.val c := le_of_not_gt x.property
  have hn (x : Exterior c r) : x.val ≠ c := dist_ne_zero.mp (hr.trans_le (hExt x)).ne'
  have hp (y : Punctured c r hr.le) : y.val.val ≠ c := by
    intro he
    exact y.property (Subtype.ext he)
  let f (x : Exterior c r) : Punctured c r hr.le :=
    ⟨⟨inversion c r x.val, by
      rw [mem_closedBall, dist_inversion_center, div_le_iff₀ (hr.trans_le (hExt x))]
      simpa only [pow_two] using mul_le_mul_of_nonneg_left (hExt x) hr.le⟩,
      fun he => hn x ((inversion_eq_center hr.ne').1 (congrArg Subtype.val he))⟩
  let g (y : Punctured c r hr.le) : Exterior c r :=
    ⟨inversion c r y.val.val, by
      change ¬ dist (inversion c r y.val.val) c < r
      rw [not_lt, dist_inversion_center, le_div_iff₀ (dist_pos.mpr (hp y))]
      simpa only [pow_two] using mul_le_mul_of_nonneg_left y.val.property hr.le⟩
  let h : Exterior c r ≃ₜ Punctured c r hr.le :=
    { toFun := f
      invFun := g
      left_inv := fun x => Subtype.ext (inversion_inversion c hr.ne' x.val)
      right_inv := fun y => Subtype.ext (Subtype.ext (inversion_inversion c hr.ne' y.val.val))
      continuous_toFun := (continuous_const.inversion continuous_const continuous_subtype_val hn)
        |>.subtype_mk _ |>.subtype_mk _
      continuous_invFun := (continuous_const.inversion continuous_const
        (continuous_subtype_val.comp continuous_subtype_val) hp).subtype_mk _ }
  have hne : ¬ CompactSpace (Exterior c r) := by
    intro hc
    have hcompact : IsCompact ((ball c r)ᶜ : Set E) := isCompact_iff_compactSpace.mpr hc
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall c).1 hcompact.isBounded
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    let t := (r + |R| + 1) / ‖u‖
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hd : dist (t • u + c) c = r + |R| + 1 := by
      rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)
    have hx : t • u + c ∈ ((ball c r)ᶜ : Set E) := by
      change ¬ dist (t • u + c) c < r
      rw [hd]
      linarith [abs_nonneg R]
    have hb : dist (t • u + c) c ≤ R := hR hx
    rw [hd] at hb
    linarith [le_abs_self R]
  let j (x : Exterior c r) := (h x).val
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp h.isEmbedding
  have hRange : range j = {center c r hr.le}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (h x).property
    · intro hy
      obtain ⟨x, hx⟩ := h.surjective (⟨y, hy⟩ : Punctured c r hr.le)
      exact ⟨x, congrArg Subtype.val hx⟩
  let H := OnePoint.equivOfIsEmbeddingOfRangeEq (center c r hr.le) j hj hRange
  exact ⟨hne, h, H, fun _ => rfl, rfl, fun _ => rfl⟩
