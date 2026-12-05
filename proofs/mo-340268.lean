import OMAStatements.S_mo_340268

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_340268

private noncomputable def height (m : ℕ) (x : B m) := Real.sqrt (1 - q m x.val)

private theorem height_sq (m : ℕ) (x : B m) : height m x ^ 2 = 1 - q m x.val :=
  Real.sq_sqrt (sub_nonneg.mpr x.property)

private theorem height_continuous (m : ℕ) : Continuous (height m) := by
  apply Real.continuous_sqrt.comp
  apply continuous_const.sub
  exact continuous_finsetSum _ (fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow 2)

theorem OMA.solution : type_of% @OMA.S_mo_340268.main := by
  intro m
  let f : B m → C m := fun x => ⟨(x.val, height m x), by
    change q m x.val + height m x ^ 2 = 1
    rw [height_sq]
    ring⟩
  let g : B m → C m := fun x => ⟨(x.val, -height m x), by
    change q m x.val + (-height m x) ^ 2 = 1
    rw [neg_sq, height_sq]
    ring⟩
  have hf : Continuous f := (continuous_subtype_val.prodMk (height_continuous m)).subtype_mk _
  have hg : Continuous g := (continuous_subtype_val.prodMk (height_continuous m).neg).subtype_mk _
  refine ⟨f, g, hf, fun _ _ h => Subtype.ext (congrArg (fun z : C m => z.val.1) h),
    hg, fun _ _ h => Subtype.ext (congrArg (fun z : C m => z.val.1) h), ?_, ?_⟩
  · intro x hx
    apply Subtype.ext
    simp [f, g, height, hx]
  · rintro ⟨H, hc, hi, hstart, hend, hfix⟩
    let o : B m := ⟨0, by simp [q]⟩
    let h := fun t => (H t o).val.2
    have hcont : Continuous h := continuous_snd.comp (continuous_subtype_val.comp
      (hc.comp (continuous_id.prodMk (continuous_const (y := o)))))
    have h0 : h 0 = 1 := by
      change (H 0 o).val.2 = 1
      rw [hstart]
      simp [f, height, o, q]
    have h1 : h 1 ≤ 0 := by
      have hm : H 1 o ∈ Set.range g := hend ▸ Set.mem_range_self o
      obtain ⟨x, hx⟩ := hm
      change (H 1 o).val.2 ≤ 0
      rw [← hx]
      exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1)
      hcont.continuousOn (show 0 ∈ Set.Icc (h 1) (h 0) from ⟨h1, by rw [h0]; norm_num⟩)
    change (H t o).val.2 = 0 at hzero
    have heq := (H t o).property
    rw [hzero] at heq
    have hq : q m (H t o).val.1 = 1 := by simpa using heq
    let b : B m := ⟨(H t o).val.1, hq.le⟩
    have hb : q m b.val = 1 := hq
    have him : H t b = H t o := by
      rw [hfix t ht b hb]
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change height m b = (H t o).val.2
        simp [height, hb, hzero]
    have hbo : b = o := hi t ht him
    rw [hbo] at hb
    simpa [o, q] using hb
