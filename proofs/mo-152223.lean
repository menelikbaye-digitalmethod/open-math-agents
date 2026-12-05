import OMAStatements.S_mo_152223

namespace OMA.P_mo_152223

open OMA.S_mo_152223

private def p0Disk : Disk := ⟨0, by simp⟩

private lemma disk_ne_zero_norm {z : Disk} (hz : z ≠ p0Disk) :
    0 < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1 := by
  have hne : (z : ℂ) ≠ 0 := fun h => hz (Subtype.ext h)
  have hle : ‖(z : ℂ)‖ ≤ 1 := by
    have hz' := z.2
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    exact hz'
  exact ⟨norm_pos_iff.mpr hne, hle⟩

private noncomputable def diskPuncturedHomeoCylinder :
    {z : Disk // z ≠ p0Disk} ≃ₜ Cylinder where
  toFun z :=
    (⟨(z.1 : ℂ) / (‖(z.1 : ℂ)‖ : ℂ), by
      have hpos := (disk_ne_zero_norm z.2).1
      simp only [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, div_self hpos.ne']⟩,
     ⟨‖(z.1 : ℂ)‖, disk_ne_zero_norm z.2⟩)
  invFun ur :=
    ⟨⟨(ur.2.1 : ℂ) * (ur.1 : ℂ), by
      have hu : ‖(ur.1 : ℂ)‖ = 1 := by
        have h := ur.1.2
        rwa [Metric.mem_sphere, dist_zero_right] at h
      simp only [Disk, Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ur.2.2.1.le, hu, mul_one, ur.2.2.2]⟩,
     fun h => by
      have h0 : (ur.2.1 : ℂ) * (ur.1 : ℂ) = 0 := congrArg Subtype.val h
      have hu : (ur.1 : ℂ) ≠ 0 := by
        intro hz
        have h1 : ‖(ur.1 : ℂ)‖ = 1 := by
          have h' := ur.1.2
          rwa [Metric.mem_sphere, dist_zero_right] at h'
        rw [hz, norm_zero] at h1
        norm_num at h1
      rcases mul_eq_zero.mp h0 with hr | hu0
      · have hr0 : ur.2.1 = 0 := Complex.ofReal_eq_zero.mp hr
        linarith [ur.2.2.1]
      · exact hu hu0⟩
  left_inv z := by
    ext
    have hpos := (disk_ne_zero_norm z.2).1
    have hne : (‖(z.1 : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    change (‖(z.1 : ℂ)‖ : ℂ) * ((z.1 : ℂ) / (‖(z.1 : ℂ)‖ : ℂ)) = (z.1 : ℂ)
    exact mul_div_cancel₀ _ hne
  right_inv ur := by
    have hu : ‖(ur.1 : ℂ)‖ = 1 := by
      have h := ur.1.2
      rwa [Metric.mem_sphere, dist_zero_right] at h
    have hnorm : ‖(ur.2.1 : ℂ) * (ur.1 : ℂ)‖ = ur.2.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ur.2.2.1.le, hu, mul_one]
    ext
    · change ((ur.2.1 : ℂ) * (ur.1 : ℂ)) / (‖(ur.2.1 : ℂ) * (ur.1 : ℂ)‖ : ℂ) = (ur.1 : ℂ)
      rw [hnorm]
      have hr : (ur.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ur.2.2.1.ne'
      field_simp
    · change ‖(ur.2.1 : ℂ) * (ur.1 : ℂ)‖ = ur.2.1
      exact hnorm
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      refine Continuous.div (continuous_subtype_val.comp continuous_subtype_val) ?_ ?_
      · exact Complex.continuous_ofReal.comp (continuous_norm.comp
          (continuous_subtype_val.comp continuous_subtype_val))
      · intro z
        exact Complex.ofReal_ne_zero.mpr (disk_ne_zero_norm z.2).1.ne'
    · exact Continuous.subtype_mk
        (continuous_norm.comp (continuous_subtype_val.comp continuous_subtype_val)) _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)

private noncomputable def extendHomeoOfPunctured {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] (p : X)
    (e : {x : X // x ≠ p} ≃ₜ {z : Disk // z ≠ p0Disk}) : X ≃ₜ Disk := by
  classical
  let toFun : X → Disk := fun x => if h : x = p then p0Disk else (e ⟨x, h⟩).1
  let invFun : Disk → X := fun z => if h : z = p0Disk then p else (e.symm ⟨z, h⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases hx : x = p
    · subst hx
      simp [toFun, invFun]
    · simp [toFun, invFun, hx, (e ⟨x, hx⟩).2]
  have hright : Function.RightInverse invFun toFun := by
    intro z
    by_cases hz : z = p0Disk
    · subst hz
      simp [toFun, invFun]
    · simp [toFun, invFun, hz, (e.symm ⟨z, hz⟩).2]
  let eqv : X ≃ Disk := ⟨toFun, invFun, hleft, hright⟩
  have hcont : Continuous toFun := by
    have : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    have hclosed_pre : ∀ F : Set Disk, IsClosed F → p0Disk ∉ F → IsClosed (toFun ⁻¹' F) := by
      intro F hF h0
      have hF_comp : IsCompact F := hF.isCompact
      let Fsub : Set {z : Disk // z ≠ p0Disk} := Subtype.val ⁻¹' F
      have hind : Topology.IsInducing (Subtype.val : {z : Disk // z ≠ p0Disk} → Disk) :=
        Topology.IsInducing.subtypeVal
      have hFsub_comp : IsCompact Fsub := by
        rw [hind.isCompact_iff]
        have himg : Subtype.val '' Fsub = F := by
          ext z
          simp only [Fsub, Set.mem_image, Set.mem_preimage]
          constructor
          · rintro ⟨⟨z', _⟩, hz', rfl⟩; exact hz'
          · intro hz; exact ⟨⟨z, fun h => h0 (h ▸ hz)⟩, hz, rfl⟩
        rw [himg]
        exact hF_comp
      have hXsub_comp : IsCompact (e.symm '' Fsub) := hFsub_comp.image e.symm.continuous
      have hX_comp : IsCompact (Subtype.val '' (e.symm '' Fsub)) :=
        hXsub_comp.image continuous_subtype_val
      have heq_img : Subtype.val '' (e.symm '' Fsub) = toFun ⁻¹' F := by
        ext x
        simp only [Set.mem_image, Set.mem_preimage, Fsub]
        constructor
        · rintro ⟨⟨x', hx'⟩, ⟨z, hzF, hzx⟩, hxx⟩
          dsimp only at hxx
          subst hxx
          have he : e ⟨x', hx'⟩ = z := (e.symm_apply_eq.mp hzx).symm
          simpa [toFun, hx', he] using hzF
        · intro hxF
          by_cases hx : x = p
          · exfalso; subst hx; simp [toFun] at hxF; exact h0 hxF
          · refine ⟨⟨x, hx⟩, ⟨e ⟨x, hx⟩, ?_, e.symm_apply_apply _⟩, rfl⟩
            simpa [toFun, hx] using hxF
      rw [← heq_img]
      exact hX_comp.isClosed
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = p
    · subst hx
      rw [ContinuousAt, tendsto_nhds]
      intro U hU hpU
      simp only [toFun, dif_pos rfl] at hpU
      have hcl := hclosed_pre Uᶜ hU.isClosed_compl (by simp [hpU])
      have hopen : IsOpen (toFun ⁻¹' U) := by
        have h := hcl.isOpen_compl
        rw [Set.preimage_compl, compl_compl] at h
        exact h
      exact hopen.mem_nhds (by simp [toFun, hpU])
    · have hne_open : IsOpen {y : X | y ≠ p} := isOpen_ne
      have hcomp : ContinuousOn toFun {y : X | y ≠ p} := by
        have hc : Continuous (fun y : {y : X // y ≠ p} => (e y).1) :=
          continuous_subtype_val.comp e.continuous
        rw [continuousOn_iff_continuous_domRestrict]
        refine hc.congr ?_
        intro ⟨y, hy⟩
        simp [toFun, dif_neg hy]
      exact hcomp.continuousAt (hne_open.mem_nhds hx)
  exact hcont.homeoOfEquivCompactToT2 (f := eqv)

theorem solution_aux : type_of% @OMA.S_mo_152223.main := by
  intro X _
  constructor
  · rintro ⟨e⟩
    have : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    refine ⟨e.symm.compactSpace, e.isEmbedding.t2Space, e.symm p0Disk, ⟨?_⟩⟩
    let e' : {x : X // x ≠ e.symm p0Disk} ≃ₜ {z : Disk // z ≠ p0Disk} :=
      { toFun := fun x => ⟨e x.1, fun h => x.2 (e.injective (h.trans (e.apply_symm_apply p0Disk).symm))⟩
        invFun := fun z => ⟨e.symm z.1, fun h => z.2 (e.symm.injective h)⟩
        left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
        continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _ }
    exact e'.trans diskPuncturedHomeoCylinder
  · rintro ⟨_, _, p, ⟨hC⟩⟩
    exact ⟨extendHomeoOfPunctured p (hC.trans diskPuncturedHomeoCylinder.symm)⟩

end OMA.P_mo_152223

theorem OMA.solution : type_of% @OMA.S_mo_152223.main := OMA.P_mo_152223.solution_aux
