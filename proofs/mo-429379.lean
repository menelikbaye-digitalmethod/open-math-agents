import OMAStatements.S_mo_429379

namespace OMA.X_mo_429379

open OMA.S_mo_429379 MeasureTheory Set

private lemma lift_form (F : ℝ ≃ₜ ℝ) (hF : MeasurePreserving F volume volume) :
    (∀ x : ℝ, F x = F 0 + x) ∨ (∀ x : ℝ, F x = F 0 - x) := by
  have mono := F.continuous.strictMono_of_inj F.injective
  have len (x : ℝ) : |F x - F 0| = |x| := by
    have him : F '' uIcc 0 x = uIcc (F 0) (F x) := by
      rcases mono with h | h
      · exact F.continuous.continuousOn.image_uIcc_of_monotoneOn (h.monotone.monotoneOn _)
      · exact F.continuous.continuousOn.image_uIcc_of_antitoneOn (h.antitone.antitoneOn _)
    have hm := hF.measure_preimage (measurableSet_uIcc (a := F 0) (b := F x)).nullMeasurableSet
    rw [← him, Set.preimage_image_eq _ F.injective, him] at hm
    rw [Real.volume_interval, Real.volume_interval, sub_zero] at hm
    exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).mp hm.symm
  rcases mono with h | h
  · left
    intro x
    have hx := len x
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg (sub_nonneg.mpr (h.monotone hp)), abs_of_nonneg hp] at hx
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (h.monotone hn)), abs_of_nonpos hn] at hx
      linarith
  · right
    intro x
    have hx := len x
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonpos (sub_nonpos.mpr (h.antitone hp)), abs_of_nonneg hp] at hx
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr (h.antitone hn)), abs_of_nonpos hn] at hx
      linarith

private lemma preserves_dist (f : Diffs) (x y : OMA.S_mo_429379.Circle) :
    dist (f.val x) (f.val y) = dist x y := by
  obtain ⟨F, _, _, hF, _, lift⟩ := f.property
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      rw [lift, lift]
      rcases lift_form F hF with form | form
      · simp only [form x, form y, AddCircle.coe_add, dist_add_left]
      · simp only [form x, form y, sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, dist_add_left, dist_neg_neg]

private lemma no_mixing (f : Diffs) : ¬ weaklyMixing f := by
  intro he
  let μ := (volume : Measure OMA.S_mo_429379.Circle).prod (volume : Measure OMA.S_mo_429379.Circle)
  let q : OMA.S_mo_429379.Circle × OMA.S_mo_429379.Circle → ℝ := fun z => dist z.1 z.2
  have hq : Continuous q := continuous_fst.dist continuous_snd
  let b : OMA.S_mo_429379.Circle := ((1/2 : ℝ) : OMA.S_mo_429379.Circle)
  have hd : dist b 0 = 1/2 := by
    rw [dist_zero_right]
    simpa [b] using AddCircle.norm_half_period_eq (1 : ℝ)
  let S := {z | q z < 1/4}
  let U := {z | 1/4 < q z}
  have hS : IsOpen S := isOpen_lt hq continuous_const
  have hU : IsOpen U := isOpen_lt continuous_const hq
  have hs : S.Nonempty := ⟨(0, 0), by change dist (0 : OMA.S_mo_429379.Circle) 0 < 1/4; norm_num⟩
  have hu : U.Nonempty := ⟨(b, 0), by change 1/4 < dist b 0; rw [hd]; norm_num⟩
  have hsubset : U ⊆ Sᶜ := by
    intro z hz
    change 1/4 < q z at hz
    change ¬ q z < 1/4
    exact not_lt.mpr hz.le
  have hi : (Prod.map f.val f.val) ⁻¹' S = S := by
    ext z
    change dist (f.val z.1) (f.val z.2) < 1/4 ↔ dist z.1 z.2 < 1/4
    rw [preserves_dist]
  rcases he.toPreErgodic.measure_self_or_compl_eq_zero hS.measurableSet hi with h | h
  · exact (hS.measure_pos μ hs).ne' h
  · exact ((hU.measure_pos μ hu).trans_le (measure_mono hsubset)).ne' h

end OMA.X_mo_429379

open OMA.S_mo_429379 OMA.X_mo_429379 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429379.main) := by
  rintro ⟨T, hd, _⟩
  let _ := T
  have hid : admissible (Homeomorph.refl _) := by
    refine ⟨Homeomorph.refl ℝ, contDiff_id, contDiff_id, MeasureTheory.MeasurePreserving.id _,
      .inl (fun _ => rfl), fun _ => rfl⟩
  have hempty : {f : Diffs | weaklyMixing f} = ∅ := Set.eq_empty_iff_forall_notMem.mpr no_mixing
  have hm := hd (⟨Homeomorph.refl _, hid⟩ : Diffs)
  rw [hempty, closure_empty] at hm
  exact hm
