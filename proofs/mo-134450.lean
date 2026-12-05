import OMAStatements.S_mo_134450

-- Credit: @i-kacba
-- A smooth loop with its common endpoint deleted has bounded length,
-- but its two ends cannot both be sent uniformly continuously to an open interval.

namespace OMA.Mo134450

open OMA.S_mo_134450 Set

noncomputable section

private abbrev Interval := Ioo (0 : ℝ) 1

private def cubeInterval : cube 1 ≃ₜ Interval where
  toFun x := ⟨x.val 0, x.property 0⟩
  invFun t := ⟨WithLp.toLp 2 (fun _ : Fin 1 => t.val), fun _ => t.property⟩
  left_inv x := by
    apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  right_inv _ := rfl
  continuous_toFun := ((PiLp.continuous_apply 2 (β := fun _ : Fin 1 => ℝ) 0).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun t : Interval => WithLp.toLp 2 (fun _ : Fin 1 => t.val)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
        (continuous_pi fun _ => continuous_subtype_val)
    exact h.subtype_mk _

private def weight (t : ℝ) : ℝ := t * (1 - t)

private def curve (t : ℝ) : E 2 :=
  WithLp.toLp 2 ![1 / 2 + weight t / 8, 1 / 2 + weight t * t / 8]

private theorem curve_zero_one : curve 0 = curve 1 := by
  ext i
  fin_cases i <;> norm_num [curve, weight]

private theorem curve_smooth : ContDiff ℝ 1 curve := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun t : ℝ => 1 / 2 + t * (1 - t) / 8)
    fun_prop
  · change ContDiff ℝ 1 (fun t : ℝ => 1 / 2 + t * (1 - t) * t / 8)
    fun_prop

private def recover (x : E 2) : ℝ := (x 1 - 1 / 2) / (x 0 - 1 / 2)

private theorem weight_pos (t : Interval) : 0 < weight t.val :=
  mul_pos t.property.1 (sub_pos.mpr t.property.2)

private theorem recover_curve (t : Interval) : recover (curve t.val) = t.val := by
  have hw : weight t.val ≠ 0 := (weight_pos t).ne'
  change (1 / 2 + weight t.val * t.val / 8 - 1 / 2) /
    (1 / 2 + weight t.val / 8 - 1 / 2) = t.val
  rw [add_sub_cancel_left, add_sub_cancel_left]
  field_simp

private def arc : Set (E 2) := Set.range (fun t : Interval => curve t.val)

private def point (t : Interval) : arc := ⟨curve t.val, ⟨t, rfl⟩⟩

private theorem arc_in_cube : arc ⊆ cube 2 := by
  rintro _ ⟨t, rfl⟩ i
  have hw : 0 < weight t.val := weight_pos t
  have hw₁ : weight t.val ≤ 1 := by
    calc
      weight t.val ≤ t.val * 1 := mul_le_mul_of_nonneg_left (by linarith [t.property.1])
        t.property.1.le
      _ ≤ 1 := by simpa using t.property.2.le
  have hwt₀ : 0 ≤ weight t.val * t.val := mul_nonneg hw.le t.property.1.le
  have hwt₁ : weight t.val * t.val ≤ 1 := by
    calc
      weight t.val * t.val ≤ weight t.val * 1 := mul_le_mul_of_nonneg_left t.property.2.le hw.le
      _ ≤ 1 := by simpa using hw₁
  fin_cases i
  · change (0 : ℝ) < 1 / 2 + weight t.val / 8 ∧ 1 / 2 + weight t.val / 8 < 1
    constructor <;> linarith
  · change (0 : ℝ) < 1 / 2 + weight t.val * t.val / 8 ∧
      1 / 2 + weight t.val * t.val / 8 < 1
    constructor <;> linarith

private def arcHomeo : Interval ≃ₜ arc where
  toFun := point
  invFun x := ⟨recover x.val, by
    rcases x.property with ⟨t, ht⟩
    rw [← ht, recover_curve t]
    exact t.property⟩
  left_inv t := Subtype.ext (recover_curve t)
  right_inv x := by
    apply Subtype.ext
    rcases x.property with ⟨t, ht⟩
    change curve (recover x.val) = x.val
    rw [← ht, recover_curve t]
  continuous_toFun := (curve_smooth.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold recover
    apply Continuous.div
    · exact ((PiLp.continuous_apply 2 (β := fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val).sub continuous_const
    · exact ((PiLp.continuous_apply 2 (β := fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).sub continuous_const
    · intro x
      rcases x.property with ⟨t, ht⟩
      rw [← ht]
      change 1 / 2 + weight t.val / 8 - 1 / 2 ≠ 0
      have := weight_pos t
      linarith

private theorem bounded_arc : BoundedSlices (cubeInterval.trans arcHomeo) := by
  obtain ⟨K, hK⟩ := curve_smooth.contDiffOn.exists_lipschitzOnWith (by decide)
    (convex_Icc (0 : ℝ) 1) isCompact_Icc
  have hvar : eVariationOn curve (Icc (0 : ℝ) 1) ≤ (K : ENNReal) := by
    have h := hK.comp_eVariationOn_le (g := id) (fun _ hx => hx)
    change eVariationOn curve (Icc (0 : ℝ) 1) ≤ (K : ENNReal) *
      eVariationOn id (Icc (0 : ℝ) 1) at h
    simpa [eVariationOn_id_Icc] using h
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro i x
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have heq (t : Interval) :
      ((cubeInterval.trans arcHomeo) (replaceCoordinate x 0 t) : E 2) = curve t.val := by
    rw [Homeomorph.trans_apply]
    change curve (Function.update (fun j => x.val j) 0 t.val 0) = curve t.val
    rw [Function.update_self]
  simp only [heq]
  have hrestr : eVariationOn (fun t : Interval => curve t.val) univ ≤
      eVariationOn curve (Icc (0 : ℝ) 1) :=
    eVariationOn.comp_le_of_monotoneOn curve Subtype.val (fun _ _ _ _ h => h)
      (fun t _ => ⟨t.property.1.le, t.property.2.le⟩)
  refine hrestr.trans_lt (hvar.trans_lt ?_)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

private theorem dist_one (x y : ball 1) :
    dist x y = dist (x.val 0) (y.val 0) := by
  change dist x.val y.val = _
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]

private theorem inverse_not_uniform (G : ball 1 ≃ₜ arc) : ¬ UniformContinuous G.symm := by
  intro hG
  let h : Interval → ℝ := fun t => (G.symm (point t)).val 0
  have hcont : Continuous h := (PiLp.continuous_apply 2 (β := fun _ : Fin 1 => ℝ) 0).comp
    (continuous_subtype_val.comp (G.symm.continuous.comp arcHomeo.continuous))
  have hinj : Function.Injective h := by
    intro x y hxy
    apply arcHomeo.injective
    apply G.symm.injective
    apply Subtype.ext
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change h x = h y
    exact hxy
  let a : Interval := ⟨1 / 3, by constructor <;> norm_num⟩
  let b : Interval := ⟨2 / 3, by constructor <;> norm_num⟩
  have hab : a < b := by change (1 : ℝ) / 3 < 2 / 3; norm_num
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp hG
    (dist (h a) (h b)) (dist_pos.mpr (hinj.ne hab.ne))
  have hc : Continuous (fun t : ℝ => dist (curve t) (curve (1 - t))) :=
    curve_smooth.continuous.dist (curve_smooth.continuous.comp (continuous_const.sub continuous_id))
  obtain ⟨η, hη, hgap⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) δ hδ
  let s : ℝ := min (1 / 4) (η / 2)
  have hs₀ : 0 < s := lt_min (by norm_num) (by positivity)
  have hs₁ : s ≤ 1 / 4 := min_le_left _ _
  have hsη : s < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let x : Interval := ⟨s, hs₀, by linarith⟩
  let y : Interval := ⟨1 - s, by linarith, by linarith⟩
  have hxa : x ≤ a := by change s ≤ (1 : ℝ) / 3; linarith
  have hby : b ≤ y := by change (2 : ℝ) / 3 ≤ 1 - s; linarith
  have hsmall : dist (point x) (point y) < δ := by
    change dist (curve s) (curve (1 - s)) < δ
    have hg := hgap (x := s) (by simpa [Real.dist_eq, abs_of_pos hs₀] using hsη)
    simpa [curve_zero_one, Real.dist_eq, abs_of_nonneg dist_nonneg] using hg
  have hdist := hclose hsmall
  rw [dist_one] at hdist
  change dist (h x) (h y) < dist (h a) (h b) at hdist
  simp only [Real.dist_eq] at hdist
  let hExt (t : ℝ) := if ht : t ∈ Ioo (0 : ℝ) 1 then h ⟨t, ht⟩ else 0
  have hExt_eq (t : Interval) : hExt t.val = h t := dif_pos t.property
  have hExt_cont : ContinuousOn hExt (Ioo (0 : ℝ) 1) :=
    continuousOn_iff_continuous_restrict.mpr (hcont.congr fun t => (hExt_eq t).symm)
  have hExt_inj : InjOn hExt (Ioo (0 : ℝ) 1) := by
    intro t ht u hu he
    have hs : h (⟨t, ht⟩ : Interval) = h ⟨u, hu⟩ := by
      rw [← hExt_eq, ← hExt_eq]
      exact he
    exact congrArg Subtype.val (hinj hs)
  have hmono_or : StrictMono h ∨ StrictAnti h :=
    (hExt_cont.strictMonoOn_of_injOn_Ioo (by norm_num) hExt_inj).imp
      (fun hm x y hxy => by simpa only [hExt_eq] using hm x.property y.property hxy)
      (fun hm x y hxy => by simpa only [hExt_eq] using hm x.property y.property hxy)
  rcases hmono_or with hmono | hanti
  · have ha := hmono.monotone hxa
    have hb := hmono.monotone hby
    have hab' := hmono hab
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hdist
    linarith
  · have ha := hanti.antitone hxa
    have hb := hanti.antitone hby
    have hab' := hanti hab
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hdist
    linarith

end

end OMA.Mo134450

open OMA.S_mo_134450 OMA.Mo134450 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134450.main) := by
  intro h
  obtain ⟨G, _, hG⟩ := h 1 2 arc (by decide) arc_in_cube
    ⟨cubeInterval.trans arcHomeo, bounded_arc⟩
  exact inverse_not_uniform G hG
