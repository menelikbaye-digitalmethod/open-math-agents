import OMAStatements.S_mo_80910

open Set MeasureTheory OMA.S_mo_80910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro shortPaths
  let upper : Set ℂ := {z | 4 < z.im}
  let left : Set ℂ := {z | z.re < -(1 / 2 : ℝ)}
  let right : Set ℂ := {z | (1 / 2 : ℝ) < z.re}
  let D := upper ∪ left ∪ right
  have upperLeft : (upper ∩ left).Nonempty := by
    refine ⟨-1 + 5 * Complex.I, ?_⟩
    norm_num [upper, left, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re]
  have upperRight : (upper ∩ right).Nonempty := by
    refine ⟨1 + 5 * Complex.I, ?_⟩
    norm_num [upper, right, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re]
  have upperConnected : IsConnected upper :=
    ((convex_Ioi (4 : ℝ)).linear_preimage Complex.imCLM.toLinearMap).isConnected
      (upperLeft.mono inter_subset_left)
  have leftConnected : IsConnected left :=
    ((convex_Iio (-(1 / 2 : ℝ))).linear_preimage Complex.reCLM.toLinearMap).isConnected
      (upperLeft.mono inter_subset_right)
  have rightConnected : IsConnected right :=
    ((convex_Ioi (1 / 2 : ℝ)).linear_preimage Complex.reCLM.toLinearMap).isConnected
      (upperRight.mono inter_subset_right)
  have connected : IsConnected D :=
    IsConnected.union (upperRight.mono (inter_subset_inter_left _ subset_union_left))
      (IsConnected.union upperLeft upperConnected leftConnected) rightConnected
  have domain : Domain D :=
    ⟨((isOpen_lt continuous_const Complex.continuous_im).union
        (isOpen_lt Complex.continuous_re continuous_const)).union
        (isOpen_lt continuous_const Complex.continuous_re), connected, connected.nonempty⟩
  have null : NullProjections (∅ : Set ℂ) := by
    simp [NullProjections]
  have start : (-1 : ℂ) ∈ D \ (∅ : Set ℂ) := by
    norm_num [D, upper, left, right]
  have finish : (1 : ℂ) ∈ D \ (∅ : Set ℂ) := by
    norm_num [D, upper, left, right]
  obtain ⟨p, hp, hp0, hp1, inside, length⟩ :=
    shortPaths D ∅ domain (empty_subset D) null (-1) 1 start finish 1 zero_lt_one
  have continuousRe : ContinuousOn (fun t => (p t).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hp
  obtain ⟨t, ht, hre⟩ := intermediate_value_Icc zero_le_one continuousRe
    (show (0 : ℝ) ∈ Icc (p 0).re (p 1).re by norm_num [hp0, hp1])
  have height : 4 < (p t).im := by
    have memD := (inside t ht).1
    norm_num [D, upper, left, right, hre] at memD
    exact memD
  have leg (z : ℂ) (hz : z.im = 0) : ENNReal.ofReal 4 ≤ edist (p t) z := by
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm]
    have h := Complex.abs_im_le_norm (p t - z)
    rw [Complex.sub_im, hz, sub_zero, abs_of_pos (by linarith)] at h
    linarith
  have subdivide : eVariationOn p (Icc 0 t) + eVariationOn p (Icc t 1) =
      eVariationOn p (Icc 0 1) := by
    simpa only [univ_inter] using
      eVariationOn.Icc_add_Icc p (s := univ) ht.1 ht.2 (mem_univ t)
  have firstLeg := eVariationOn.edist_le p (right_mem_Icc.mpr ht.1) (left_mem_Icc.mpr ht.1)
  have lastLeg := eVariationOn.edist_le p (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2)
  have lowerBound : ENNReal.ofReal (4 + 4) ≤ eVariationOn p (Icc 0 1) := by
    rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 4) (by norm_num), ← subdivide]
    exact add_le_add ((leg (p 0) (by simp [hp0])).trans firstLeg)
      ((leg (p 1) (by simp [hp1])).trans lastLeg)
  have endpointDist : dist (-1 : ℂ) 1 = 2 := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, one_add_one_eq_two]
    norm_num
  have impossible := lowerBound.trans length
  rw [endpointDist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2 + 1)] at impossible
  norm_num at impossible
