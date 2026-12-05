import OMAStatements.S_mo_503168

open MeasureTheory OMA.S_mo_503168
open scoped ENNReal

private noncomputable def mkPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp]
private lemma mkPt_zero (x y : ℝ) : (mkPt x y) 0 = x := rfl

@[simp]
private lemma mkPt_one (x y : ℝ) : (mkPt x y) 1 = y := rfl

private lemma pt_eq_mkPt (p : EuclideanSpace ℝ (Fin 2)) : p = mkPt (p 0) (p 1) := by
  ext i
  fin_cases i <;> rfl

private noncomputable def pProj (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -Real.sin θ * x 0 + Real.cos θ * x 1

private lemma proj_eq_image (E : Set (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) :
    proj E θ = pProj θ '' E := rfl

private lemma isometry_vert (x₀ : ℝ) : Isometry (fun y : ℝ => mkPt x₀ y) := by
  refine Isometry.of_dist_eq fun y₁ y₂ => ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]
  exact Real.sqrt_sq_eq_abs _

private lemma isometry_horiz (y₀ : ℝ) : Isometry (fun x : ℝ => mkPt x y₀) := by
  refine Isometry.of_dist_eq fun x₁ x₂ => ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]
  exact Real.sqrt_sq_eq_abs _

private lemma hausdorff_vert (x₀ : ℝ) (S : Set ℝ) :
    μH[1] ((fun y : ℝ => mkPt x₀ y) '' S) = volume S := by
  rw [(isometry_vert x₀).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

private lemma hausdorff_horiz (y₀ : ℝ) (S : Set ℝ) :
    μH[1] ((fun x : ℝ => mkPt x y₀) '' S) = volume S := by
  rw [(isometry_horiz y₀).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

private lemma volume_image_affine (b c : ℝ) (S : Set ℝ) :
    volume ((fun t : ℝ => b + c * t) '' S) = ENNReal.ofReal |c| * volume S := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, add_zero, abs_zero, ENNReal.ofReal_zero, zero_mul]
    rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · simp
    · have : (fun _ : ℝ => b) '' S = {b} := by
        ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨t₀, ht₀, h.symm⟩⟩
      rw [this, measure_singleton]
  · have heq : (fun t : ℝ => b + c * t) '' S =
        (fun u : ℝ => b + u) '' ((fun t : ℝ => c * t) '' S) := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, h⟩; exact ⟨c * x, ⟨x, hx, rfl⟩, by linarith⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩; exact ⟨x, hx, by linarith⟩
    have htrans : Isometry (fun u : ℝ => b + u) := Isometry.of_dist_eq fun u₁ u₂ => by
      simp [Real.dist_eq]
    rw [heq, ← hausdorffMeasure_real, htrans.hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real]
    have hmul : (fun t : ℝ => c * t) '' S = (fun y : ℝ => c⁻¹ * y) ⁻¹' S := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨t, ht, rfl⟩
        simpa [← mul_assoc, inv_mul_cancel₀ hc] using ht
      · intro hy
        exact ⟨c⁻¹ * y, hy, by rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]⟩
    rw [hmul, Real.volume_preimage_mul_left (inv_ne_zero hc)]
    simp [inv_inv]

private lemma integral_abs_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    rw [intervalIntegral.integral_congr (g := Real.cos) fun θ hθ => by
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)]
    simp [integral_cos]
  have h2 : ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos θ| = 1 := by
    rw [intervalIntegral.integral_congr (g := fun θ => -Real.cos θ) fun θ hθ => by
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2]))]
    simp [intervalIntegral.integral_neg, integral_cos]
  have h3 : ∫ θ in Real.pi..(3 * Real.pi / 2), |Real.cos θ| = 1 := by
    have heq : ∫ θ in Real.pi..(3 * Real.pi / 2), |Real.cos θ| =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos (θ + Real.pi)| := by
      have := intervalIntegral.integral_comp_add_right (fun θ => |Real.cos θ|) Real.pi
        (a := 0) (b := Real.pi / 2)
      simpa [show (0 : ℝ) + Real.pi = Real.pi by ring,
        show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring] using this.symm
    rw [heq]
    simp only [Real.cos_add_pi, abs_neg]
    exact h1
  have h4 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| = 1 := by
    have heq : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| =
        ∫ θ in (Real.pi / 2)..Real.pi, |Real.cos (θ + Real.pi)| := by
      have := intervalIntegral.integral_comp_add_right (fun θ => |Real.cos θ|) Real.pi
        (a := Real.pi / 2) (b := Real.pi)
      simpa [show Real.pi / 2 + Real.pi = 3 * Real.pi / 2 by ring,
        show Real.pi + Real.pi = 2 * Real.pi by ring] using this.symm
    rw [heq]
    simp only [Real.cos_add_pi, abs_neg]
    exact h2
  have hc : Continuous (fun θ : ℝ => |Real.cos θ|) := by fun_prop
  have ha1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (Real.pi / 2)) (hc.intervalIntegrable (Real.pi / 2) Real.pi)
  have ha2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (3 * Real.pi / 2))
  have ha3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 (3 * Real.pi / 2)) (hc.intervalIntegrable (3 * Real.pi / 2) (2 * Real.pi))
  linarith

private lemma integral_abs_sin_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.sin θ| = 4 := by
  have h1 : ∫ θ in (0 : ℝ)..Real.pi, |Real.sin θ| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin) fun θ hθ => by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
    simp [integral_sin]
    norm_num
  have h2 : ∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ| = 2 := by
    have heq : ∫ θ in Real.pi..(2 * Real.pi), |Real.sin θ| =
        ∫ θ in (0 : ℝ)..Real.pi, |Real.sin (θ + Real.pi)| := by
      have := intervalIntegral.integral_comp_add_right (fun θ => |Real.sin θ|) Real.pi
        (a := 0) (b := Real.pi)
      simpa [show Real.pi + Real.pi = 2 * Real.pi by ring] using this.symm
    rw [heq]
    simp only [Real.sin_add_pi, abs_neg]
    exact h1
  have hc : Continuous (fun θ : ℝ => |Real.sin θ|) := by fun_prop
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 Real.pi) (hc.intervalIntegrable Real.pi (2 * Real.pi))
  linarith

private lemma part_segment :
    let L : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0}
    cauchyArea2D L = 2 ∧ (μH[1] (frontier L)).toReal = 1 := by
  intro L
  have hL_eq : L = (fun x : ℝ => mkPt x 0) '' Set.Icc 0 1 := by
    ext p
    simp only [L, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hx0, hx1⟩
      have hp : mkPt (p 0) 0 = p := by rw [← hx1, ← pt_eq_mkPt p]
      exact ⟨p 0, hx0, hp⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
  have hL_closed : IsClosed L := by
    rw [hL_eq]
    exact (isometry_horiz 0).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc
  have hL_int : interior L = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    rcases Metric.isOpen_iff.mp isOpen_interior p hp with ⟨ε, hε, hball⟩
    have hp' : mkPt (p 0) (p 1 + ε / 2) ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        dist_self, zero_pow two_ne_zero, zero_add, Real.dist_eq, add_sub_cancel_left]
      rw [Real.sqrt_sq (abs_nonneg _), abs_of_pos (by linarith)]
      linarith
    have h1 := (interior_subset (hball hp')).2
    have h2 := (interior_subset hp).2
    change p 1 + ε / 2 = 0 at h1
    change p 1 = 0 at h2
    linarith
  have hfr : frontier L = L := by
    rw [hL_closed.frontier_eq, hL_int, Set.sdiff_empty]
  have hmeas : μH[1] (frontier L) = 1 := by
    rw [hfr, hL_eq, hausdorff_horiz, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hproj : ∀ θ : ℝ, volume.real (proj L θ) = |Real.sin θ| := by
    intro θ
    have himg : proj L θ = (fun x : ℝ => (0 : ℝ) + (-Real.sin θ) * x) '' Set.Icc 0 1 := by
      rw [proj_eq_image, hL_eq, Set.image_image]
      congr 1 with x
      simp [pProj]
    rw [himg, Measure.real_def, volume_image_affine, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      mul_one, abs_neg, ENNReal.toReal_ofReal (abs_nonneg _)]
  refine ⟨?_, ?_⟩
  · unfold cauchyArea2D
    simp_rw [hproj, integral_abs_sin_two_pi]
    norm_num
  · rw [hmeas, ENNReal.toReal_one]

private lemma part_square :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
    cauchyArea2D Q = 4 ∧ (μH[1] (frontier Q)).toReal = 4 := by
  intro Q
  have hQ_closed : IsClosed Q := by
    have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
      (EuclideanSpace.proj 0).continuous
    have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
      (EuclideanSpace.proj 1).continuous
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  have hQ_int : interior Q = {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1} := by
    apply subset_antisymm
    · intro x hx
      rcases Metric.isOpen_iff.mp isOpen_interior x hx with ⟨ε, hε, hball⟩
      have hmem : ∀ δ₀ δ₁ : ℝ, δ₀ ^ 2 + δ₁ ^ 2 < ε ^ 2 →
          mkPt (x 0 + δ₀) (x 1 + δ₁) ∈ Q := by
        intro δ₀ δ₁ hδ
        apply interior_subset (hball _)
        rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_two]
        simp only [mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.dist_eq, add_sub_cancel_left, sq_abs]
        rw [Real.sqrt_lt' hε]
        linarith
      have hx0l : 0 < x 0 := by
        have := (hmem (-min (ε / 2) 1) 0 (by
          have : 0 < min (ε / 2) 1 := lt_min (by linarith) zero_lt_one
          nlinarith [min_le_left (ε / 2) 1])).1
        have h' := (interior_subset hx).1
        simp only [mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Set.mem_Icc] at this h'
        nlinarith [min_le_left (ε / 2) 1, lt_min (by linarith : 0 < ε / 2) zero_lt_one]
      have hx0r : x 0 < 1 := by
        have := (hmem (min (ε / 2) 1) 0 (by
          have : 0 < min (ε / 2) 1 := lt_min (by linarith) zero_lt_one
          nlinarith [min_le_left (ε / 2) 1])).1
        simp only [mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Set.mem_Icc] at this
        nlinarith [min_le_left (ε / 2) 1, lt_min (by linarith : 0 < ε / 2) zero_lt_one]
      have hx1l : 0 < x 1 := by
        have := (hmem 0 (-min (ε / 2) 1) (by
          have : 0 < min (ε / 2) 1 := lt_min (by linarith) zero_lt_one
          nlinarith [min_le_left (ε / 2) 1])).2
        simp only [mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Set.mem_Icc] at this
        nlinarith [min_le_left (ε / 2) 1, lt_min (by linarith : 0 < ε / 2) zero_lt_one]
      have hx1r : x 1 < 1 := by
        have := (hmem 0 (min (ε / 2) 1) (by
          have : 0 < min (ε / 2) 1 := lt_min (by linarith) zero_lt_one
          nlinarith [min_le_left (ε / 2) 1])).2
        simp only [mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          Set.mem_Icc] at this
        nlinarith [min_le_left (ε / 2) 1, lt_min (by linarith : 0 < ε / 2) zero_lt_one]
      exact ⟨⟨hx0l, hx0r⟩, ⟨hx1l, hx1r⟩⟩
    · refine interior_maximal (fun x ⟨hx0, hx1⟩ => ⟨Set.Ioo_subset_Icc_self hx0, Set.Ioo_subset_Icc_self hx1⟩) ?_
      have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
        (EuclideanSpace.proj 0).continuous
      have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
        (EuclideanSpace.proj 1).continuous
      exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)
  let V0 := (fun y : ℝ => mkPt 0 y) '' Set.Icc 0 1
  let V1 := (fun y : ℝ => mkPt 1 y) '' Set.Icc 0 1
  let H0 := (fun x : ℝ => mkPt x 0) '' Set.Icc 0 1
  let H1 := (fun x : ℝ => mkPt x 1) '' Set.Icc 0 1
  have hfr : frontier Q = V0 ∪ V1 ∪ H0 ∪ H1 := by
    rw [hQ_closed.frontier_eq, hQ_int]
    ext p
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, V0, V1, H0, H1]
    constructor
    · rintro ⟨⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩, hni⟩
      by_cases h0 : p 0 = 0
      · left; left; left; exact ⟨p 1, ⟨h1l, h1r⟩, by rw [← h0, ← pt_eq_mkPt p]⟩
      · by_cases h1 : p 0 = 1
        · left; left; right; exact ⟨p 1, ⟨h1l, h1r⟩, by rw [← h1, ← pt_eq_mkPt p]⟩
        · by_cases h2 : p 1 = 0
          · left; right; exact ⟨p 0, ⟨h0l, h0r⟩, by rw [← h2, ← pt_eq_mkPt p]⟩
          · have h3 : p 1 = 1 := by
              by_contra h3
              apply hni
              exact ⟨⟨lt_of_le_of_ne h0l (Ne.symm h0), lt_of_le_of_ne h0r h1⟩,
                ⟨lt_of_le_of_ne h1l (Ne.symm h2), lt_of_le_of_ne h1r h3⟩⟩
            right; exact ⟨p 0, ⟨h0l, h0r⟩, by rw [← h3, ← pt_eq_mkPt p]⟩
    · rintro (((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · exact ⟨⟨⟨le_rfl, zero_le_one⟩, hy⟩, fun h => by have := h.1.1; simp [mkPt] at this⟩
      · exact ⟨⟨⟨zero_le_one, le_rfl⟩, hy⟩, fun h => by have := h.1.2; simp [mkPt] at this⟩
      · exact ⟨⟨hx, ⟨le_rfl, zero_le_one⟩⟩, fun h => by have := h.2.1; simp [mkPt] at this⟩
      · exact ⟨⟨hx, ⟨zero_le_one, le_rfl⟩⟩, fun h => by have := h.2.2; simp [mkPt] at this⟩
  have hV0 : μH[1] V0 = 1 := by rw [show V0 = (fun y => mkPt 0 y) '' Set.Icc 0 1 from rfl, hausdorff_vert, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hV1 : μH[1] V1 = 1 := by rw [show V1 = (fun y => mkPt 1 y) '' Set.Icc 0 1 from rfl, hausdorff_vert, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hH0 : μH[1] H0 = 1 := by rw [show H0 = (fun x => mkPt x 0) '' Set.Icc 0 1 from rfl, hausdorff_horiz, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hH1 : μH[1] H1 = 1 := by rw [show H1 = (fun x => mkPt x 1) '' Set.Icc 0 1 from rfl, hausdorff_horiz, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hV0_meas : MeasurableSet V0 := ((isometry_vert 0).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc).measurableSet
  have hV1_meas : MeasurableSet V1 := ((isometry_vert 1).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc).measurableSet
  have hH0_meas : MeasurableSet H0 := ((isometry_horiz 0).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc).measurableSet
  have hH1_meas : MeasurableSet H1 := ((isometry_horiz 1).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_Icc).measurableSet
  have : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
    Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have hfr_meas : μH[1] (frontier Q) = 4 := by
    rw [hfr]
    have hdisj1 : μH[1] (V0 ∩ V1) = 0 := by
      have : V0 ∩ V1 = ∅ := by
        ext p; simp only [Set.mem_inter_iff, Set.mem_image, V0, V1, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨y₁, _, h₁⟩, ⟨y₂, _, h₂⟩⟩
        have := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 0) (h₁.trans h₂.symm)
        simp [mkPt] at this
      rw [this, measure_empty]
    have h01 : μH[1] (V0 ∪ V1) = 2 := by
      have hm := measure_union_add_inter V0 hV1_meas (μ := μH[1])
      rw [hV0, hV1, hdisj1, add_zero] at hm
      norm_num at hm ⊢
      exact hm
    have h012 : μH[1] ((V0 ∪ V1) ∪ H0) = 3 := by
      have hm := measure_union_add_inter (V0 ∪ V1) hH0_meas (μ := μH[1])
      have hinter : ((V0 ∪ V1) ∩ H0) ⊆ {mkPt 0 0, mkPt 1 0} := by
        rintro p ⟨(⟨y, _, rfl⟩ | ⟨y, _, rfl⟩), ⟨x, _, h⟩⟩
        · have hy : y = 0 := by simpa [mkPt] using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h).symm
          left; subst hy; rfl
        · have hy : y = 0 := by simpa [mkPt] using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h).symm
          right; subst hy; rfl
      have hni : μH[1] ((V0 ∪ V1) ∩ H0) = 0 :=
        measure_mono_null hinter ((Set.toFinite _).measure_zero _)
      rw [h01, hH0, hni, add_zero] at hm
      norm_num at hm ⊢
      exact hm
    have hm := measure_union_add_inter ((V0 ∪ V1) ∪ H0) hH1_meas (μ := μH[1])
    have hinter : (((V0 ∪ V1) ∪ H0) ∩ H1) ⊆ {mkPt 0 1, mkPt 1 1} := by
      rintro p ⟨((⟨y, _, rfl⟩ | ⟨y, _, rfl⟩) | ⟨x, _, rfl⟩), ⟨x', _, h⟩⟩
      · have hy : y = 1 := by simpa [mkPt] using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h).symm
        left; subst hy; rfl
      · have hy : y = 1 := by simpa [mkPt] using (congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h).symm
        right; subst hy; rfl
      · have h01' := congrArg (fun q : EuclideanSpace ℝ (Fin 2) => q 1) h
        simp [mkPt] at h01'
    have hni : μH[1] (((V0 ∪ V1) ∪ H0) ∩ H1) = 0 :=
      measure_mono_null hinter ((Set.toFinite _).measure_zero _)
    rw [h012, hH1, hni, add_zero] at hm
    norm_num at hm ⊢
    exact hm
  have hproj : ∀ θ : ℝ, volume.real (proj Q θ) = |Real.sin θ| + |Real.cos θ| := by
    intro θ
    let α := min (-Real.sin θ) 0 + min (Real.cos θ) 0
    let β := max (-Real.sin θ) 0 + max (Real.cos θ) 0
    have hdiff : β - α = |Real.sin θ| + |Real.cos θ| := by
      have h1 : max (-Real.sin θ) 0 - min (-Real.sin θ) 0 = |Real.sin θ| := by
        rcases le_total (-Real.sin θ) 0 with h | h
        · rw [max_eq_right h, min_eq_left h, zero_sub, neg_neg, abs_of_nonneg (by linarith)]
        · rw [max_eq_left h, min_eq_right h, sub_zero, abs_of_nonpos (by linarith)]
      have h2 : max (Real.cos θ) 0 - min (Real.cos θ) 0 = |Real.cos θ| := by
        rcases le_total (Real.cos θ) 0 with h | h
        · rw [max_eq_right h, min_eq_left h, zero_sub, abs_of_nonpos h]
        · rw [max_eq_left h, min_eq_right h, sub_zero, abs_of_nonneg h]
      dsimp [α, β]
      linarith
    have himg : proj Q θ = Set.Icc α β := by
      apply subset_antisymm
      · rintro y ⟨p, hp, rfl⟩
        have h0 := hp.1
        have h1 := hp.2
        change p 0 ∈ Set.Icc 0 1 at h0
        change p 1 ∈ Set.Icc 0 1 at h1
        have hs : min (-Real.sin θ) 0 ≤ -Real.sin θ * p 0 ∧
            -Real.sin θ * p 0 ≤ max (-Real.sin θ) 0 := by
          rcases le_total (-Real.sin θ) 0 with h | h
          · rw [min_eq_left h, max_eq_right h]
            exact ⟨by nlinarith [h0.1, h0.2], by nlinarith [h0.1, h0.2]⟩
          · rw [min_eq_right h, max_eq_left h]
            exact ⟨by nlinarith [h0.1, h0.2], by nlinarith [h0.1, h0.2]⟩
        have hc : min (Real.cos θ) 0 ≤ Real.cos θ * p 1 ∧
            Real.cos θ * p 1 ≤ max (Real.cos θ) 0 := by
          rcases le_total (Real.cos θ) 0 with h | h
          · rw [min_eq_left h, max_eq_right h]
            exact ⟨by nlinarith [h1.1, h1.2], by nlinarith [h1.1, h1.2]⟩
          · rw [min_eq_right h, max_eq_left h]
            exact ⟨by nlinarith [h1.1, h1.2], by nlinarith [h1.1, h1.2]⟩
        exact ⟨by dsimp [pProj, α]; linarith, by dsimp [pProj, β]; linarith⟩
      · intro y hy
        have hQ_conv : Convex ℝ Q := by
          intro x hx y' hy' a b ha hb hab
          simp only [Q, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Set.mem_Icc] at hx hy' ⊢
          exact ⟨⟨by nlinarith [hx.1.1, hy'.1.1], by nlinarith [hx.1.2, hy'.1.2]⟩,
                 ⟨by nlinarith [hx.2.1, hy'.2.1], by nlinarith [hx.2.2, hy'.2.2]⟩⟩
        have hmin_mem : α ∈ proj Q θ := by
          let x₀ : ℝ := if -Real.sin θ ≤ 0 then 1 else 0
          let y₀ : ℝ := if Real.cos θ ≤ 0 then 1 else 0
          refine ⟨mkPt x₀ y₀, ⟨⟨by dsimp [x₀]; split_ifs <;> norm_num, by dsimp [x₀]; split_ifs <;> norm_num⟩,
            ⟨by dsimp [y₀]; split_ifs <;> norm_num, by dsimp [y₀]; split_ifs <;> norm_num⟩⟩, ?_⟩
          dsimp [pProj, α, x₀, y₀]
          by_cases hs : -Real.sin θ ≤ 0 <;> by_cases hc : Real.cos θ ≤ 0
          · simp [hs, hc]
          · simp [hs, hc, min_eq_right (le_of_not_ge hc)]
          · simp [hs, hc, min_eq_right (le_of_not_ge hs)]
          · simp [hs, hc, min_eq_right (le_of_not_ge hs), min_eq_right (le_of_not_ge hc)]
        have hmax_mem : β ∈ proj Q θ := by
          let x₀ : ℝ := if -Real.sin θ ≤ 0 then 0 else 1
          let y₀ : ℝ := if Real.cos θ ≤ 0 then 0 else 1
          refine ⟨mkPt x₀ y₀, ⟨⟨by dsimp [x₀]; split_ifs <;> norm_num, by dsimp [x₀]; split_ifs <;> norm_num⟩,
            ⟨by dsimp [y₀]; split_ifs <;> norm_num, by dsimp [y₀]; split_ifs <;> norm_num⟩⟩, ?_⟩
          dsimp [pProj, β, x₀, y₀]
          by_cases hs : -Real.sin θ ≤ 0 <;> by_cases hc : Real.cos θ ≤ 0
          · simp [hs, hc]
          · simp [hs, hc, max_eq_left (le_of_not_ge hc)]
          · simp [hs, hc, max_eq_left (le_of_not_ge hs)]
          · simp [hs, hc, max_eq_left (le_of_not_ge hs), max_eq_left (le_of_not_ge hc)]
        have hconv_img : Convex ℝ (proj Q θ) := by
          have hp_lin : Continuous (pProj θ) := by
            have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 0) :=
              (EuclideanSpace.proj 0).continuous
            have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => x 1) :=
              (EuclideanSpace.proj 1).continuous
            exact (continuous_const.mul h0).add (continuous_const.mul h1)
          let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
            { toFun := pProj θ
              map_add' := fun u v => by dsimp [pProj]; ring
              map_smul' := fun r u => by dsimp [pProj]; ring }
          exact hQ_conv.linear_image Llin
        exact (hconv_img.ordConnected).out hmin_mem hmax_mem hy
    rw [himg, Real.volume_real_Icc_of_le (by linarith [abs_nonneg (Real.sin θ), abs_nonneg (Real.cos θ)]),
      hdiff]
  refine ⟨?_, ?_⟩
  · unfold cauchyArea2D
    simp_rw [hproj]
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((by fun_prop : Continuous (fun θ => |Real.sin θ|)).intervalIntegrable 0 (2 * Real.pi))
      ((by fun_prop : Continuous (fun θ => |Real.cos θ|)).intervalIntegrable 0 (2 * Real.pi))
    rw [hadd, integral_abs_sin_two_pi, integral_abs_cos_two_pi]
    norm_num
  · rw [hfr_meas]
    norm_num

private lemma part_rects :
    ∀ (k : ℕ) (a b c d : Fin k → ℝ),
      (∀ i, a i < b i) → (∀ i, c i < d i) →
      let E : Set (EuclideanSpace ℝ (Fin 2)) :=
        ⋃ i : Fin k, {x | x 0 ∈ Set.Icc (a i) (b i) ∧ x 1 ∈ Set.Icc (c i) (d i)};
      μH[1] (frontier E) < ⊤ ∧ cauchyArea2D E ≤ (μH[1] (frontier E)).toReal := by
  intro k a b c d ha hc E
  cases k with
  | zero =>
    have hE : E = ∅ := by simp [E]
    have hfr : frontier E = ∅ := by rw [hE, frontier_empty]
    have hproj : ∀ θ, proj E θ = ∅ := fun θ => by rw [proj, hE, Set.image_empty]
    simp only [hfr, measure_empty, ENNReal.zero_lt_top, ENNReal.toReal_zero, cauchyArea2D]
    simp_rw [hproj, measureReal_empty]
    simp
  | succ k' =>
    let R : Fin (k' + 1) → Set (EuclideanSpace ℝ (Fin 2)) := fun i =>
      {x | x 0 ∈ Set.Icc (a i) (b i) ∧ x 1 ∈ Set.Icc (c i) (d i)}
    have hR_closed : ∀ i, IsClosed (R i) := fun i =>
      (isClosed_Icc.preimage (EuclideanSpace.proj 0).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj 1).continuous)
    have hE_closed : IsClosed E := isClosed_iUnion_of_finite hR_closed
    let M : ℝ := 1 + ∑ i : Fin (k' + 1), (|a i| + |b i| + |c i| + |d i|)
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin (k' + 1), (|a i| + |b i| + |c i| + |d i|) :=
        Finset.sum_nonneg fun i _ => by positivity
      linarith
    have hE_bdd_coord : ∀ x ∈ E, |x 0| ≤ M ∧ |x 1| ≤ M := by
      intro x hx
      rw [Set.mem_iUnion] at hx
      rcases hx with ⟨i, hx0, hx1⟩
      change x 0 ∈ Set.Icc (a i) (b i) at hx0
      change x 1 ∈ Set.Icc (c i) (d i) at hx1
      have hsum : |a i| + |b i| + |c i| + |d i| ≤
          ∑ j : Fin (k' + 1), (|a j| + |b j| + |c j| + |d j|) :=
        Finset.single_le_sum (f := fun j => |a j| + |b j| + |c j| + |d j|)
          (fun j _ => by positivity) (Finset.mem_univ i)
      have hx0' : |x 0| ≤ |a i| + |b i| := by
        rcases abs_cases (x 0) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          linarith [hx0.1, hx0.2, neg_abs_le (a i), le_abs_self (b i), abs_nonneg (a i), abs_nonneg (b i)]
      have hx1' : |x 1| ≤ |c i| + |d i| := by
        rcases abs_cases (x 1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          linarith [hx1.1, hx1.2, neg_abs_le (c i), le_abs_self (d i), abs_nonneg (c i), abs_nonneg (d i)]
      exact ⟨by linarith [abs_nonneg (c i), abs_nonneg (d i)], by linarith [abs_nonneg (a i), abs_nonneg (b i)]⟩
    have hE_bdd : E ⊆ Metric.closedBall 0 (2 * M) := by
      intro x hx
      obtain ⟨h0, h1⟩ := hE_bdd_coord x hx
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hx0sq : x.ofLp 0 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp h0]
      have hx1sq : x.ofLp 1 ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp h1]
      have hsq : Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ Real.sqrt ((2 * M) ^ 2) := by
        apply Real.sqrt_le_sqrt
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith
      rwa [Real.sqrt_sq (by linarith)] at hsq
    have hE_compact : IsCompact E :=
      Metric.isCompact_of_isClosed_isBounded hE_closed (Metric.isBounded_closedBall.subset hE_bdd)
    let Xc : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image b
    let Yc : Finset ℝ := Finset.univ.image c ∪ Finset.univ.image d
    let V : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun x₀ => {p ∈ frontier E | p 0 = x₀}
    let H : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun y₀ => {p ∈ frontier E | p 1 = y₀}
    have hfr_sub : frontier E = (⋃ x₀ ∈ Xc, V x₀) ∪ (⋃ y₀ ∈ Yc, H y₀) := by
      apply subset_antisymm
      · intro p hp
        have hpE : p ∈ E := hE_closed.frontier_subset hp
        rw [Set.mem_iUnion] at hpE
        rcases hpE with ⟨i, hp0, hp1⟩
        change p 0 ∈ Set.Icc (a i) (b i) at hp0
        change p 1 ∈ Set.Icc (c i) (d i) at hp1
        by_cases hx : p 0 = a i ∨ p 0 = b i
        · left
          rw [Set.mem_iUnion₂]
          refine ⟨p 0, ?_, hp, rfl⟩
          simp only [Xc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
          rcases hx with h | h
          · left; exact ⟨i, h.symm⟩
          · right; exact ⟨i, h.symm⟩
        · by_cases hy : p 1 = c i ∨ p 1 = d i
          · right
            rw [Set.mem_iUnion₂]
            refine ⟨p 1, ?_, hp, rfl⟩
            simp only [Yc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            rcases hy with h | h
            · left; exact ⟨i, h.symm⟩
            · right; exact ⟨i, h.symm⟩
          · exfalso
            push Not at hx hy
            have hp_int : p ∈ interior (R i) := by
              rw [mem_interior]
              refine ⟨{x : EuclideanSpace ℝ (Fin 2) |
                  x 0 ∈ Set.Ioo (a i) (b i) ∧ x 1 ∈ Set.Ioo (c i) (d i)},
                fun x ⟨h0, h1⟩ => ⟨Set.Ioo_subset_Icc_self h0, Set.Ioo_subset_Icc_self h1⟩,
                (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
                  (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous),
                ⟨⟨lt_of_le_of_ne hp0.1 (Ne.symm hx.1), lt_of_le_of_ne hp0.2 hx.2⟩,
                 ⟨lt_of_le_of_ne hp1.1 (Ne.symm hy.1), lt_of_le_of_ne hp1.2 hy.2⟩⟩⟩
            exact hp.2 (interior_mono (Set.subset_iUnion R i) hp_int)
      · rintro p (hp | hp)
        · rw [Set.mem_iUnion₂] at hp; rcases hp with ⟨_, _, h⟩; exact h.1
        · rw [Set.mem_iUnion₂] at hp; rcases hp with ⟨_, _, h⟩; exact h.1
    have hV_closed : ∀ x₀, IsClosed (V x₀) := fun x₀ =>
      isClosed_frontier.inter (isClosed_eq (EuclideanSpace.proj 0).continuous continuous_const)
    have hH_closed : ∀ y₀, IsClosed (H y₀) := fun y₀ =>
      isClosed_frontier.inter (isClosed_eq (EuclideanSpace.proj 1).continuous continuous_const)
    have hV_img : ∀ x₀, V x₀ = (fun y : ℝ => mkPt x₀ y) '' {y : ℝ | mkPt x₀ y ∈ frontier E} := by
      intro x₀
      ext p
      simp only [V, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hp, rfl⟩
        exact ⟨p 1, by simpa [← pt_eq_mkPt p] using hp, (pt_eq_mkPt p).symm⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨hy, rfl⟩
    have hH_img : ∀ y₀, H y₀ = (fun x : ℝ => mkPt x y₀) '' {x : ℝ | mkPt x y₀ ∈ frontier E} := by
      intro y₀
      ext p
      simp only [H, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hp, rfl⟩
        exact ⟨p 0, by simpa [← pt_eq_mkPt p] using hp, (pt_eq_mkPt p).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, rfl⟩
    have hV_lt : ∀ x₀, μH[1] (V x₀) < ⊤ := by
      intro x₀
      rw [hV_img x₀, hausdorff_vert]
      have hsub : {y : ℝ | mkPt x₀ y ∈ frontier E} ⊆ Set.Icc (-M) M := by
        intro y hy
        have h1 := (hE_bdd_coord _ (hE_closed.frontier_subset hy)).2
        simp only [mkPt_one, abs_le] at h1
        exact h1
      exact lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hH_lt : ∀ y₀, μH[1] (H y₀) < ⊤ := by
      intro y₀
      rw [hH_img y₀, hausdorff_horiz]
      have hsub : {x : ℝ | mkPt x y₀ ∈ frontier E} ⊆ Set.Icc (-M) M := by
        intro x hx
        have h0 := (hE_bdd_coord _ (hE_closed.frontier_subset hx)).1
        simp only [mkPt_zero, abs_le] at h0
        exact h0
      exact lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hUV_meas : MeasurableSet (⋃ x₀ ∈ Xc, V x₀) :=
      Finset.measurableSet_biUnion _ fun x₀ _ => (hV_closed x₀).measurableSet
    have hUH_meas : MeasurableSet (⋃ y₀ ∈ Yc, H y₀) :=
      Finset.measurableSet_biUnion _ fun y₀ _ => (hH_closed y₀).measurableSet
    have hUV_eq : μH[1] (⋃ x₀ ∈ Xc, V x₀) = ∑ x₀ ∈ Xc, μH[1] (V x₀) := by
      refine measure_biUnion_finset ?_ fun x₀ _ => (hV_closed x₀).measurableSet
      intro x₁ _ x₂ _ hne
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      rintro p ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    have hUH_eq : μH[1] (⋃ y₀ ∈ Yc, H y₀) = ∑ y₀ ∈ Yc, μH[1] (H y₀) := by
      refine measure_biUnion_finset ?_ fun y₀ _ => (hH_closed y₀).measurableSet
      intro y₁ _ y₂ _ hne
      dsimp [Function.onFun]
      rw [Set.disjoint_left]
      rintro p ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    let Cfin : Finset (EuclideanSpace ℝ (Fin 2)) :=
      (Xc ×ˢ Yc).image fun p => mkPt p.1 p.2
    have : NullSingletonClass (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) :=
      Measure.nullSingletonClass_hausdorff (EuclideanSpace ℝ (Fin 2)) zero_lt_one
    have hinter_null : μH[1] ((⋃ x₀ ∈ Xc, V x₀) ∩ (⋃ y₀ ∈ Yc, H y₀)) = 0 := by
      have hsub : ((⋃ x₀ ∈ Xc, V x₀) ∩ (⋃ y₀ ∈ Yc, H y₀)) ⊆ (Cfin : Set _) := by
        rintro p ⟨hp1, hp2⟩
        rw [Set.mem_iUnion₂] at hp1 hp2
        rcases hp1 with ⟨x₀, hx₀, _, hpx⟩
        rcases hp2 with ⟨y₀, hy₀, _, hpy⟩
        simp only [Cfin, Finset.coe_image, Set.mem_image, Finset.coe_product, Set.mem_prod,
          Finset.mem_coe, Prod.exists]
        refine ⟨x₀, y₀, ⟨hx₀, hy₀⟩, ?_⟩
        rw [pt_eq_mkPt p, hpx, hpy]
      exact measure_mono_null hsub (Cfin.finite_toSet.measure_zero _)
    have hfr_eq : μH[1] (frontier E) =
        (∑ x₀ ∈ Xc, μH[1] (V x₀)) + (∑ y₀ ∈ Yc, μH[1] (H y₀)) := by
      have hm := measure_union_add_inter (⋃ x₀ ∈ Xc, V x₀) hUH_meas (μ := μH[1])
      rw [← hfr_sub, hUV_eq, hUH_eq, hinter_null, add_zero] at hm
      exact hm
    have hfr_lt : μH[1] (frontier E) < ⊤ := by
      rw [hfr_eq]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun x₀ _ => hV_lt x₀,
        ENNReal.sum_lt_top.mpr fun y₀ _ => hH_lt y₀⟩
    refine ⟨hfr_lt, ?_⟩
    let Vtot : ℝ := ∑ x₀ ∈ Xc, (μH[1] (V x₀)).toReal
    let Htot : ℝ := ∑ y₀ ∈ Yc, (μH[1] (H y₀)).toReal
    have hfr_toReal : (μH[1] (frontier E)).toReal = Vtot + Htot := by
      rw [hfr_eq, ENNReal.toReal_add
        (ENNReal.sum_lt_top.mpr fun x₀ _ => hV_lt x₀).ne
        (ENNReal.sum_lt_top.mpr fun y₀ _ => hH_lt y₀).ne,
        ENNReal.toReal_sum (fun x₀ _ => (hV_lt x₀).ne),
        ENNReal.toReal_sum (fun y₀ _ => (hH_lt y₀).ne)]
    have hproj_sub : ∀ θ : ℝ, Real.cos θ ≠ 0 → Real.sin θ ≠ 0 →
        (2 : ℝ≥0∞) * volume (proj E θ) ≤
          ENNReal.ofReal |Real.cos θ| * (∑ x₀ ∈ Xc, μH[1] (V x₀)) +
          ENNReal.ofReal |Real.sin θ| * (∑ y₀ ∈ Yc, μH[1] (H y₀)) := by
      intro θ hcos hsin
      have hbad : proj E θ \ proj (interior E) θ ⊆ pProj θ '' (Cfin : Set _) := by
        rintro y ⟨⟨x, hxE, rfl⟩, hyint⟩
        by_contra hyC
        have hxC : x ∉ (Cfin : Set _) := fun hx => hyC ⟨x, hx, rfl⟩
        rw [Set.mem_iUnion] at hxE
        rcases hxE with ⟨i, hx0, hx1⟩
        change x 0 ∈ Set.Icc (a i) (b i) at hx0
        change x 1 ∈ Set.Icc (c i) (d i) at hx1
        have hnotboth : ¬((x 0 = a i ∨ x 0 = b i) ∧ (x 1 = c i ∨ x 1 = d i)) := by
          rintro ⟨h0, h1⟩
          apply hxC
          simp only [Cfin, Finset.coe_image, Set.mem_image, Finset.coe_product, Set.mem_prod,
            Finset.mem_coe, Prod.exists, Xc, Yc, Finset.mem_union, Finset.mem_image,
            Finset.mem_univ, true_and]
          refine ⟨x 0, x 1, ⟨?_, ?_⟩, (pt_eq_mkPt x).symm⟩
          · rcases h0 with h | h <;> [left; right] <;> exact ⟨i, h.symm⟩
          · rcases h1 with h | h <;> [left; right] <;> exact ⟨i, h.symm⟩
        have hopen_R : IsOpen {z : EuclideanSpace ℝ (Fin 2) |
            z 0 ∈ Set.Ioo (a i) (b i) ∧ z 1 ∈ Set.Ioo (c i) (d i)} :=
          (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
            (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
        have hsub_R : {z : EuclideanSpace ℝ (Fin 2) |
            z 0 ∈ Set.Ioo (a i) (b i) ∧ z 1 ∈ Set.Ioo (c i) (d i)} ⊆ E := fun z ⟨hz0, hz1⟩ =>
          Set.mem_iUnion.mpr ⟨i, Set.Ioo_subset_Icc_self hz0, Set.Ioo_subset_Icc_self hz1⟩
        by_cases hx0_edge : x 0 = a i ∨ x 0 = b i
        · have hx1_int : x 1 ∈ Set.Ioo (c i) (d i) := by
            by_contra h1
            apply hnotboth ⟨hx0_edge, ?_⟩
            by_contra h'
            push Not at h'
            exact h1 ⟨lt_of_le_of_ne hx1.1 (Ne.symm h'.1), lt_of_le_of_ne hx1.2 h'.2⟩
          let m := min ((b i - a i) / 2)
            (min (x 1 - c i) (d i - x 1) * |Real.cos θ| / (2 * (|Real.sin θ| + 1)))
          have hm_pos : 0 < m := by
            have h1 : 0 < (b i - a i) / 2 := by linarith [ha i]
            have h2 : 0 < min (x 1 - c i) (d i - x 1) := lt_min (by linarith [hx1_int.1]) (by linarith [hx1_int.2])
            have h3 : 0 < |Real.cos θ| := abs_pos.mpr hcos
            have h4 : 0 < 2 * (|Real.sin θ| + 1) := by positivity
            exact lt_min h1 (div_pos (mul_pos h2 h3) h4)
          let δ : ℝ := if x 0 = a i then m else -m
          let x' := mkPt (x 0 + δ) (x 1 + (Real.sin θ / Real.cos θ) * δ)
          have hp_eq : pProj θ x' = pProj θ x := by
            simp only [pProj, x', mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            field_simp [hcos]
            ring
          have hx'_int : x' ∈ interior E := by
            rw [mem_interior]
            refine ⟨_, hsub_R, hopen_R, ?_, ?_⟩
            · simp [x', mkPt]
              have hm_le : m ≤ (b i - a i) / 2 := min_le_left _ _
              rcases hx0_edge with h | h
              · simp [δ, h]
                exact ⟨by linarith, by linarith [ha i]⟩
              · have hne : b i ≠ a i := ne_of_gt (ha i)
                simp [δ, h, hne]
                exact ⟨by linarith [ha i], by linarith⟩
            · simp [x', mkPt]
              have hm_le : m ≤ min (x 1 - c i) (d i - x 1) * |Real.cos θ| / (2 * (|Real.sin θ| + 1)) :=
                min_le_right _ _
              have hbound : |(Real.sin θ / Real.cos θ) * δ| < min (x 1 - c i) (d i - x 1) := by
                have hδ : |δ| = m := by dsimp [δ]; split_ifs <;> simp [abs_of_pos hm_pos]
                rw [abs_mul, abs_div, hδ]
                have hle1 : |Real.sin θ| / |Real.cos θ| * m ≤
                    |Real.sin θ| / |Real.cos θ| *
                      (min (x 1 - c i) (d i - x 1) * |Real.cos θ| / (2 * (|Real.sin θ| + 1))) :=
                  mul_le_mul_of_nonneg_left hm_le (by positivity)
                have hcos_pos : 0 < |Real.cos θ| := abs_pos.mpr hcos
                have h2 : |Real.sin θ| / |Real.cos θ| *
                      (min (x 1 - c i) (d i - x 1) * |Real.cos θ| / (2 * (|Real.sin θ| + 1))) =
                    min (x 1 - c i) (d i - x 1) * (|Real.sin θ| / (2 * (|Real.sin θ| + 1))) := by
                  field_simp [hcos_pos.ne']
                have h3 : |Real.sin θ| / (2 * (|Real.sin θ| + 1)) < 1 := by
                  rw [div_lt_one (by positivity)]
                  linarith [abs_nonneg (Real.sin θ)]
                have hmin_pos : 0 < min (x 1 - c i) (d i - x 1) :=
                  lt_min (by linarith [hx1_int.1]) (by linarith [hx1_int.2])
                nlinarith
              rcases abs_lt.mp hbound with ⟨hl, hr⟩
              exact ⟨by linarith [min_le_left (x 1 - c i) (d i - x 1)],
                     by linarith [min_le_right (x 1 - c i) (d i - x 1)]⟩
          exact hyint ⟨x', hx'_int, hp_eq⟩
        · have hx0_int : x 0 ∈ Set.Ioo (a i) (b i) := by
            push Not at hx0_edge
            exact ⟨lt_of_le_of_ne hx0.1 (Ne.symm hx0_edge.1), lt_of_le_of_ne hx0.2 hx0_edge.2⟩
          by_cases hx1_edge : x 1 = c i ∨ x 1 = d i
          · let m := min ((d i - c i) / 2)
              (min (x 0 - a i) (b i - x 0) * |Real.sin θ| / (2 * (|Real.cos θ| + 1)))
            have hm_pos : 0 < m := by
              have h1 : 0 < (d i - c i) / 2 := by linarith [hc i]
              have h2 : 0 < min (x 0 - a i) (b i - x 0) := lt_min (by linarith [hx0_int.1]) (by linarith [hx0_int.2])
              have h3 : 0 < |Real.sin θ| := abs_pos.mpr hsin
              have h4 : 0 < 2 * (|Real.cos θ| + 1) := by positivity
              exact lt_min h1 (div_pos (mul_pos h2 h3) h4)
            let δ : ℝ := if x 1 = c i then m else -m
            let x' := mkPt (x 0 + (Real.cos θ / Real.sin θ) * δ) (x 1 + δ)
            have hp_eq : pProj θ x' = pProj θ x := by
              simp only [pProj, x', mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one]
              field_simp [hsin]
              ring
            have hx'_int : x' ∈ interior E := by
              rw [mem_interior]
              refine ⟨_, hsub_R, hopen_R, ?_, ?_⟩
              · simp [x', mkPt]
                have hm_le : m ≤ min (x 0 - a i) (b i - x 0) * |Real.sin θ| / (2 * (|Real.cos θ| + 1)) :=
                  min_le_right _ _
                have hbound : |(Real.cos θ / Real.sin θ) * δ| < min (x 0 - a i) (b i - x 0) := by
                  have hδ : |δ| = m := by dsimp [δ]; split_ifs <;> simp [abs_of_pos hm_pos]
                  rw [abs_mul, abs_div, hδ]
                  have hle1 : |Real.cos θ| / |Real.sin θ| * m ≤
                      |Real.cos θ| / |Real.sin θ| *
                        (min (x 0 - a i) (b i - x 0) * |Real.sin θ| / (2 * (|Real.cos θ| + 1))) :=
                    mul_le_mul_of_nonneg_left hm_le (by positivity)
                  have hsin_pos : 0 < |Real.sin θ| := abs_pos.mpr hsin
                  have h2 : |Real.cos θ| / |Real.sin θ| *
                        (min (x 0 - a i) (b i - x 0) * |Real.sin θ| / (2 * (|Real.cos θ| + 1))) =
                      min (x 0 - a i) (b i - x 0) * (|Real.cos θ| / (2 * (|Real.cos θ| + 1))) := by
                    field_simp [hsin_pos.ne']
                  have h3 : |Real.cos θ| / (2 * (|Real.cos θ| + 1)) < 1 := by
                    rw [div_lt_one (by positivity)]
                    linarith [abs_nonneg (Real.cos θ)]
                  have hmin_pos : 0 < min (x 0 - a i) (b i - x 0) :=
                    lt_min (by linarith [hx0_int.1]) (by linarith [hx0_int.2])
                  nlinarith
                rcases abs_lt.mp hbound with ⟨hl, hr⟩
                exact ⟨by linarith [min_le_left (x 0 - a i) (b i - x 0)],
                       by linarith [min_le_right (x 0 - a i) (b i - x 0)]⟩
              · simp [x', mkPt]
                have hm_le : m ≤ (d i - c i) / 2 := min_le_left _ _
                rcases hx1_edge with h | h
                · simp [δ, h]
                  exact ⟨by linarith, by linarith [hc i]⟩
                · have hne : d i ≠ c i := ne_of_gt (hc i)
                  simp [δ, h, hne]
                  exact ⟨by linarith [hc i], by linarith⟩
            exact hyint ⟨x', hx'_int, hp_eq⟩
          · push Not at hx1_edge
            have hx1_int : x 1 ∈ Set.Ioo (c i) (d i) :=
              ⟨lt_of_le_of_ne hx1.1 (Ne.symm hx1_edge.1), lt_of_le_of_ne hx1.2 hx1_edge.2⟩
            exact hyint ⟨x, mem_interior.mpr ⟨_, hsub_R, hopen_R, hx0_int, hx1_int⟩, rfl⟩
      let piece : Xc ⊕ Yc → Set (EuclideanSpace ℝ (Fin 2)) := Sum.elim (fun x₀ => V x₀.1) (fun y₀ => H y₀.1)
      have hcov : ∀ y ∈ proj (interior E) θ \ pProj θ '' (Cfin : Set _),
          (2 : ℝ≥0∞) ≤ ∑ idx : Xc ⊕ Yc, (proj (piece idx) θ).indicator (1 : ℝ → ℝ≥0∞) y := by
        rintro y ⟨⟨xstar, hxstar, rfl⟩, hyC⟩
        let u := mkPt (Real.cos θ) (Real.sin θ)
        let v := mkPt (-Real.sin θ) (Real.cos θ)
        let y0 := pProj θ xstar
        let tstar := Real.cos θ * xstar 0 + Real.sin θ * xstar 1
        have hdecomp : tstar • u + y0 • v = xstar := by
          ext i
          fin_cases i
          · simp [tstar, y0, pProj, u, v, mkPt]
            linear_combination (xstar 0) * Real.sin_sq_add_cos_sq θ
          · simp [tstar, y0, pProj, u, v, mkPt]
            linear_combination (xstar 1) * Real.sin_sq_add_cos_sq θ
        have hp_line : ∀ t : ℝ, pProj θ (t • u + y0 • v) = y0 := by
          intro t
          simp only [pProj, u, v, mkPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsc := Real.sin_sq_add_cos_sq θ
          linear_combination y0 * hsc
        have hdot_line : ∀ t : ℝ,
            Real.cos θ * (t • u + y0 • v) 0 + Real.sin θ * (t • u + y0 • v) 1 = t := by
          intro t
          simp only [u, v, mkPt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hsc := Real.sin_sq_add_cos_sq θ
          linear_combination t * hsc
        let Sy : Set ℝ := {t : ℝ | t • u + y0 • v ∈ E}
        have hSy_closed : IsClosed Sy := by
          have hcont : Continuous (fun t : ℝ => t • u + y0 • v) := by fun_prop
          exact hE_closed.preimage hcont
        have hSy_bdd : Sy ⊆ Set.Icc (-2 * M) (2 * M) := by
          intro t ht
          obtain ⟨h0, h1⟩ := hE_bdd_coord _ ht
          have htd := hdot_line t
          have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
          have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
          have htab : |t| ≤ 2 * M := by
            calc |t| = |Real.cos θ * (t • u + y0 • v) 0 + Real.sin θ * (t • u + y0 • v) 1| := by rw [htd]
              _ ≤ |Real.cos θ * (t • u + y0 • v) 0| + |Real.sin θ * (t • u + y0 • v) 1| := abs_add_le _ _
              _ = |Real.cos θ| * |(t • u + y0 • v) 0| + |Real.sin θ| * |(t • u + y0 • v) 1| := by
                rw [abs_mul, abs_mul]
              _ ≤ 1 * M + 1 * M := by gcongr
              _ = 2 * M := by ring
          have h' := abs_le.mp htab
          exact ⟨by linarith, by linarith⟩
        have hSy_ne : Sy.Nonempty := ⟨tstar, by simpa [Sy, hdecomp] using interior_subset hxstar⟩
        have hSy_bddAbove : BddAbove Sy := ⟨2 * M, fun t ht => (hSy_bdd ht).2⟩
        have hSy_bddBelow : BddBelow Sy := ⟨-2 * M, fun t ht => (hSy_bdd ht).1⟩
        rcases Metric.isOpen_iff.mp isOpen_interior xstar hxstar with ⟨r, hr, hball⟩
        have hu_norm : ‖u‖ = 1 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp only [u, mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs]
          rw [add_comm, Real.sin_sq_add_cos_sq, Real.sqrt_one]
        have hball_t : ∀ t : ℝ, |t - tstar| < r → t ∈ Sy := by
          intro t ht
          exact show t • u + y0 • v ∈ E from interior_subset (hball (by
            rw [Metric.mem_ball, dist_eq_norm, ← hdecomp, add_sub_add_right_eq_sub, ← sub_smul,
              norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
            exact ht))
        let tmin := sInf Sy
        let tmax := sSup Sy
        have htmin_le : tmin ≤ tstar - r / 2 := csInf_le hSy_bddBelow (hball_t (tstar - r / 2) (by
          rw [show tstar - r / 2 - tstar = -(r / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith))
        have htmax_ge : tstar + r / 2 ≤ tmax := le_csSup hSy_bddAbove (hball_t (tstar + r / 2) (by
          rw [show tstar + r / 2 - tstar = r / 2 by ring, abs_of_pos (by linarith)]; linarith))
        have ht_lt : tmin < tmax := by linarith
        have htmin_mem : tmin ∈ Sy := hSy_closed.csInf_mem hSy_ne hSy_bddBelow
        have htmax_mem : tmax ∈ Sy := hSy_closed.csSup_mem hSy_ne hSy_bddAbove
        let qmin := tmin • u + y0 • v
        let qmax := tmax • u + y0 • v
        have hqmin_fr : qmin ∈ frontier E := by
          rw [hE_closed.frontier_eq]
          refine ⟨htmin_mem, fun hq => ?_⟩
          rcases Metric.isOpen_iff.mp isOpen_interior qmin hq with ⟨ε, hε, hball_q⟩
          have hmem' : tmin - ε / 2 ∈ Sy := by
            apply interior_subset (hball_q _)
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : (tmin - ε / 2) • u + y0 • v - qmin = (-(ε / 2)) • u := by
              dsimp [qmin]; module
            rw [hsub, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_neg, abs_of_pos (by linarith)]
            linarith
          linarith [csInf_le hSy_bddBelow hmem']
        have hqmax_fr : qmax ∈ frontier E := by
          rw [hE_closed.frontier_eq]
          refine ⟨htmax_mem, fun hq => ?_⟩
          rcases Metric.isOpen_iff.mp isOpen_interior qmax hq with ⟨ε, hε, hball_q⟩
          have hmem' : tmax + ε / 2 ∈ Sy := by
            apply interior_subset (hball_q _)
            rw [Metric.mem_ball, dist_eq_norm]
            have hsub : (tmax + ε / 2) • u + y0 • v - qmax = (ε / 2) • u := by
              dsimp [qmax]; module
            rw [hsub, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_of_pos (by linarith)]
            linarith
          linarith [le_csSup hSy_bddAbove hmem']
        have hq_ne : qmin ≠ qmax := by
          intro heq
          have h1 := hdot_line tmin
          have h2 := hdot_line tmax
          change Real.cos θ * qmin 0 + Real.sin θ * qmin 1 = tmin at h1
          change Real.cos θ * qmax 0 + Real.sin θ * qmax 1 = tmax at h2
          rw [heq] at h1
          linarith
        have hidx : ∀ q ∈ frontier E, pProj θ q = y0 → ∃ idx : Xc ⊕ Yc, q ∈ piece idx := by
          intro q hq _
          have hq' := hq
          rw [hfr_sub] at hq'
          rcases hq' with hqV | hqH
          · rw [Set.mem_iUnion₂] at hqV
            rcases hqV with ⟨x₀, hx₀, hqmem⟩
            exact ⟨Sum.inl ⟨x₀, hx₀⟩, hqmem⟩
          · rw [Set.mem_iUnion₂] at hqH
            rcases hqH with ⟨y₀', hy₀', hqmem⟩
            exact ⟨Sum.inr ⟨y₀', hy₀'⟩, hqmem⟩
        obtain ⟨idx1, hq1⟩ := hidx qmin hqmin_fr (hp_line tmin)
        obtain ⟨idx2, hq2⟩ := hidx qmax hqmax_fr (hp_line tmax)
        have hidx_ne : idx1 ≠ idx2 := by
          intro heq
          subst heq
          rcases idx1 with ⟨x₀, _⟩ | ⟨y₀', _⟩
          · have hx1 : qmin 0 = x₀ := hq1.2
            have hx2 : qmax 0 = x₀ := hq2.2
            have hp1 := hp_line tmin
            have hp2 := hp_line tmax
            change pProj θ qmin = y0 at hp1
            change pProj θ qmax = y0 at hp2
            have hy_eq : qmin 1 = qmax 1 := by
              dsimp [pProj] at hp1 hp2
              rw [hx1] at hp1; rw [hx2] at hp2
              have : Real.cos θ * qmin 1 = Real.cos θ * qmax 1 := by linarith
              exact mul_left_cancel₀ hcos this
            apply hq_ne
            rw [pt_eq_mkPt qmin, pt_eq_mkPt qmax, hx1, hx2, hy_eq]
          · have hy1 : qmin 1 = y₀' := hq1.2
            have hy2 : qmax 1 = y₀' := hq2.2
            have hp1 := hp_line tmin
            have hp2 := hp_line tmax
            change pProj θ qmin = y0 at hp1
            change pProj θ qmax = y0 at hp2
            have hx_eq : qmin 0 = qmax 0 := by
              dsimp [pProj] at hp1 hp2
              rw [hy1] at hp1; rw [hy2] at hp2
              have : -Real.sin θ * qmin 0 = -Real.sin θ * qmax 0 := by linarith
              exact mul_left_cancel₀ (neg_ne_zero.mpr hsin) this
            apply hq_ne
            rw [pt_eq_mkPt qmin, pt_eq_mkPt qmax, hx_eq, hy1, hy2]
        have hmem1 : y0 ∈ proj (piece idx1) θ := ⟨qmin, hq1, hp_line tmin⟩
        have hmem2 : y0 ∈ proj (piece idx2) θ := ⟨qmax, hq2, hp_line tmax⟩
        have h2le : (2 : ℝ≥0∞) ≤
            ((proj (piece idx1) θ).indicator (1 : ℝ → ℝ≥0∞) y0) +
              ((proj (piece idx2) θ).indicator (1 : ℝ → ℝ≥0∞) y0) := by
          simp [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
          norm_num
        refine h2le.trans ?_
        have hle_sum := Finset.add_le_sum (f := fun idx => (proj (piece idx) θ).indicator (1 : ℝ → ℝ≥0∞) y0)
          (s := Finset.univ) (fun _ _ => by simp) (Finset.mem_univ idx1) (Finset.mem_univ idx2) hidx_ne
        exact hle_sum
      have hp_cont : Continuous (pProj θ) :=
        (continuous_const.mul (EuclideanSpace.proj 0).continuous).add
          (continuous_const.mul (EuclideanSpace.proj 1).continuous)
      have hprojE_meas : MeasurableSet (proj E θ) :=
        (hE_compact.image hp_cont).isClosed.measurableSet
      have hpiece_meas : ∀ idx, MeasurableSet (proj (piece idx) θ) := by
        intro idx
        have hc : IsCompact (piece idx) := by
          refine Metric.isCompact_of_isClosed_isBounded ?_
            (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 2 * M) |>.subset ?_)
          · rcases idx with ⟨x₀, _⟩ | ⟨y₀', _⟩ <;> [exact hV_closed x₀; exact hH_closed y₀']
          · intro p hp
            apply hE_bdd
            apply hE_closed.frontier_subset
            rcases idx with ⟨x₀, _⟩ | ⟨y₀', _⟩ <;> exact hp.1
        exact (hc.image hp_cont).isClosed.measurableSet
      have hnull_C : volume (pProj θ '' (Cfin : Set _)) = 0 :=
        (Cfin.finite_toSet.image (pProj θ)).measure_zero _
      have hae_le : (fun y => (2 : ℝ≥0∞) * (proj E θ).indicator (1 : ℝ → ℝ≥0∞) y) ≤ᵐ[volume]
          (fun y => ∑ idx : Xc ⊕ Yc, (proj (piece idx) θ).indicator (1 : ℝ → ℝ≥0∞) y) := by
        have hmem_null : ∀ᵐ y ∂volume, y ∉ pProj θ '' (Cfin : Set _) :=
          compl_mem_ae_iff.mpr (by simpa using hnull_C)
        filter_upwards [hmem_null] with y hyC
        by_cases hyE : y ∈ proj E θ
        · have hyint : y ∈ proj (interior E) θ := by
            by_contra hni
            exact hyC (hbad ⟨hyE, hni⟩)
          simpa [Set.indicator_of_mem hyE] using hcov y ⟨hyint, hyC⟩
        · simp [Set.indicator_of_notMem hyE]
      have hint_le := lintegral_mono_ae hae_le
      rw [lintegral_const_mul _ ((measurable_one.indicator hprojE_meas)),
        lintegral_indicator hprojE_meas] at hint_le
      simp only [Pi.one_apply, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
        Set.univ_inter, one_mul] at hint_le
      rw [lintegral_finsetSum _ fun idx _ => measurable_one.indicator (hpiece_meas idx)] at hint_le
      have hsum_piece : (∑ idx : Xc ⊕ Yc,
          ∫⁻ y, (proj (piece idx) θ).indicator (1 : ℝ → ℝ≥0∞) y ∂volume) =
          ENNReal.ofReal |Real.cos θ| * (∑ x₀ ∈ Xc, μH[1] (V x₀)) +
          ENNReal.ofReal |Real.sin θ| * (∑ y₀ ∈ Yc, μH[1] (H y₀)) := by
        have hterm : ∀ idx : Xc ⊕ Yc,
            (∫⁻ y, (proj (piece idx) θ).indicator (1 : ℝ → ℝ≥0∞) y ∂volume) =
            volume (proj (piece idx) θ) := by
          intro idx
          rw [lintegral_indicator (hpiece_meas idx)]
          simp
        simp_rw [hterm, Fintype.sum_sum_type, Finset.univ_eq_attach]
        have hsum1 : (∑ x₀ ∈ Xc.attach, volume (proj (piece (Sum.inl x₀)) θ)) =
            ENNReal.ofReal |Real.cos θ| * ∑ x₀ ∈ Xc, μH[1] (V x₀) := by
          rw [Finset.mul_sum, ← Finset.sum_attach Xc (fun x₀ => ENNReal.ofReal |Real.cos θ| * μH[1] (V x₀))]
          congr 1 with x₀
          have himg : proj (piece (Sum.inl x₀)) θ =
              (fun y : ℝ => -Real.sin θ * x₀.1 + Real.cos θ * y) '' {y : ℝ | mkPt x₀.1 y ∈ frontier E} := by
            dsimp [piece, proj]
            rw [hV_img x₀.1, Set.image_image]
            rfl
          rw [himg, volume_image_affine, hV_img x₀.1, hausdorff_vert]
        have hsum2 : (∑ y₀ ∈ Yc.attach, volume (proj (piece (Sum.inr y₀)) θ)) =
            ENNReal.ofReal |Real.sin θ| * ∑ y₀ ∈ Yc, μH[1] (H y₀) := by
          rw [Finset.mul_sum, ← Finset.sum_attach Yc (fun y₀ => ENNReal.ofReal |Real.sin θ| * μH[1] (H y₀))]
          congr 1 with y₀
          have himg : proj (piece (Sum.inr y₀)) θ =
              (fun x : ℝ => Real.cos θ * y₀.1 + (-Real.sin θ) * x) '' {x : ℝ | mkPt x y₀.1 ∈ frontier E} := by
            dsimp [piece, proj]
            rw [hH_img y₀.1, Set.image_image]
            congr 1 with x
            simp only [mkPt, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            ring
          rw [himg, volume_image_affine, abs_neg, hH_img y₀.1, hausdorff_horiz]
        rw [hsum1, hsum2]
      rw [hsum_piece] at hint_le
      exact hint_le
    let α : Fin (k' + 1) → ℝ → ℝ := fun i θ =>
      min (-Real.sin θ * a i) (-Real.sin θ * b i) + min (Real.cos θ * c i) (Real.cos θ * d i)
    let β : Fin (k' + 1) → ℝ → ℝ := fun i θ =>
      max (-Real.sin θ * a i) (-Real.sin θ * b i) + max (Real.cos θ * c i) (Real.cos θ * d i)
    have hproj_R : ∀ i θ, proj (R i) θ = Set.Icc (α i θ) (β i θ) := by
      intro i θ
      apply subset_antisymm
      · rintro y ⟨p, hp, rfl⟩
        have h0 := hp.1
        have h1 := hp.2
        change p 0 ∈ Set.Icc (a i) (b i) at h0
        change p 1 ∈ Set.Icc (c i) (d i) at h1
        have hs : min (-Real.sin θ * a i) (-Real.sin θ * b i) ≤ -Real.sin θ * p 0 ∧
            -Real.sin θ * p 0 ≤ max (-Real.sin θ * a i) (-Real.sin θ * b i) := by
          rcases le_total (-Real.sin θ) 0 with h | h
          · have ha_le : -Real.sin θ * b i ≤ -Real.sin θ * a i := mul_le_mul_of_nonpos_left (ha i).le h
            rw [min_eq_right ha_le, max_eq_left ha_le]
            exact ⟨mul_le_mul_of_nonpos_left h0.2 h, mul_le_mul_of_nonpos_left h0.1 h⟩
          · have ha_le : -Real.sin θ * a i ≤ -Real.sin θ * b i := mul_le_mul_of_nonneg_left (ha i).le h
            rw [min_eq_left ha_le, max_eq_right ha_le]
            exact ⟨mul_le_mul_of_nonneg_left h0.1 h, mul_le_mul_of_nonneg_left h0.2 h⟩
        have hc' : min (Real.cos θ * c i) (Real.cos θ * d i) ≤ Real.cos θ * p 1 ∧
            Real.cos θ * p 1 ≤ max (Real.cos θ * c i) (Real.cos θ * d i) := by
          rcases le_total (Real.cos θ) 0 with h | h
          · have hc_le : Real.cos θ * d i ≤ Real.cos θ * c i := mul_le_mul_of_nonpos_left (hc i).le h
            rw [min_eq_right hc_le, max_eq_left hc_le]
            exact ⟨mul_le_mul_of_nonpos_left h1.2 h, mul_le_mul_of_nonpos_left h1.1 h⟩
          · have hc_le : Real.cos θ * c i ≤ Real.cos θ * d i := mul_le_mul_of_nonneg_left (hc i).le h
            rw [min_eq_left hc_le, max_eq_right hc_le]
            exact ⟨mul_le_mul_of_nonneg_left h1.1 h, mul_le_mul_of_nonneg_left h1.2 h⟩
        exact ⟨by dsimp [pProj, α]; linarith, by dsimp [pProj, β]; linarith⟩
      · intro y hy
        have hR_conv : Convex ℝ (R i) := by
          intro x hx z hz u v hu hv huv
          simp only [R, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Set.mem_Icc] at hx hz ⊢
          have ha' : a i = u * a i + v * a i := by rw [← add_mul, huv, one_mul]
          have hb' : b i = u * b i + v * b i := by rw [← add_mul, huv, one_mul]
          have hc' : c i = u * c i + v * c i := by rw [← add_mul, huv, one_mul]
          have hd' : d i = u * d i + v * d i := by rw [← add_mul, huv, one_mul]
          exact ⟨⟨by rw [ha']; gcongr; exacts [hx.1.1, hz.1.1],
                  by rw [hb']; gcongr; exacts [hx.1.2, hz.1.2]⟩,
                 ⟨by rw [hc']; gcongr; exacts [hx.2.1, hz.2.1],
                  by rw [hd']; gcongr; exacts [hx.2.2, hz.2.2]⟩⟩
        have hmin_mem : α i θ ∈ proj (R i) θ := by
          let x₀ : ℝ := if -Real.sin θ ≤ 0 then b i else a i
          let y₀ : ℝ := if Real.cos θ ≤ 0 then d i else c i
          refine ⟨mkPt x₀ y₀, ⟨⟨by dsimp [x₀]; split_ifs <;> linarith [ha i],
            by dsimp [x₀]; split_ifs <;> linarith [ha i]⟩,
            ⟨by dsimp [y₀]; split_ifs <;> linarith [hc i],
            by dsimp [y₀]; split_ifs <;> linarith [hc i]⟩⟩, ?_⟩
          dsimp [pProj, α, x₀, y₀]
          by_cases hs : -Real.sin θ ≤ 0 <;> by_cases hc' : Real.cos θ ≤ 0
          · simp only [hs, hc', ↓reduceIte]
            rw [min_eq_right (mul_le_mul_of_nonpos_left (ha i).le hs),
                min_eq_right (mul_le_mul_of_nonpos_left (hc i).le hc')]
          · simp only [hs, hc', ↓reduceIte]
            rw [min_eq_right (mul_le_mul_of_nonpos_left (ha i).le hs),
                min_eq_left (mul_le_mul_of_nonneg_left (hc i).le (le_of_not_ge hc'))]
          · simp only [hs, hc', ↓reduceIte]
            rw [min_eq_left (mul_le_mul_of_nonneg_left (ha i).le (le_of_not_ge hs)),
                min_eq_right (mul_le_mul_of_nonpos_left (hc i).le hc')]
          · simp only [hs, hc', ↓reduceIte]
            rw [min_eq_left (mul_le_mul_of_nonneg_left (ha i).le (le_of_not_ge hs)),
                min_eq_left (mul_le_mul_of_nonneg_left (hc i).le (le_of_not_ge hc'))]
        have hmax_mem : β i θ ∈ proj (R i) θ := by
          let x₀ : ℝ := if -Real.sin θ ≤ 0 then a i else b i
          let y₀ : ℝ := if Real.cos θ ≤ 0 then c i else d i
          refine ⟨mkPt x₀ y₀, ⟨⟨by dsimp [x₀]; split_ifs <;> linarith [ha i],
            by dsimp [x₀]; split_ifs <;> linarith [ha i]⟩,
            ⟨by dsimp [y₀]; split_ifs <;> linarith [hc i],
            by dsimp [y₀]; split_ifs <;> linarith [hc i]⟩⟩, ?_⟩
          dsimp [pProj, β, x₀, y₀]
          by_cases hs : -Real.sin θ ≤ 0 <;> by_cases hc' : Real.cos θ ≤ 0
          · simp only [hs, hc', ↓reduceIte]
            rw [max_eq_left (mul_le_mul_of_nonpos_left (ha i).le hs),
                max_eq_left (mul_le_mul_of_nonpos_left (hc i).le hc')]
          · simp only [hs, hc', ↓reduceIte]
            rw [max_eq_left (mul_le_mul_of_nonpos_left (ha i).le hs),
                max_eq_right (mul_le_mul_of_nonneg_left (hc i).le (le_of_not_ge hc'))]
          · simp only [hs, hc', ↓reduceIte]
            rw [max_eq_right (mul_le_mul_of_nonneg_left (ha i).le (le_of_not_ge hs)),
                max_eq_left (mul_le_mul_of_nonpos_left (hc i).le hc')]
          · simp only [hs, hc', ↓reduceIte]
            rw [max_eq_right (mul_le_mul_of_nonneg_left (ha i).le (le_of_not_ge hs)),
                max_eq_right (mul_le_mul_of_nonneg_left (hc i).le (le_of_not_ge hc'))]
        let Llin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
          { toFun := pProj θ
            map_add' := fun u v => by dsimp [pProj]; ring
            map_smul' := fun r u => by dsimp [pProj]; ring }
        have hconv_img : Convex ℝ (proj (R i) θ) := hR_conv.linear_image Llin
        exact (hconv_img.ordConnected).out hmin_mem hmax_mem hy
    have hproj_int_able : IntervalIntegrable (fun θ => volume.real (proj E θ)) volume 0 (2 * Real.pi) := by
      let Srect : Set (ℝ × ℝ) := ⋃ i : Fin (k' + 1), {q : ℝ × ℝ | α i q.1 ≤ q.2 ∧ q.2 ≤ β i q.1}
      have hSrect_closed : IsClosed Srect := by
        apply isClosed_iUnion_of_finite
        intro i
        have hα : Continuous (α i) := by fun_prop
        have hβ : Continuous (β i) := by fun_prop
        exact (isClosed_le (hα.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd (hβ.comp continuous_fst))
      let μ1 := volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))
      let μ2 := volume.restrict (Set.Icc (-2 * M) (2 * M))
      have : IsFiniteMeasure μ1 := ⟨by simp [μ1, Real.volume_Icc, ENNReal.mul_lt_top]⟩
      have : IsFiniteMeasure μ2 := ⟨by simp [μ2, Real.volume_Icc]⟩
      let f : ℝ × ℝ → ℝ := Srect.indicator (fun _ => 1)
      have hf_int : Integrable f (μ1.prod μ2) := by
        refine Integrable.of_mem_Icc 0 1 ?_ ?_
        · exact (measurable_one.indicator hSrect_closed.measurableSet).aemeasurable
        · filter_upwards with q
          dsimp [f]
          by_cases hq : q ∈ Srect
          · simp [Set.indicator_of_mem hq]
          · simp [Set.indicator_of_notMem hq]
      have hprod := hf_int.integral_prod_left
      have heq_f : ∀ θ : ℝ, (∫ y, f (θ, y) ∂μ2) = volume.real (proj E θ) := by
        intro θ
        have hsub_proj : proj E θ ⊆ Set.Icc (-2 * M) (2 * M) := by
          rintro y ⟨x, hx, rfl⟩
          obtain ⟨h0, h1⟩ := hE_bdd_coord x hx
          have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
          have hs1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
          have hy_abs : |pProj θ x| ≤ 2 * M := by
            calc |pProj θ x| = |-Real.sin θ * x 0 + Real.cos θ * x 1| := rfl
              _ ≤ |-Real.sin θ * x 0| + |Real.cos θ * x 1| := abs_add_le _ _
              _ = |Real.sin θ| * |x 0| + |Real.cos θ| * |x 1| := by rw [abs_mul, abs_mul, abs_neg]
              _ ≤ 1 * M + 1 * M := by gcongr
              _ = 2 * M := by ring
          have h' := abs_le.mp hy_abs
          dsimp [pProj] at h'
          exact ⟨by linarith, by linarith⟩
        have hset_eq : (fun y : ℝ => f (θ, y)) = (proj E θ).indicator (fun _ => (1 : ℝ)) := by
          ext y
          have hmem : (θ, y) ∈ Srect ↔ y ∈ proj E θ := by
            simp only [Srect, Set.mem_iUnion, Set.mem_ofPred_eq, proj, E, Set.mem_image]
            constructor
            · rintro ⟨i, hi⟩
              have : y ∈ proj (R i) θ := by rw [hproj_R i θ]; exact hi
              rcases this with ⟨x, hx, rfl⟩
              exact ⟨x, ⟨i, hx⟩, rfl⟩
            · rintro ⟨x, hx, rfl⟩
              rcases hx with ⟨i, hi⟩
              refine ⟨i, ?_⟩
              have hmem_R : pProj θ x ∈ proj (R i) θ := ⟨x, hi, rfl⟩
              rwa [hproj_R i θ] at hmem_R
          have hprojE_meas : MeasurableSet (proj E θ) := by
            have hp_cont : Continuous (pProj θ) :=
              (continuous_const.mul (EuclideanSpace.proj 0).continuous).add
                (continuous_const.mul (EuclideanSpace.proj 1).continuous)
            exact (hE_compact.image hp_cont).isClosed.measurableSet
          by_cases hy : y ∈ proj E θ
          · have hq : (θ, y) ∈ Srect := hmem.mpr hy
            simp [f, Set.indicator_of_mem hq, Set.indicator_of_mem hy]
          · have hq : (θ, y) ∉ Srect := fun h => hy (hmem.mp h)
            simp [f, Set.indicator_of_notMem hq, Set.indicator_of_notMem hy]
        have hprojE_meas : MeasurableSet (proj E θ) := by
          have hp_cont : Continuous (pProj θ) :=
            (continuous_const.mul (EuclideanSpace.proj 0).continuous).add
              (continuous_const.mul (EuclideanSpace.proj 1).continuous)
          exact (hE_compact.image hp_cont).isClosed.measurableSet
        dsimp [μ2]
        rw [hset_eq, setIntegral_indicator hprojE_meas]
        simp only [integral_const, smul_eq_mul, mul_one, Measure.real_def,
          Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          Set.inter_eq_right.mpr hsub_proj]
      simp_rw [heq_f] at hprod
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).mpr hprod
    let bad : Set ℝ :=
      (Set.range fun m : ℤ => (2 * (m : ℝ) + 1) * Real.pi / 2) ∪
        (Set.range fun m : ℤ => (m : ℝ) * Real.pi)
    have hbad_null : volume bad = 0 :=
      ((Set.countable_range _).union (Set.countable_range _)).measure_zero _
    have hae_bound : (fun θ => 2 * volume.real (proj E θ)) ≤ᵐ[volume]
        (fun θ => |Real.cos θ| * Vtot + |Real.sin θ| * Htot) := by
      have hmem : ∀ᵐ θ ∂volume, θ ∉ bad := compl_mem_ae_iff.mpr (by simpa using hbad_null)
      filter_upwards [hmem] with θ hθ
      have hcos : Real.cos θ ≠ 0 := fun hc' => hθ (Or.inl (by
        rw [Real.cos_eq_zero_iff] at hc'
        rcases hc' with ⟨m, hm⟩
        exact ⟨m, hm.symm⟩))
      have hsin : Real.sin θ ≠ 0 := fun hs => hθ (Or.inr (by
        rw [Real.sin_eq_zero_iff] at hs
        rcases hs with ⟨m, hm⟩
        exact ⟨m, hm⟩))
      have hle := hproj_sub θ hcos hsin
      have hrhs_lt : ENNReal.ofReal |Real.cos θ| * (∑ x₀ ∈ Xc, μH[1] (V x₀)) +
          ENNReal.ofReal |Real.sin θ| * (∑ y₀ ∈ Yc, μH[1] (H y₀)) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun x₀ _ => hV_lt x₀),
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun y₀ _ => hH_lt y₀)⟩
      have htoReal := ENNReal.toReal_mono hrhs_lt.ne hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_add
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun x₀ _ => hV_lt x₀)).ne
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.mpr fun y₀ _ => hH_lt y₀)).ne,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal (abs_nonneg _),
        ENNReal.toReal_sum (fun x₀ _ => (hV_lt x₀).ne),
        ENNReal.toReal_sum (fun y₀ _ => (hH_lt y₀).ne)] at htoReal
      exact htoReal
    have hrhs_int : IntervalIntegrable (fun θ => |Real.cos θ| * Vtot + |Real.sin θ| * Htot)
        volume 0 (2 * Real.pi) :=
      ((by fun_prop : Continuous (fun θ => |Real.cos θ| * Vtot + |Real.sin θ| * Htot)).intervalIntegrable
        0 (2 * Real.pi))
    have hint_mono := intervalIntegral.integral_mono_ae (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (hproj_int_able.const_mul 2) hrhs_int hae_bound
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((by fun_prop : Continuous (fun θ => |Real.cos θ|)).intervalIntegrable 0 (2 * Real.pi) |>.mul_const Vtot)
      ((by fun_prop : Continuous (fun θ => |Real.sin θ|)).intervalIntegrable 0 (2 * Real.pi) |>.mul_const Htot),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      integral_abs_cos_two_pi, integral_abs_sin_two_pi] at hint_mono
    rw [cauchyArea2D, hfr_toReal]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_503168.main := by
  exact ⟨part_rects, part_square, part_segment⟩
