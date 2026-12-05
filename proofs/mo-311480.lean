import OMAStatements.S_mo_311480

open OMA.S_mo_311480
open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

private noncomputable abbrev H : Measure ℂ := Measure.hausdorffMeasure 1
private abbrev S := Metric.sphere (0 : ℂ) 1

private noncomputable def parametr (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I

private theorem unit_length_finite : H S < ⊤ := by
  have hI : Isometry (fun z : ℂ => z * Complex.I) :=
    Isometry.of_dist_eq (fun x y => by simp [dist_eq_norm, ← sub_mul])
  have hL : LipschitzWith 2 parametr := by
    have hh := (Complex.isometry_ofReal.lipschitz.comp Real.lipschitzWith_cos).add
      (hI.lipschitz.comp (Complex.isometry_ofReal.lipschitz.comp Real.lipschitzWith_sin))
    rw [show (1 * 1 + 1 * (1 * 1) : ℝ≥0) = 2 by norm_num] at hh
    exact hh
  have hs : S ⊆ parametr '' Icc (-Real.pi) Real.pi := by
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
    rw [parametr, Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    simpa [hz'] using Complex.norm_mul_exp_arg_mul_I z
  have hh := hL.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) (Icc (-Real.pi) Real.pi)
  refine (measure_mono hs |>.trans hh).trans_lt ?_
  rw [hausdorffMeasure_real, Real.volume_Icc]
  simpa using ENNReal.mul_lt_top (by simp : (2 : ℝ≥0∞) < ⊤)
    (ENNReal.ofReal_lt_top (r := Real.pi + Real.pi))

private theorem unit_length_positive : 0 < H S := by
  have hs : Icc (-1 : ℝ) 1 ⊆ Complex.re '' S := by
    intro x hx
    let y := Real.sqrt (1 - x ^ 2)
    let z : ℂ := ⟨x, y⟩
    have hright : 0 ≤ 1 + x := by linarith [hx.1]
    have hpos : 0 ≤ 1 - x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hright]
    have hz : ‖z‖ = 1 := by
      have hh : ‖z‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        change x * x + y * y = 1
        nlinarith [Real.sq_sqrt hpos]
      nlinarith [norm_nonneg z]
    exact ⟨z, by simpa [Metric.mem_sphere, dist_eq_norm] using hz, rfl⟩
  have hre : LipschitzWith 1 Complex.re := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Real.dist_eq, dist_eq_norm, ← Complex.sub_re] using Complex.abs_re_le_norm (x-y)
  have hh := hre.hausdorffMeasure_image_le (by norm_num : (0 : ℝ) ≤ 1) S
  have hvol : 0 < Measure.hausdorffMeasure 1 (Icc (-1 : ℝ) 1) := by
    rw [hausdorffMeasure_real, Real.volume_Icc]
    norm_num
  have hh' : Measure.hausdorffMeasure 1 (Complex.re '' S) ≤ H S := by simpa using hh
  exact hvol.trans_le ((measure_mono hs).trans hh')

private theorem sphere_image (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Metric.sphere c r = (fun z : ℂ => c + z) '' (r • S) := by
  ext z
  constructor
  · intro hz
    have hn : ‖z - c‖ = r := by simpa only [Metric.mem_sphere, dist_eq_norm] using hz
    refine ⟨z - c, ⟨r⁻¹ • (z - c), ?_, smul_inv_smul₀ hr.ne' _⟩, ?_⟩
    · simp [Metric.mem_sphere, dist_eq_norm, norm_smul, hn, abs_of_pos hr, hr.ne']
    · abel
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hw' : ‖w‖ = 1 := by simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hw
    simp [Metric.mem_sphere, dist_eq_norm, norm_smul, abs_of_pos hr, hw']

private theorem sphere_length (c : ℂ) {r : ℝ} (hr : 0 < r) :
    H (Metric.sphere c r) = ENNReal.ofReal r * H S := by
  rw [sphere_image c hr, (isometry_add_left c).hausdorffMeasure_image
    (Or.inl zero_le_one), Measure.hausdorffMeasure_smul₀ zero_le_one hr.ne']
  simp [Real.nnnorm_of_nonneg hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le, smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_311480.main := by
  classical
  refine ⟨H S, unit_length_positive, unit_length_finite, ?_⟩
  intro ε hε N
  let r : ℝ := ((N + 1 : ℕ) : ℝ)⁻¹
  let D : ℝ := 2 * ε + 3
  let c (i : Fin (N+1)) : ℂ := (D * (i.val : ℝ) : ℝ)
  let M := ⋃ i, Metric.sphere (c i) r
  have hn : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hr : 0 < r := inv_pos.mpr hn
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos N)
  have hD : 0 < D := by dsimp [D]; linarith
  have hdist (i j : Fin (N+1)) (hij : i ≠ j) : D ≤ dist (c i) (c j) := by
    have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hsep : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne hval with h | h
      · have hh : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hh : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have he : dist (c i) (c j) = D * |(i.val : ℝ) - (j.val : ℝ)| := by
      change dist ((D * (i.val : ℝ) : ℝ) : ℂ) ((D * (j.val : ℝ) : ℝ) : ℂ) = _
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hD]
    rw [he]
    simpa using mul_le_mul_of_nonneg_left hsep hD.le
  have hseparated (i j : Fin (N+1)) (hij : i ≠ j) : 2 * r < dist (c i) (c j) := by
    have hh := hdist i j hij
    dsimp [D] at hh
    linarith
  refine ⟨r, c, hr, hseparated, ?_, ?_, ?_⟩
  · exact isCompact_iUnion (fun _ => isCompact_sphere _ _)
  · change H M = H S
    have hdis : Pairwise (fun i j : Fin (N + 1) =>
        Disjoint (Metric.sphere (c i) r) (Metric.sphere (c j) r)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hiz hjz
      have hh := dist_triangle (c i) z (c j)
      have hi : dist (c i) z = r := (dist_comm _ _).trans hiz
      have hj : dist z (c j) = r := hjz
      rw [hi, hj] at hh
      linarith [hseparated i j hij]
    change H (⋃ i, Metric.sphere (c i) r) = H S
    rw [measure_iUnion hdis (fun i => (isCompact_sphere (c i) r).isClosed.measurableSet)]
    simp_rw [sphere_length _ hr]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc]
    have hreal : ENNReal.ofReal r = ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      change ENNReal.ofReal (((N + 1 : ℕ) : ℝ)⁻¹) = _
      rw [ENNReal.ofReal_inv_of_pos hn, ENNReal.ofReal_natCast]
    rw [hreal, ENNReal.mul_inv_cancel, one_mul]
    · exact_mod_cast Nat.succ_ne_zero N
    · exact ENNReal.natCast_ne_top _
  · intro P hP
    let x (i : Fin (N+1)) : ℂ := c i + (r : ℂ)
    have hx (i : Fin (N+1)) : x i ∈ M := by
      refine mem_iUnion.mpr ⟨i, ?_⟩
      simp [x, Metric.mem_sphere, dist_eq_norm, abs_of_pos hr]
    choose p hp hxp using fun i => hP (x i) (hx i)
    let f (i : Fin (N+1)) : P := ⟨p i, hp i⟩
    have hf : Function.Injective f := by
      intro i j he
      by_contra hij
      have hpij : p i = p j := congrArg Subtype.val he
      have hh := dist_triangle (x i) (p i) (x j)
      have hxi := hxp i
      rw [hpij] at hxi
      rw [dist_comm (p i) (x j), hpij] at hh
      have hd : dist (x i) (x j) = dist (c i) (c j) := by
        simp [x]
      rw [hd] at hh
      have hd' := hdist i j hij
      dsimp [D] at hd'
      linarith [hxp j]
    simpa using Fintype.card_le_of_injective f hf
