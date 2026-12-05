import OMAStatements.S_mo_89807



open MeasureTheory Metric Set
open scoped Pointwise ENNReal RealInnerProductSpace
open OMA.S_mo_89807

namespace Sol89807

private abbrev ES (d : Type*) := EuclideanSpace ℝ d
private abbrev Fd (d : ℕ) := Fin (d + 1)



noncomputable def scal {d : ℕ} (i0 : Fin d) (a b : ℝ) :
    ES (Fin d) →ₗ[ℝ] ES (Fin d) :=
  Matrix.toEuclideanLin (Matrix.diagonal (fun i => if i = i0 then a else b))

theorem scal_apply {d : ℕ} (i0 : Fin d) (a b : ℝ) (z : ES (Fin d)) (i : Fin d) :
    scal i0 a b z i = (if i = i0 then a else b) * z i := by
  simp [scal, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

theorem det_scal {d : ℕ} (i0 : Fin d) (a b : ℝ) :
    LinearMap.det (scal i0 a b) = a * b ^ (d - 1) := by
  classical
  unfold scal
  rw [LinearMap.det_toLpLin, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  simp only [if_pos rfl]
  congr 1
  calc
    ∏ i ∈ Finset.univ.erase i0, (if i = i0 then a else b) =
        ∏ i ∈ Finset.univ.erase i0, b := by
      apply Finset.prod_congr rfl
      intro i hi
      exact if_neg (Finset.mem_erase.mp hi).1
    _ = b ^ (d - 1) := by simp

theorem norm_scal_sq {d : ℕ} (i0 : Fin d) (a b : ℝ) (z : ES (Fin d)) :
    ‖scal i0 a b z‖ ^ 2 = a ^ 2 * z i0 ^ 2 + b ^ 2 * (‖z‖ ^ 2 - z i0 ^ 2) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h (i : Fin d) :
      (scal i0 a b z i) ^ 2 =
        b ^ 2 * z i ^ 2 + (if i = i0 then (a ^ 2 - b ^ 2) * z i ^ 2 else 0) := by
    rw [scal_apply]
    by_cases hi : i = i0
    · simp only [hi, if_true]
      ring
    · simp only [hi, if_false, add_zero, mul_pow]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem volume_preimage_scal {d : ℕ} (i0 : Fin d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : Set (ES (Fin d))) :
    volume (scal i0 a b ⁻¹' s) = ENNReal.ofReal (a⁻¹ * b⁻¹ ^ (d - 1)) * volume s := by
  have hdet : 0 < LinearMap.det (scal i0 a b) := by
    rw [det_scal]
    exact mul_pos ha (pow_pos hb _)
  rw [Measure.addHaar_preimage_linearMap volume (ne_of_gt hdet) s]
  rw [abs_of_pos (inv_pos.mpr hdet), det_scal, mul_inv, inv_pow]


theorem exists_isometry_to_single {d : ℕ} (i0 : Fin d) (y : ES (Fin d))
    (hy : ‖y‖ = 1) :
    ∃ Q : ES (Fin d) ≃ₗᵢ[ℝ] ES (Fin d),
      Q y = EuclideanSpace.single i0 1 := by
  refine ⟨Submodule.reflection (ℝ ∙ (y - EuclideanSpace.single i0 1))ᗮ, ?_⟩
  apply Submodule.reflection_sub
  simpa only [PiLp.norm_single, norm_one] using hy


theorem isometry_apply_coord {d : ℕ} (i0 : Fin d) (y : ES (Fin d))
    (Q : ES (Fin d) ≃ₗᵢ[ℝ] ES (Fin d))
    (hQ : Q y = EuclideanSpace.single i0 1) (z : ES (Fin d)) :
    Q z i0 = ⟪z, y⟫ := by
  simpa [hQ, EuclideanSpace.inner_single_right] using Q.inner_map_map z y



theorem ellipsoid_subset_cone {d : ℕ} (i0 : Fin d) (y : ES (Fin d)) (hy : ‖y‖ = 1)
    (Q : ES (Fin d) ≃ₗᵢ[ℝ] ES (Fin d))
    (hQ : Q y = EuclideanSpace.single i0 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Q ⁻¹' ((fun v => v - (5 / 8 : ℝ) • EuclideanSpace.single i0 1) ⁻¹'
        (scal i0 8 (4 / ρ) ⁻¹' ball 0 1)) ⊆
      Ioo (0 : ℝ) 1 • ((↑) '' {x : sphere (0 : ES (Fin d)) 1 |
        dist (x : ES (Fin d)) y < ρ}) := by
  intro w hw
  let n : ℝ := ‖w‖
  let s : ℝ := Q w i0
  have hn0 : 0 ≤ n := norm_nonneg w
  have hsinner : s = ⟪w, y⟫ := isometry_apply_coord i0 y Q hQ w
  have hab : |s| ≤ n := by
    rw [hsinner]
    simpa [n, hy] using abs_real_inner_le_norm w y
  have hsn : s ≤ n := (abs_le.mp hab).2
  have hns : -n ≤ s := (abs_le.mp hab).1
  have hp0 : 0 ≤ n ^ 2 - s ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsn) (show 0 ≤ n + s by linarith only [hns])]
  let z := Q w - (5 / 8 : ℝ) • EuclideanSpace.single i0 1
  have hzcoord : z i0 = s - 5 / 8 := by
    simp [z, s, PiLp.sub_apply, PiLp.smul_apply]
  have hznorm : ‖z‖ ^ 2 = n ^ 2 + (5 / 8 : ℝ) ^ 2 - 2 * (5 / 8 : ℝ) * s := by
    dsimp [z]
    rw [norm_sub_sq_real, Q.norm_map, real_inner_smul_right]
    simp [norm_smul, EuclideanSpace.inner_single_right, n, s]
    <;> ring
  have hzperp : ‖z‖ ^ 2 - z i0 ^ 2 = n ^ 2 - s ^ 2 := by
    rw [hznorm, hzcoord]
    ring
  have hw' : ‖scal i0 8 (4 / ρ) z‖ < 1 := by
    simpa only [mem_preimage, mem_ball, dist_zero_right] using hw
  have hw2 : ‖scal i0 8 (4 / ρ) z‖ ^ 2 < 1 := by
    nlinarith only [hw', norm_nonneg (scal i0 8 (4 / ρ) z)]
  rw [norm_scal_sq, hzperp, hzcoord] at hw2
  have haxis : 64 * (s - 5 / 8) ^ 2 < 1 := by
    nlinarith only [hw2, mul_nonneg (sq_nonneg (4 / ρ)) hp0]
  have hslo : 1 / 2 < s := by
    nlinarith only [haxis, sq_nonneg (s - 1 / 2)]
  have hshi : s < 3 / 4 := by
    nlinarith only [haxis, sq_nonneg (s - 3 / 4)]
  have hr2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hperp : n ^ 2 - s ^ 2 < ρ ^ 2 / 16 := by
    have ht : (4 / ρ) ^ 2 * (n ^ 2 - s ^ 2) < 1 := by
      nlinarith only [hw2, sq_nonneg (s - 5 / 8)]
    have he : (4 / ρ) ^ 2 * (n ^ 2 - s ^ 2) =
        16 * (n ^ 2 - s ^ 2) / ρ ^ 2 := by
      ring
    rw [he] at ht
    have ht' := (div_lt_iff₀ hr2).mp ht
    linarith only [ht']
  have hnlo : 1 / 2 < n := lt_of_lt_of_le hslo hsn
  have hnpos : 0 < n := by linarith only [hnlo]
  have hnne : n ≠ 0 := ne_of_gt hnpos
  have hrle : ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hnhi : n < 1 := by
    have hs2 : s ^ 2 < 9 / 16 := by
      nlinarith only [mul_pos (sub_pos.mpr hshi) (show 0 < 3 / 4 + s by linarith only [hslo])]
    nlinarith only [hs2, hperp, hrle, hn0]
  have hgap : n - s ≤ n ^ 2 - s ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsn) (show 0 ≤ n + s - 1 by linarith only [hnlo, hslo])]
  have hcap : 2 * (n - s) < ρ ^ 2 * n := by
    have hm := mul_pos hr2 (show 0 < n - 1 / 2 by linarith only [hnlo])
    nlinarith only [hm, hgap, hperp, hr2]
  have hxnorm : ‖n⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos)]
    change n⁻¹ * n = 1
    exact inv_mul_cancel₀ hnne
  have hdist : dist (n⁻¹ • w) y < ρ := by
    have he : dist (n⁻¹ • w) y ^ 2 = 2 - 2 * (n⁻¹ * s) := by
      rw [dist_eq_norm, norm_sub_sq_real, hxnorm, hy, real_inner_smul_left, ← hsinner]
      ring
    have he' : (dist (n⁻¹ • w) y ^ 2) * n = 2 * (n - s) := by
      rw [he]
      field_simp
      <;> ring
    have hd2 : dist (n⁻¹ • w) y ^ 2 < ρ ^ 2 := by
      apply (mul_lt_mul_iff_left₀ hnpos).mp
      nlinarith only [he', hcap]
    nlinarith only [hd2, hρ0, (show 0 ≤ dist (n⁻¹ • w) y from dist_nonneg)]
  apply Set.mem_smul.mpr
  refine ⟨n, ⟨hnpos, hnhi⟩, n⁻¹ • w, ?_, ?_⟩
  · exact ⟨⟨n⁻¹ • w, mem_sphere_zero_iff_norm.mpr hxnorm⟩, hdist, rfl⟩
  · rw [smul_smul, mul_inv_cancel₀ hnne, one_smul]


theorem volume_ellipsoid {d : ℕ} (i0 : Fin d) (c : ES (Fin d)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    volume ((fun v => v - c) ⁻¹' (scal i0 a b ⁻¹' ball (0 : ES (Fin d)) 1)) =
      ENNReal.ofReal (a⁻¹ * b⁻¹ ^ (d - 1)) * volume (ball (0 : ES (Fin d)) 1) := by
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right volume (-c)]
  exact volume_preimage_scal i0 ha hb (ball 0 1)


theorem toSphere_cap_ge {d : ℕ} (hd : 1 ≤ d) (y : ES (Fin d)) (hy : ‖y‖ = 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ENNReal.ofReal (1 / 8 * (ρ / 4) ^ (d - 1)) *
        (volume : Measure (ES (Fin d))).toSphere univ ≤
      (volume : Measure (ES (Fin d))).toSphere
        {x | dist (x : ES (Fin d)) y < ρ} := by
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨Q, hQ⟩ := exists_isometry_to_single i0 y hy
  have hC : MeasurableSet
      {x : sphere (0 : ES (Fin d)) 1 |
        dist (x : ES (Fin d)) y < ρ} :=
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).measurableSet
  have hA : MeasurableSet
      ((fun v => v - (5 / 8 : ℝ) • EuclideanSpace.single i0 1) ⁻¹'
        (scal i0 8 (4 / ρ) ⁻¹' (ball 0 1 : Set (ES (Fin d))))) :=
    (measurableSet_ball.preimage
      (scal i0 8 (4 / ρ)).continuous_of_finiteDimensional.measurable).preimage
        (continuous_id.sub continuous_const).measurable
  have hvol := volume_ellipsoid i0 ((5 / 8 : ℝ) • EuclideanSpace.single i0 1)
    (by norm_num : (0 : ℝ) < 8) (by positivity : (0 : ℝ) < 4 / ρ)
  rw [Measure.toSphere_apply' _ hC, Measure.toSphere_apply_univ]
  calc
    _ = (Module.finrank ℝ (ES (Fin d)) : ℝ≥0∞) *
        (ENNReal.ofReal (1 / 8 * (ρ / 4) ^ (d - 1)) * volume
          (ball 0 1 : Set (ES (Fin d)))) := by ac_rfl
    _ = (Module.finrank ℝ (ES (Fin d)) : ℝ≥0∞) *
        volume (Q ⁻¹' ((fun v => v - (5 / 8 : ℝ) • EuclideanSpace.single i0 1) ⁻¹'
          (scal i0 8 (4 / ρ) ⁻¹' ball 0 1))) := by
      rw [Q.measurePreserving.measure_preimage hA.nullMeasurableSet]
      simpa only [inv_div, one_div] using congrArg
        (fun t : ℝ≥0∞ => (Module.finrank ℝ (ES (Fin d)) : ℝ≥0∞) * t)
        hvol.symm
    _ ≤ _ :=
      mul_le_mul_right (measure_mono (ellipsoid_subset_cone i0 y hy Q hQ hρ0 hρ1)) _



theorem hull_subset_circumball {d : ℕ} (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) :
    convexHull ℝ (Set.range v) ⊆
      closedBall (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumcenter
        (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumradius := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨i, rfl⟩
  apply mem_closedBall.mpr
  exact le_of_eq (Affine.Simplex.dist_circumcenter_eq_circumradius
    (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d) i)


theorem radius_le_of_closedBall_subset {d : ℕ} (hd : 1 ≤ d) {x O : ES (Fin d)}
    {s R : ℝ} (hs : 0 ≤ s) (h : closedBall x s ⊆ closedBall O R) : s ≤ R := by
  let u : ES (Fin d) := EuclideanSpace.single ⟨0, hd⟩ s
  have hu : ‖u‖ = s := by
    simp [u, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hs]
  have hp : dist (x + u) O ≤ R := by
    apply h
    simpa [mem_closedBall, dist_eq_norm, hu] using le_refl s
  have hq : dist (x - u) O ≤ R := by
    apply h
    simpa [mem_closedBall, dist_eq_norm, hu] using le_refl s
  have hpq : dist (x + u) (x - u) = 2 * s := by
    rw [dist_eq_norm]
    have he : x + u - (x - u) = (2 : ℝ) • u := by
      rw [two_smul]
      abel
    rw [he, norm_smul, hu]
    norm_num
  have ht := dist_triangle (x + u) O (x - u)
  rw [hpq, dist_comm O (x - u)] at ht
  linarith


theorem circumradius_pos' {d : ℕ} (hd : 1 ≤ d) (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) :
    0 < (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumradius := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact Affine.Simplex.circumradius_pos _


theorem toSphere_univ_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < ((volume : Measure (ES (Fin d))).toSphere univ).toReal := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  apply mul_pos
  · exact_mod_cast (show 0 < d by omega)
  · exact ENNReal.toReal_pos
      (ne_of_gt (measure_ball_pos volume (0 : ES (Fin d)) one_pos))
      measure_ball_ne_top


theorem solidAngle_ge_of_ball {d : ℕ} (hd : 1 ≤ d) (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (i : Fd d) {x : ES (Fin d)} {s : ℝ}
    (hs : 0 < s) (hball : closedBall x s ⊆ convexHull ℝ (Set.range v)) :
    1 / 8 * (s / (8 * (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumradius))
        ^ (d - 1) * ((volume : Measure (ES (Fin d))).toSphere univ).toReal ≤
      solidAngle v i := by
  classical
  let R := (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumradius
  let O := (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumcenter
  let μ := (volume : Measure (ES (Fin d))).toSphere
  let D := {u : sphere (0 : ES (Fin d)) 1 |
    ∃ t : ℝ, 0 < t ∧ v i + t • (u : ES (Fin d)) ∈
      convexHull ℝ (Set.range v)}
  have hcircb : closedBall x s ⊆ closedBall O R :=
    hball.trans (hull_subset_circumball v hv)
  have hsR : s ≤ R := radius_le_of_closedBall_subset hd hs.le hcircb
  have hR : 0 < R := hs.trans_le hsR
  have hc0 : 0 ≤ 1 / 8 * (s / (8 * R)) ^ (d - 1) := by positivity
  change 1 / 8 * (s / (8 * R)) ^ (d - 1) * (μ univ).toReal ≤ (μ D).toReal
  by_cases hxi : x = v i
  · have hD : D = univ := by
      apply Set.eq_univ_of_forall
      intro u
      refine ⟨s, hs, hball ?_⟩
      rw [hxi, mem_closedBall, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      have hu : ‖(u : ES (Fin d))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp u.property
      rw [hu, mul_one]
    have hratio : s / (8 * R) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * R)).2
      linarith
    have hp : (s / (8 * R)) ^ (d - 1) ≤ 1 :=
      pow_le_one₀ (by positivity) hratio
    have hc1 : 1 / 8 * (s / (8 * R)) ^ (d - 1) ≤ 1 := by linarith
    rw [hD]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hc1
  · let L := ‖x - v i‖
    have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hxi)
    let a := L⁻¹ • (x - v i)
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      exact inv_mul_cancel₀ hL.ne'
    have hLa : L • a = x - v i := by
      dsimp [a]
      rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have hxO : dist x O ≤ R := hcircb (mem_closedBall_self hs.le)
    have hiO : dist (v i) O ≤ R :=
      hull_subset_circumball v hv (subset_convexHull ℝ (range v) (mem_range_self i))
    have hLle : L ≤ 2 * R := by
      calc
        L = dist x (v i) := (dist_eq_norm x (v i)).symm
        _ ≤ dist x O + dist O (v i) := dist_triangle x O (v i)
        _ ≤ 2 * R := by rw [dist_comm O]; linarith
    let ρ := s / (2 * R)
    have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ ≤ 1 := by
      dsimp [ρ]
      apply (div_le_iff₀ (by positivity : 0 < 2 * R)).2
      linarith
    have hcap : {u : sphere (0 : ES (Fin d)) 1 |
        dist (u : ES (Fin d)) a < ρ} ⊆ D := by
      intro u hu
      refine ⟨L, hL, hball ?_⟩
      have he : v i + L • (u : ES (Fin d)) - x =
          L • ((u : ES (Fin d)) - a) := by
        rw [smul_sub, hLa]
        abel
      rw [mem_closedBall, dist_eq_norm, he, norm_smul,
        Real.norm_eq_abs, abs_of_pos hL]
      calc
        L * ‖(u : ES (Fin d)) - a‖ ≤ L * ρ :=
          mul_le_mul_of_nonneg_left (le_of_lt hu) hL.le
        _ ≤ (2 * R) * ρ := mul_le_mul_of_nonneg_right hLle hρ0.le
        _ = s := by dsimp [ρ]; field_simp
    have hm : ENNReal.ofReal (1 / 8 * (s / (8 * R)) ^ (d - 1)) * μ univ ≤ μ D := by
      have hb := toSphere_cap_ge hd a ha hρ0 hρ1
      have he : ρ / 4 = s / (8 * R) := by dsimp [ρ]; ring
      rw [he] at hb
      exact hb.trans (measure_mono hcap)
    have ht := ENNReal.toReal_mono (measure_ne_top μ D) hm
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] using ht


theorem solidAngle_ge {d : ℕ} (hd : 2 ≤ d) (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (i : Fd d) :
    1 / 8 * (inradius v /
        (8 * (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumradius))
        ^ (d - 1) * ((volume : Measure (ES (Fin d))).toSphere univ).toReal ≤
      solidAngle v i := by
  let S : Set ℝ := {s | ∃ c : ES (Fin d),
    closedBall c s ⊆ convexHull ℝ (Set.range v)}
  let R := (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumradius
  have hR : 0 < R := circumradius_pos' (by omega) v hv
  have hzero : (0 : ℝ) ∈ S := by
    refine ⟨v i, ?_⟩
    rw [closedBall_zero]
    exact singleton_subset_iff.mpr (subset_convexHull ℝ (Set.range v) (mem_range_self i))
  have hne : S.Nonempty := ⟨0, hzero⟩
  have hb : BddAbove S := by
    refine ⟨R, ?_⟩
    intro s hs
    obtain ⟨c, hc⟩ := hs
    by_cases hs0 : 0 ≤ s
    · exact radius_le_of_closedBall_subset (by omega) hs0
        (hc.trans (hull_subset_circumball v hv))
    · exact le_trans (le_of_not_ge hs0) hR.le
  have hr : 0 ≤ inradius v := le_csSup hb hzero
  let f : ℝ → ℝ := fun s => 1 / 8 * (s / (8 * R)) ^ (d - 1) *
    ((volume : Measure (ES (Fin d))).toSphere univ).toReal
  change f (inradius v) ≤ solidAngle v i
  by_cases hr0 : inradius v = 0
  · have hexp : d - 1 ≠ 0 := by omega
    simp only [hr0, f, zero_div, zero_pow hexp, mul_zero, zero_mul]
    exact ENNReal.toReal_nonneg
  have hrpos : 0 < inradius v := lt_of_le_of_ne hr (Ne.symm hr0)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hcl : inradius v ∈ closure (Ioo 0 (inradius v)) := by
    rw [closure_Ioo (ne_of_lt hrpos)]
    exact ⟨hr, le_rfl⟩
  apply ContinuousWithinAt.closure_le hcl hf.continuousWithinAt continuousWithinAt_const
  intro s hs
  obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup hne hs.2
  obtain ⟨c, hc⟩ := hs'
  exact solidAngle_ge_of_ball (by omega) v hv i hs.1
    ((closedBall_subset_closedBall hss'.le).trans hc)





def smp {d : ℕ} (v : Fd d → ES (Fin d)) (hv : AffineIndependent ℝ v) :
    Affine.Simplex ℝ (ES (Fin d)) d :=
  ⟨v, hv⟩


noncomputable def hgt {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (j : Fd d) : ℝ :=
  (smp v hv).signedInfDist j (v j)


theorem hgt_pos {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (j : Fd d) : 0 < hgt v hv j := by
  change 0 < (smp v hv).signedInfDist j ((smp v hv).points j)
  rw [(smp v hv).signedInfDist_apply_self]
  simpa only [Affine.Simplex.height, Affine.Simplex.altitudeFoot, dist_eq_norm_vsub]
    using (smp v hv).height_pos j


theorem exists_affine_coords {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (x : ES (Fin d)) :
    ∃ w : Fd d → ℝ, ∑ j, w j = 1 ∧ x = Finset.univ.affineCombination ℝ v w := by
  have hspan : affineSpan ℝ (Set.range v) = ⊤ :=
    hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      simp [finrank_euclideanSpace_fin])
  apply eq_affineCombination_of_mem_affineSpan_of_fintype
  rw [hspan]
  trivial


theorem signedInfDist_eq {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (x : ES (Fin d)) :
    x = Finset.univ.affineCombination ℝ v (fun j => (smp v hv).signedInfDist j x / hgt v hv j) ∧
      ∑ j, (smp v hv).signedInfDist j x / hgt v hv j = 1 := by
  obtain ⟨w, hw, hx⟩ := exists_affine_coords v hv x
  have he : (fun j => (smp v hv).signedInfDist j x / hgt v hv j) = w := by
    funext j
    apply (div_eq_iff (ne_of_gt (hgt_pos v hv j))).2
    have h := (smp v hv).signedInfDist_affineCombination j hw
    rw [← (smp v hv).signedInfDist_apply_self j] at h
    change (smp v hv).signedInfDist j (Finset.univ.affineCombination ℝ v w) =
      w j * hgt v hv j at h
    rw [← hx] at h
    exact h
  rw [he]
  exact ⟨hx, hw⟩


theorem mem_hull_iff {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (x : ES (Fin d)) :
    x ∈ convexHull ℝ (Set.range v) ↔ ∀ j, 0 ≤ (smp v hv).signedInfDist j x := by
  classical
  constructor
  · intro hx j
    have hc : Convex ℝ {y : ES (Fin d) |
        0 ≤ (smp v hv).signedInfDist j y} :=
      Convex.affine_preimage ((smp v hv).signedInfDist j).toAffineMap (convex_Ici 0)
    apply convexHull_min (s := Set.range v) ?_ hc hx
    rintro _ ⟨i, rfl⟩
    change 0 ≤ (smp v hv).signedInfDist j (v i)
    by_cases hi : i = j
    · subst i
      exact (hgt_pos v hv j).le
    · have hz : (smp v hv).signedInfDist j (v i) = 0 :=
        (smp v hv).signedInfDist_apply_of_ne hi
      rw [hz]
  · intro hx
    obtain ⟨he, hw⟩ := signedInfDist_eq v hv x
    rw [he]
    exact affineCombination_mem_convexHull
      (fun j _ => div_nonneg (hx j) (hgt_pos v hv j).le) hw


theorem signedInfDist_sub_le {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (j : Fd d) (x y : ES (Fin d)) :
    |(smp v hv).signedInfDist j x - (smp v hv).signedInfDist j y| ≤ ‖x - y‖ := by
  simp only [Affine.Simplex.signedInfDist, AffineSubspace.signedInfDist_def,
    signedDist_triangle_left]
  calc
    _ ≤ dist y x := abs_signedDist_le_dist _ y x
    _ = ‖x - y‖ := by rw [dist_comm, dist_eq_norm]


theorem incenter_ball_subset {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) :
    closedBall (smp v hv).incenter (smp v hv).inradius ⊆ convexHull ℝ (Set.range v) := by
  intro x hx
  apply (mem_hull_iff v hv x).mpr
  intro j
  have hxnorm : ‖x - (smp v hv).incenter‖ ≤ (smp v hv).inradius := by
    simpa only [mem_closedBall, dist_eq_norm] using hx
  have hdist := signedInfDist_sub_le v hv j x (smp v hv).incenter
  rw [(smp v hv).signedInfDist_incenter j] at hdist
  have hlo := (abs_le.mp hdist).1
  linarith


theorem inradius_le {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) : (smp v hv).inradius ≤ inradius v := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  let S : Set ℝ := {s | ∃ c : ES (Fin d),
    closedBall c s ⊆ convexHull ℝ (Set.range v)}
  have hb : BddAbove S := by
    refine ⟨(smp v hv).circumradius, ?_⟩
    intro s hs
    obtain ⟨c, hc⟩ := hs
    by_cases hs0 : 0 ≤ s
    · exact radius_le_of_closedBall_subset hd hs0
        (hc.trans (hull_subset_circumball v hv))
    · exact le_trans (le_of_not_ge hs0) (circumradius_pos' hd v hv).le
  exact le_csSup hb ⟨(smp v hv).incenter, incenter_ball_subset v hv⟩


theorem exists_far_vertex {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) :
    ∃ k, (∀ j, ‖v j - (smp v hv).incenter‖ ≤ ‖v k - (smp v hv).incenter‖) ∧
      (smp v hv).circumradius * (smp v hv).inradius ≤ ‖v k - (smp v hv).incenter‖ ^ 2 := by
  classical
  let I := (smp v hv).incenter
  let O := (smp v hv).circumcenter
  let r := (smp v hv).inradius
  let R := (smp v hv).circumradius
  have hr : 0 < r := (smp v hv).inradius_pos
  have hb : closedBall I r ⊆ closedBall O R :=
    (incenter_ball_subset v hv).trans (hull_subset_circumball v hv)
  have hrR : r ≤ R := radius_le_of_closedBall_subset
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) hr.le hb
  have hcent : ‖I - O‖ + r ≤ R := by
    by_cases hz : ‖I - O‖ = 0
    · simpa only [hz, zero_add] using hrR
    · have ha : 0 < ‖I - O‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hp : I + (r / ‖I - O‖) • (I - O) ∈ closedBall I r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hr ha), div_mul_cancel₀ _ hz]
      have hq := hb hp
      rw [mem_closedBall, dist_eq_norm] at hq
      have he : I + (r / ‖I - O‖) • (I - O) - O =
          (1 + r / ‖I - O‖) • (I - O) := by
        rw [add_smul, one_smul]
        abel
      rw [he, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 + r / ‖I - O‖),
        add_mul, one_mul, div_mul_cancel₀ _ hz] at hq
      exact hq
  let w : Fd d → ℝ := fun j => r / hgt v hv j
  have hw : ∀ j, 0 ≤ w j := fun j => (div_pos hr (hgt_pos v hv j)).le
  have hcoords := signedInfDist_eq v hv I
  have hdist : ∀ j, (smp v hv).signedInfDist j I = r :=
    fun j => (smp v hv).signedInfDist_incenter j
  simp only [hdist] at hcoords
  have hw1 : ∑ j, w j = 1 := hcoords.2
  have hvec : ∑ j, w j • v j = I := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcoords
    exact hcoords.1.symm
  have hvecO : ∑ j, w j • (v j - O) = I - O := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul,
      hvec]
  have hcirc (j : Fd d) : ‖v j - O‖ = R :=
    (smp v hv).dist_circumcenter_eq_circumradius j
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖v j - I‖) Finset.univ_nonempty
  have hk' : ∀ j, ‖v j - I‖ ≤ ‖v k - I‖ := fun j => hk j (Finset.mem_univ j)
  refine ⟨k, hk', ?_⟩
  have hpoint (j : Fd d) :
      w j * ‖v j - I‖ ^ 2 = w j * (R ^ 2 + ‖I - O‖ ^ 2) -
        2 * inner ℝ (w j • (v j - O)) (I - O) := by
    have he : v j - I = (v j - O) - (I - O) := by abel
    rw [he, norm_sub_sq_real, hcirc, real_inner_smul_left]
    ring
  have hvar : ∑ j, w j * ‖v j - I‖ ^ 2 = R ^ 2 - ‖I - O‖ ^ 2 := by
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul,
      ← Finset.mul_sum, ← sum_inner, hvecO, real_inner_self_eq_norm_sq]
    ring
  have hmax : ∑ j, w j * ‖v j - I‖ ^ 2 ≤ ‖v k - I‖ ^ 2 := by
    calc
      _ ≤ ∑ j, w j * ‖v k - I‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hw j)
        simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) (hk' j)
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  have hcent2 : ‖I - O‖ ^ 2 ≤ (R - r) ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg (I - O))
      (show ‖I - O‖ ≤ R - r by linarith)
  change R * r ≤ ‖v k - I‖ ^ 2
  rw [hvar] at hmax
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hrR)]

namespace CodexW52629

theorem normals {d : ℕ} [NeZero d]
    (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (j : Fd d) :
    ∃ n : ES (Fin d), ‖n‖ = 1 ∧
      ∀ x y, (smp v hv).signedInfDist j x - (smp v hv).signedInfDist j y =
        inner ℝ (x - y) n := by
  let S := affineSpan ℝ ((smp v hv).points '' {j}ᶜ)
  let z := v j -ᵥ EuclideanGeometry.orthogonalProjection S (v j)
  have hz : z ≠ 0 := by
    have hp := hgt_pos v hv j
    have he : hgt v hv j = ‖z‖ := by
      exact AffineSubspace.signedInfDist_apply_self S (v j)
    rw [he] at hp
    exact norm_pos_iff.mp hp
  refine ⟨NormedSpace.normalize z, NormedSpace.norm_normalize hz, ?_⟩
  intro x y
  change ⟪NormedSpace.normalize z, x -ᵥ (Classical.ofNonempty : S)⟫ -
    ⟪NormedSpace.normalize z, y -ᵥ (Classical.ofNonempty : S)⟫ = _
  rw [← inner_sub_right, vsub_sub_vsub_cancel_right, real_inner_comm]
  rfl

theorem coords {d : ℕ} [NeZero d]
    (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (k : Fd d) (x : ES (Fin d)) :
    x - v k = ∑ j ∈ Finset.univ.erase k,
      ((smp v hv).signedInfDist j x / hgt v hv j) • (v j - v k) := by
  classical
  obtain ⟨hx, hw⟩ := signedInfDist_eq v hv x
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hx
  have he : x - v k = ∑ j, ((smp v hv).signedInfDist j x / hgt v hv j) •
      (v j - v k) := by
    rw [Finset.sum_congr rfl (fun j _ => smul_sub _ _ _), Finset.sum_sub_distrib,
      ← Finset.sum_smul, hw, one_smul, ← hx]
  rw [he]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  simp

end CodexW52629


theorem cone_slab {d : ℕ} [NeZero d] (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) (k : Fd d)
    (hk : ∀ j, ‖v j - (smp v hv).incenter‖ ≤ ‖v k - (smp v hv).incenter‖) :
    ∃ n : ES (Fin d), ‖n‖ = 1 ∧
      ∀ u : ES (Fin d), (∃ t : ℝ, 0 < t ∧ v k + t • u ∈ convexHull ℝ (Set.range v)) →
        0 ≤ inner ℝ u n ∧ inner ℝ u n ≤
          d * ((smp v hv).inradius / ‖v k - (smp v hv).incenter‖) * ‖u‖ := by
  classical
  choose n hn hD using CodexW52629.normals v hv
  let I := (smp v hv).incenter
  let r := (smp v hv).inradius
  let a := I - v k
  let L := ‖a‖
  let F := Finset.univ.erase k
  let C := fun j => inner ℝ (v j - v k) a / hgt v hv j
  have hr : 0 < r := (smp v hv).inradius_pos
  have hd : 0 < d := NeZero.pos d
  have hcard : F.card = d := by simp [F]
  have hF : F.Nonempty := Finset.card_pos.mp (by omega)
  have hzero (j : Fd d) (hj : j ∈ F) :
      (smp v hv).signedInfDist j (v k) = 0 := by
    exact (smp v hv).signedInfDist_apply_of_ne
      (Ne.symm (Finset.mem_erase.mp hj).1)
  have ha (j : Fd d) (hj : j ∈ F) : inner ℝ a (n j) = r := by
    have h := hD j I (v k)
    rw [hzero j hj] at h
    simpa [I, r, a, Affine.Simplex.signedInfDist_incenter] using h.symm
  have hL : 0 < L := by
    obtain ⟨j, hj⟩ := hF
    have h := ha j hj
    apply norm_pos_iff.mpr
    intro hz
    rw [hz, inner_zero_left] at h
    exact hr.ne' h.symm
  have hrev : ‖v k - I‖ = L := by
    exact norm_sub_rev _ _
  have hrepr (u : ES (Fin d)) :
      u = ∑ j ∈ F, (inner ℝ u (n j) / hgt v hv j) • (v j - v k) := by
    have h := CodexW52629.coords v hv k (v k + u)
    simp only [add_sub_cancel_left] at h
    conv_lhs => rw [h]
    apply Finset.sum_congr rfl
    intro j hj
    have he := hD j (v k + u) (v k)
    rw [hzero j hj, sub_zero, add_sub_cancel_left] at he
    rw [he]
  have hpair (u : ES (Fin d)) :
      inner ℝ u a = ∑ j ∈ F, inner ℝ u (n j) * C j := by
    conv_lhs => rw [hrepr u]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_smul_left]
    dsimp [C]
    ring
  have hsum : L ^ 2 = r * ∑ j ∈ F, C j := by
    have h := hpair a
    rw [real_inner_self_eq_norm_sq] at h
    change L ^ 2 = _ at h
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ha j hj]
  have hC (j : Fd d) : 0 ≤ C j := by
    apply div_nonneg _ (hgt_pos v hv j).le
    have h := hk j
    change ‖v j - I‖ ≤ ‖v k - I‖ at h
    rw [hrev] at h
    have hs : ‖v j - I‖ ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    have he : v j - I = (v j - v k) - a := by dsimp [a]; abel
    rw [he, norm_sub_sq_real] at hs
    change ‖v j - v k‖ ^ 2 - 2 * inner ℝ (v j - v k) a + L ^ 2 ≤ L ^ 2 at hs
    nlinarith only [hs, sq_nonneg ‖v j - v k‖]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image F C hF
  have hbound : L ^ 2 ≤ (d : ℝ) * r * C j := by
    have hs : (∑ i ∈ F, C i) ≤ (d : ℝ) * C j := by
      calc
        _ ≤ ∑ i ∈ F, C j := Finset.sum_le_sum hmax
        _ = _ := by simp [hcard]
    rw [hsum]
    nlinarith only [mul_le_mul_of_nonneg_left hs hr.le]
  refine ⟨n j, hn j, ?_⟩
  intro u hu
  obtain ⟨t, ht, htu⟩ := hu
  have hnonneg (i : Fd d) (hi : i ∈ F) : 0 ≤ inner ℝ u (n i) := by
    have hx := (mem_hull_iff v hv (v k + t • u)).mp htu i
    have he := hD i (v k + t • u) (v k)
    rw [hzero i hi, sub_zero, add_sub_cancel_left, real_inner_smul_left] at he
    rw [he] at hx
    exact nonneg_of_mul_nonneg_right hx ht
  refine ⟨hnonneg j hj, ?_⟩
  have hterm : inner ℝ u (n j) * C j ≤ inner ℝ u a := by
    rw [hpair]
    exact Finset.single_le_sum (fun i hi => mul_nonneg (hnonneg i hi) (hC i)) hj
  have hcs : inner ℝ u a ≤ ‖u‖ * L := real_inner_le_norm _ _
  have hdr : 0 ≤ (d : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hprod : inner ℝ u (n j) * L ^ 2 ≤ (d : ℝ) * r * (‖u‖ * L) := by
    calc
      _ ≤ inner ℝ u (n j) * ((d : ℝ) * r * C j) :=
        mul_le_mul_of_nonneg_left hbound (hnonneg j hj)
      _ = (d : ℝ) * r * (inner ℝ u (n j) * C j) := by ring
      _ ≤ (d : ℝ) * r * (‖u‖ * L) :=
        mul_le_mul_of_nonneg_left (hterm.trans hcs) hdr
  change inner ℝ u (n j) ≤ (d : ℝ) * (r / ‖v k - I‖) * ‖u‖
  rw [hrev]
  apply (mul_le_mul_iff_left₀ hL).mp
  have he : (d : ℝ) * (r / L) * ‖u‖ * L = (d : ℝ) * r * ‖u‖ := by
    field_simp
  rw [he]
  apply (mul_le_mul_iff_left₀ hL).mp
  nlinarith only [hprod]



theorem toSphere_slab_le {d : ℕ} (hd : 1 ≤ d) (n : ES (Fin d)) (hn : ‖n‖ = 1)
    {w : ℝ} (hw : 0 ≤ w) :
    ((volume : Measure (ES (Fin d))).toSphere
      {u : sphere (0 : ES (Fin d)) 1 |
        0 ≤ inner ℝ (u : ES (Fin d)) n ∧
          inner ℝ (u : ES (Fin d)) n ≤ w}).toReal ≤ d * 2 ^ (d - 1) * w := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨Q, hQ⟩ := exists_isometry_to_single i0 n hn
  let S : Set (sphere (0 : ES (Fin d)) 1) :=
    {u | 0 ≤ inner ℝ (u : ES (Fin d)) n ∧
      inner ℝ (u : ES (Fin d)) n ≤ w}
  let a : Fin d → ℝ := fun i => if i = i0 then 0 else -1
  let b : Fin d → ℝ := fun i => if i = i0 then w else 1
  have hS : MeasurableSet S := by
    have hf : Continuous (fun u : sphere (0 : ES (Fin d)) 1 =>
        inner ℝ (u : ES (Fin d)) n) :=
      continuous_subtype_val.inner continuous_const
    exact ((isClosed_le continuous_const hf).inter
      (isClosed_le hf continuous_const)).measurableSet
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' S) ⊆
      (fun z : ES (Fin d) => WithLp.ofLp (Q z)) ⁻¹' Icc a b := by
    intro z hz
    obtain ⟨r, hr, x, hx, rfl⟩ := Set.mem_smul.mp hz
    obtain ⟨u, hu, rfl⟩ := hx
    have hu0 : 0 ≤ inner ℝ (u : ES (Fin d)) n := hu.1
    have huw : inner ℝ (u : ES (Fin d)) n ≤ w := hu.2
    have hun : ‖(u : ES (Fin d))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp u.property
    have hnorm : ‖Q (r • (u : ES (Fin d)))‖ ≤ 1 := by
      rw [Q.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hun, mul_one]
      exact hr.2.le
    have hcoord : Q (r • (u : ES (Fin d))) i0 =
        r * inner ℝ (u : ES (Fin d)) n := by
      rw [isometry_apply_coord i0 n Q hQ, real_inner_smul_left]
    have haxis : 0 ≤ Q (r • (u : ES (Fin d))) i0 ∧
        Q (r • (u : ES (Fin d))) i0 ≤ w := by
      rw [hcoord]
      exact ⟨mul_nonneg hr.1.le hu0,
        (mul_le_mul_of_nonneg_left huw hr.1.le).trans
          (mul_le_of_le_one_left hw hr.2.le)⟩
    have hcoords (i : Fin d) :
        -1 ≤ Q (r • (u : ES (Fin d))) i ∧
          Q (r • (u : ES (Fin d))) i ≤ 1 := by
      apply abs_le.mp
      exact (PiLp.norm_apply_le _ i).trans hnorm
    change a ≤ WithLp.ofLp (Q (r • (u : ES (Fin d)))) ∧
      WithLp.ofLp (Q (r • (u : ES (Fin d)))) ≤ b
    constructor
    · intro i
      by_cases hi : i = i0
      · subst i
        simpa [a] using haxis.1
      · simpa [a, hi] using (hcoords i).1
    · intro i
      by_cases hi : i = i0
      · subst i
        simpa [b] using haxis.2
      · simpa [b, hi] using (hcoords i).2
  have hvol : volume (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) ≤ volume (Icc a b) := by
    have hp := (PiLp.volume_preserving_ofLp (Fin d)).comp Q.measurePreserving
    exact (measure_mono hsub).trans_eq
      (hp.measure_preimage measurableSet_Icc.nullMeasurableSet)
  have hab : a ≤ b := by
    intro i
    by_cases hi : i = i0
    · simpa [a, b, hi] using hw
    · simp [a, b, hi]
  have hbox : (volume (Icc a b)).toReal = w * 2 ^ (d - 1) := by
    rw [Real.volume_Icc_pi_toReal hab]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [a, b, if_pos rfl, sub_zero]
    congr 1
    calc
      ∏ i ∈ Finset.univ.erase i0,
          ((if i = i0 then w else 1) - (if i = i0 then 0 else -1)) =
          ∏ i ∈ Finset.univ.erase i0, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        norm_num [(Finset.mem_erase.mp hi).1]
      _ = 2 ^ (d - 1) := by simp
  have hreal : (volume (Ioo (0 : ℝ) 1 • (Subtype.val '' S))).toReal ≤
      w * 2 ^ (d - 1) := by
    rw [← hbox]
    exact ENNReal.toReal_mono isCompact_Icc.measure_ne_top hvol
  change ((volume : Measure (ES (Fin d))).toSphere S).toReal ≤ _
  rw [Measure.toSphere_apply' _ hS, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  calc
    (d : ℝ) * (volume (Ioo (0 : ℝ) 1 • (Subtype.val '' S))).toReal ≤
        d * (w * 2 ^ (d - 1)) := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg d)
    _ = d * 2 ^ (d - 1) * w := by ring


theorem minSolidAngle_le {d : ℕ} (hd : 2 ≤ d) (v : Fd d → ES (Fin d))
    (hv : AffineIndependent ℝ v) :
    minSolidAngle v ≤ (d * 2 ^ (d - 1) * d) * Real.sqrt (inradius v /
      (⟨v, hv⟩ : Affine.Simplex ℝ (ES (Fin d)) d).circumradius) := by
  haveI : NeZero d := ⟨by omega⟩
  let r := (smp v hv).inradius
  let R := (smp v hv).circumradius
  have hr : 0 < r := (smp v hv).inradius_pos
  have hR : 0 < R := circumradius_pos' (by omega) v hv
  obtain ⟨k, hk, hfar⟩ := exists_far_vertex v hv
  let L := ‖v k - (smp v hv).incenter‖
  have hfar' : R * r ≤ L ^ 2 := hfar
  have hL0 : 0 ≤ L := norm_nonneg _
  have hL : 0 < L := by
    have hprod : 0 < R * r := mul_pos hR hr
    nlinarith
  have hsq : (r / L) ^ 2 ≤ r / R := by
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hL) hR).2
    nlinarith only [mul_le_mul_of_nonneg_left hfar' hr.le]
  have hroot : r / L ≤ Real.sqrt (inradius v / R) :=
    (Real.le_sqrt_of_sq_le hsq).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (inradius_le v hv) hR.le))
  obtain ⟨n, hn, hcone⟩ := cone_slab v hv k hk
  let μ := (volume : Measure (ES (Fin d))).toSphere
  let D := {u : sphere (0 : ES (Fin d)) 1 |
    ∃ t : ℝ, 0 < t ∧ v k + t • (u : ES (Fin d)) ∈
      convexHull ℝ (Set.range v)}
  let S := {u : sphere (0 : ES (Fin d)) 1 |
    0 ≤ inner ℝ (u : ES (Fin d)) n ∧
      inner ℝ (u : ES (Fin d)) n ≤ (d : ℝ) * (r / L)}
  have hsub : D ⊆ S := by
    intro u hu
    have hc := hcone (u : ES (Fin d)) hu
    have hu1 : ‖(u : ES (Fin d))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp u.property
    simpa only [S, Set.mem_ofPred_eq, r, L, hu1, mul_one] using hc
  have hangle : solidAngle v k ≤ (d : ℝ) * 2 ^ (d - 1) * ((d : ℝ) * (r / L)) := by
    calc
      solidAngle v k = (μ D).toReal := rfl
      _ ≤ (μ S).toReal := ENNReal.toReal_mono (measure_ne_top μ S) (measure_mono hsub)
      _ ≤ _ := toSphere_slab_le (by omega) n hn (by positivity)
  have hb : BddBelow (Set.range (solidAngle v)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ENNReal.toReal_nonneg
  calc
    minSolidAngle v ≤ solidAngle v k := ciInf_le hb k
    _ ≤ (d : ℝ) * 2 ^ (d - 1) * ((d : ℝ) * (r / L)) := hangle
    _ = ((d : ℝ) * 2 ^ (d - 1) * d) * (r / L) := by ring
    _ ≤ ((d : ℝ) * 2 ^ (d - 1) * d) * Real.sqrt (inradius v / R) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)

end Sol89807

theorem OMA.solution : type_of% @OMA.S_mo_89807.main := by
  intro d hd
  refine ⟨1 / 8 * (1 / 8) ^ (d - 1) *
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal,
    d * 2 ^ (d - 1) * d, ?_, by positivity, ?_⟩
  · have := Sol89807.toSphere_univ_pos (d := d) (by omega)
    positivity
  · intro v hv
    refine ⟨?_, Sol89807.minSolidAngle_le hd v hv⟩
    refine le_ciInf (fun i => ?_)
    have h := Sol89807.solidAngle_ge hd v hv i
    calc 1 / 8 * (1 / 8) ^ (d - 1) *
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal *
          (inradius v / (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius)
            ^ (d - 1)
        = 1 / 8 * (inradius v /
            (8 * (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius))
            ^ (d - 1) * ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal := by
          rw [mul_comm 8, ← div_div, div_pow, div_pow, div_pow]
          ring
      _ ≤ solidAngle v i := h
