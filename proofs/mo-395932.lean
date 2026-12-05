import OMAStatements.S_mo_395932
/- References:
MathPhys, On Sobolev's inequality for weakly conformal maps, 2021, https://mathoverflow.net/questions/395932
-/

namespace Mo395932
open MeasureTheory Set Filter
open OMA.S_mo_395932
open scoped ENNReal Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def coords : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

lemma coord0 : coords.symm (EuclideanSpace.single 0 1) = 1 := by
  rw [← Complex.orthonormalBasisOneI.repr_self (0 : Fin 2)]
  simp [coords]

lemma coord1 : coords.symm (EuclideanSpace.single 1 1) = Complex.I := by
  rw [← Complex.orthonormalBasisOneI.repr_self (1 : Fin 2)]
  simp [coords]

noncomputable def liftMul : ℂ →L[ℝ] Plane →L[ℝ] Plane :=
  (ContinuousLinearEquiv.arrowCongr coords.toContinuousLinearEquiv
    coords.toContinuousLinearEquiv).toContinuousLinearMap.comp (ContinuousLinearMap.mul ℝ ℂ)

lemma liftMul_apply (c : ℂ) (x : Plane) : liftMul c x = coords (c * coords.symm x) := rfl

lemma liftMul_norm_le (c : ℂ) : ‖liftMul c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  rw [liftMul_apply, coords.norm_map, norm_mul, coords.symm.norm_map]

lemma liftMul_norm (c : ℂ) : ‖liftMul c‖ = ‖c‖ := by
  refine le_antisymm (liftMul_norm_le c) ?_
  have h := (liftMul c).le_opNorm (coords 1)
  simpa [liftMul_apply, coords.norm_map] using h

lemma liftMul_opNorm : ‖liftMul‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun c => ?_)
  simpa only [one_mul] using liftMul_norm_le c

noncomputable def w (a : ℝ) (x : Plane) : ℂ := (a : ℂ) - coords.symm x
-- Identify the Euclidean plane with the complex plane and put the logarithmic singularity outside the disk.
noncomputable def map (a : ℝ) (x : Plane) : Plane :=
  coords (w a x * (Complex.log (w a x) - 1))

lemma w_re_pos {a : ℝ} (ha : 1 ≤ a) {x : Plane} (hx : x ∈ B2) :
    0 < (w a x).re := by
  have hx' : ‖coords.symm x‖ < 1 := by
    rw [coords.symm.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hx
  have h := Complex.abs_re_le_norm (coords.symm x)
  simp only [w, Complex.sub_re, Complex.ofReal_re]
  linarith [le_abs_self (coords.symm x).re]

lemma w_slit {a : ℝ} (ha : 1 ≤ a) {x : Plane} (hx : x ∈ B2) :
    w a x ∈ Complex.slitPlane :=
  Or.inl (w_re_pos ha hx)

lemma w_hasFDeriv (a : ℝ) (x : Plane) :
    HasFDerivAt (w a) (-coords.symm.toContinuousLinearEquiv.toContinuousLinearMap) x :=
  (hasFDerivAt_const (a : ℂ) x).sub coords.symm.toContinuousLinearEquiv.hasFDerivAt |>.congr_fderiv (zero_sub _)

lemma map_contDiff {a : ℝ} (ha : 1 ≤ a) : ContDiffOn ℝ 2 (map a) B2 := by
  intro x hx
  have hw : ContDiffAt ℝ 2 (w a) x :=
    contDiffAt_const.sub coords.symm.toContinuousLinearEquiv.contDiff.contDiffAt
  have hlog := (Complex.contDiffAt_log (n := 2) (w_slit ha hx)).restrict_scalars ℝ
  exact (coords.toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (hw.mul ((hlog.comp x hw).sub contDiffAt_const))).contDiffWithinAt

lemma hasDerivAux {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℂ => t * (Complex.log t - 1)) (Complex.log z) z := by
  have hne := Complex.slitPlane_ne_zero hz
  convert (hasDerivAt_id z).mul ((Complex.hasDerivAt_log hz).sub_const 1) using 1
  all_goals first | rfl | simp [hne]

lemma fderiv_map {a : ℝ} (ha : 1 ≤ a) {x : Plane} (hx : x ∈ B2) :
    fderiv ℝ (map a) x = liftMul (-Complex.log (w a x)) := by
  have h := coords.toContinuousLinearEquiv.hasFDerivAt.comp x
    ((hasDerivAux (w_slit ha hx)).complexToReal_fderiv.comp x (w_hasFDeriv a x))
  have hd : HasFDerivAt (map a) _ x := h
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro y
  simp [liftMul_apply]

lemma conformal {a : ℝ} (ha : 1 ≤ a) : IsWeaklyConformal (map a) := by
  intro x hx
  rw [fderiv_map ha hx]
  simp only [liftMul_apply, coord0, coord1, coords.norm_map, mul_one, norm_mul,
    Complex.norm_I, coords.inner_map_map]
  constructor
  · simp
  · rw [Complex.inner, Complex.mul_re, Complex.mul_re, Complex.mul_im]
    simp
    ring

lemma fderiv2_map_le {a : ℝ} (ha : 1 ≤ a) {x : Plane} (hx : x ∈ B2) :
    ‖fderiv ℝ (fderiv ℝ (map a)) x‖ ≤ ‖w a x‖⁻¹ := by
  have hlog := (Complex.hasDerivAt_log (w_slit ha hx)).complexToReal_fderiv.comp x (w_hasFDeriv a x)
  have h := liftMul.hasFDerivAt.comp x hlog.neg
  have h' : fderiv ℝ (map a) =ᶠ[𝓝 x] (liftMul ∘ fun y => -Complex.log (w a y)) :=
    (show ∀ᶠ y in 𝓝 x, y ∈ B2 from Metric.isOpen_ball.mem_nhds hx).mono
      (fun _ hy => fderiv_map ha hy)
  have hd : HasFDerivAt (liftMul ∘ fun y => -Complex.log (w a y)) _ x := h
  rw [h'.fderiv_eq, hd.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg _) liftMul_opNorm |>.trans ?_
  rw [norm_neg]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have he : ‖coords.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    simp
  simpa [norm_smul, norm_inv] using
    (mul_le_of_le_one_right (inv_nonneg.mpr (norm_nonneg (w a x))) he)

lemma plane_ball_volume (c : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) = ENNReal.ofReal r ^ 2 * volume B2 := by
  rw [Measure.addHaar_ball volume c hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_pow hr]

-- Each doubling of the radius contributes at most four times the area of the unit ball.
lemma shell_bound (c : Plane) {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∫⁻ x in Metric.ball c (2 ^ n * δ),
      ENNReal.ofReal (max δ (dist x c))⁻¹ ^ (2 : ℕ) ∂volume ≤
      (1 + 4 * (n : ℝ≥0∞)) * volume B2 := by
  let g : Plane → ℝ≥0∞ := fun x => ENNReal.ofReal ((max δ (dist x c))⁻¹) ^ (2 : ℕ)
  change (∫⁻ x in Metric.ball c (2 ^ n * δ), g x ∂volume) ≤ _
  have bound {s : Set Plane} {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
      (hs : s ⊆ Metric.ball c R) (hl : ∀ x ∈ s, r ≤ max δ (dist x c)) :
      ∫⁻ x in s, g x ∂volume ≤ ENNReal.ofReal (r⁻¹ * R) ^ 2 * volume B2 := by
    calc
      _ ≤ ∫⁻ _ in s, ENNReal.ofReal (r⁻¹) ^ (2 : ℕ) ∂volume := by
        apply setLIntegral_mono measurable_const
        intro x hx
        exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (inv_anti₀ hr (hl x hx))) _
      _ = _ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (r⁻¹) ^ 2 * volume (Metric.ball c R) := by
        gcongr
      _ = _ := by
        rw [plane_ball_volume c hR, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
          mul_pow, mul_assoc]
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero]
    simpa [inv_mul_cancel₀ hδ.ne'] using bound hδ hδ.le (Subset.rfl) (fun x _ => le_max_left δ (dist x c))
  | succ n ih =>
    let r : ℝ := 2 ^ n * δ
    have hr : 0 < r := by dsimp [r]; positivity
    have he : (2 : ℝ) ^ (n + 1) * δ = 2 * r := by rw [pow_succ]; dsimp [r]; ring
    have hsub : Metric.ball c r ⊆ Metric.ball c (2 * r) :=
      Metric.ball_subset_ball (by linarith)
    have hcut : Metric.ball c r ∪ (Metric.ball c (2 * r) \ Metric.ball c r) =
        Metric.ball c (2 * r) := Set.union_sdiff_cancel hsub
    have hshell : ∫⁻ x in Metric.ball c (2 * r) \ Metric.ball c r, g x ∂volume ≤
        4 * volume B2 := by
      have h := bound hr (by positivity : 0 ≤ 2 * r) Set.sdiff_subset
        (fun x hx => le_max_of_le_right (le_of_not_gt hx.2))
      have harg : r⁻¹ * (2 * r) = 2 := by field_simp
      rw [harg] at h
      norm_num at h ⊢
      exact h
    rw [he, ← hcut, lintegral_union (MeasurableSet.diff (IsOpen.measurableSet Metric.isOpen_ball) (IsOpen.measurableSet Metric.isOpen_ball))
      disjoint_sdiff_right]
    calc
      _ ≤ (1 + 4 * (n : ℝ≥0∞)) * volume B2 + 4 * volume B2 := add_le_add ih hshell
      _ = _ := by rw [← add_mul, Nat.cast_succ, mul_add, mul_one, add_assoc]

lemma w_norm_bounds {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    {x : Plane} (hx : x ∈ B2) : δ ≤ ‖w (1 + δ) x‖ ∧ ‖w (1 + δ) x‖ ≤ 3 := by
  have hh : ‖coords.symm x‖ < 1 := by
    rw [coords.symm.norm_map]
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have ha : ‖((1 + δ : ℝ) : ℂ)‖ = 1 + δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  constructor
  · have h := norm_sub_norm_le (((1 + δ : ℝ) : ℂ)) (coords.symm x)
    rw [ha] at h
    exact le_trans (by linarith) h
  · have h := norm_sub_le (((1 + δ : ℝ) : ℂ)) (coords.symm x)
    rw [ha] at h
    exact h.trans (by linarith)

lemma log_norm_bound {z : ℂ} (hz : 0 < ‖z‖) (hz₃ : ‖z‖ ≤ 3) :
    ‖Complex.log z‖ ≤ 25 * ‖z‖⁻¹ := by
  have h₁ := Real.log_le_sub_one_of_pos hz
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at h₂
  have hh : |Real.log ‖z‖| ≤ 2 + ‖z‖⁻¹ := by
    exact abs_le.mpr ⟨by linarith, by linarith [inv_nonneg.mpr hz.le]⟩
  have h₃ : 1 ≤ 3 * ‖z‖⁻¹ := by
    calc
      1 = ‖z‖ * ‖z‖⁻¹ := (mul_inv_cancel₀ hz.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hz₃ (inv_nonneg.mpr hz.le)
  have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re, Complex.log_im] at h
  linarith [Complex.abs_arg_le_pi z, Real.pi_lt_four]

lemma point_bounds {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) {x : Plane} (hx : x ∈ B2) :
    ‖map (1 + δ) x‖ ≤ 100 * ‖w (1 + δ) x‖⁻¹ ∧
    ‖fderiv ℝ (map (1 + δ)) x‖ ≤ 100 * ‖w (1 + δ) x‖⁻¹ ∧
    ‖fderiv ℝ (fderiv ℝ (map (1 + δ))) x‖ ≤ 100 * ‖w (1 + δ) x‖⁻¹ := by
  let z := w (1 + δ) x
  have ⟨hl, hu⟩ := w_norm_bounds hδ hδ₁ hx
  have hp : 0 < ‖z‖ := hδ.trans_le hl
  have hi := inv_nonneg.mpr hp.le
  have he : 1 ≤ 3 * ‖z‖⁻¹ := by
    calc
      1 = ‖z‖ * ‖z‖⁻¹ := (mul_inv_cancel₀ hp.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hu hi
  have hlog := log_norm_bound hp hu
  have ha : 1 ≤ 1 + δ := by linarith
  refine ⟨?_, ?_, (fderiv2_map_le ha hx).trans (by linarith)⟩
  · change ‖coords (z * (Complex.log z - 1))‖ ≤ _
    rw [coords.norm_map, norm_mul]
    calc
      _ ≤ 3 * (‖Complex.log z‖ + 1) := by
        gcongr
        exact (norm_sub_le _ _).trans_eq (by rw [norm_one])
      _ ≤ _ := by change _ ≤ 100 * ‖z‖⁻¹; linarith
  · rw [fderiv_map ha hx, liftMul_norm, norm_neg]
    change ‖Complex.log z‖ ≤ 100 * ‖z‖⁻¹
    linarith

lemma w_dist (a : ℝ) (x : Plane) : ‖w a x‖ = dist x (coords (a : ℂ)) := by
  rw [← coords.symm.dist_map, coords.symm_apply_apply, dist_eq_norm, w, norm_sub_rev]

noncomputable def gap (n : ℕ) : ℝ := (2 ^ n)⁻¹

lemma gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

lemma gap_le_one (n : ℕ) : gap n ≤ 1 := by
  unfold gap
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma gap_mul (n : ℕ) : 2 ^ (n + 2) * gap n = 4 := by
  unfold gap
  rw [pow_add]
  have h : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

noncomputable def V : ℝ≥0∞ := volume B2

lemma V_ne_top : V ≠ ⊤ := measure_ball_lt_top.ne

noncomputable def M : ℝ≥0∞ := max 1 (200000 * V)

lemma M_ge_one : 1 ≤ M := le_max_left _ _

lemma M_ne_top : M ≠ ⊤ := by
  unfold M
  exact (max_lt (by simp) (ENNReal.mul_lt_top (by norm_num) V_ne_top.lt_top)).ne

lemma upperIntegral {E : Type*} [SeminormedAddCommGroup E] {f : Plane → E}
    {p : ℝ} (hp : 0 < p) (hp₂ : p ≤ 2) {n : ℕ} (hn : 1 ≤ n)
    (hf : ∀ x ∈ B2, ‖f x‖ ≤ 100 * ‖w (1 + gap n) x‖⁻¹) :
    ∫⁻ x in B2, ‖f x‖ₑ ^ p ∂volume ≤ M * (n : ℝ≥0∞) := by
  let c := coords ((1 + gap n : ℝ) : ℂ)
  let g : Plane → ℝ≥0∞ :=
    fun x => ENNReal.ofReal ((max (gap n) (dist x c))⁻¹) ^ (2 : ℕ)
  have hg : Measurable g :=
    ((continuous_const.max (continuous_id.dist continuous_const)).measurable.inv.ennreal_ofReal).pow_const _
  have hB : MeasurableSet B2 := Metric.isOpen_ball.measurableSet
  have hgb : ∫⁻ x in B2, g x ∂volume ≤ (1 + 4 * ((n + 2 : ℕ) : ℝ≥0∞)) * V := by
    refine (lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl).trans
      (shell_bound c (gap_pos n) (n+2))
    intro x hx
    rw [gap_mul, Metric.mem_ball, ← w_dist]
    exact (w_norm_bounds (gap_pos n) (gap_le_one n) hx).2.trans_lt (by norm_num)
  calc
    _ ≤ ∫⁻ x in B2, (1 + 10000 * g x) ∂volume := by
      apply setLIntegral_mono' hB
      intro x hx
      have hl := (w_norm_bounds (gap_pos n) (gap_le_one n) hx).1
      have hgen : ‖f x‖ₑ ^ p ≤ 1 + ‖f x‖ₑ ^ (2 : ℕ) := by
        by_cases ht : ‖f x‖ₑ ≤ 1
        · exact (ENNReal.rpow_le_rpow ht hp.le).trans (by simp)
        · have hh := ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge ht) hp₂
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] at hh
          exact hh.trans (le_add_left le_rfl)
      refine hgen.trans (add_le_add_right ?_ _)
      have hfn := ENNReal.ofReal_le_ofReal (hf x hx)
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100)] at hfn
      unfold g
      rw [← w_dist, max_eq_right hl]
      rw [← ofReal_norm]
      calc
        _ ≤ (ENNReal.ofReal 100 * ENNReal.ofReal (‖w (1 + gap n) x‖⁻¹)) ^ (2 : ℕ) :=
          pow_le_pow_left' hfn _
        _ = _ := by rw [mul_pow]; norm_num
    _ = V + 10000 * (∫⁻ x in B2, g x ∂volume) := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hg,
          Measure.restrict_apply_univ, one_mul, V]
    _ ≤ V + 10000 * ((1 + 4 * ((n + 2 : ℕ) : ℝ≥0∞)) * V) :=
      add_le_add_right (by gcongr) _
    _ ≤ 200000 * V * (n : ℝ≥0∞) := by
      have hn' : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
      have hnum : 90001 + 40000 * (n : ℝ≥0∞) ≤ 200000 * (n : ℝ≥0∞) := by
        calc
          _ ≤ 90001 * (n : ℝ≥0∞) + 40000 * (n : ℝ≥0∞) := by
            exact add_le_add_left (by simpa using
              (mul_le_mul_of_nonneg_left hn' (by positivity : (0 : ℝ≥0∞) ≤ 90001))) _
          _ = 130001 * (n : ℝ≥0∞) := by ring
          _ ≤ _ := by gcongr; norm_num
      calc
        _ = (90001 + 40000 * (n : ℝ≥0∞)) * V := by push_cast; ring
        _ ≤ (200000 * (n : ℝ≥0∞)) * V := by gcongr
        _ = _ := by ring
    _ ≤ _ := by
      gcongr
      exact le_max_right _ _

-- Use n = m⁴ and p ≥ 4/3 so the three norms grow at most cubically in m.
lemma upperLp {E : Type*} [SeminormedAddCommGroup E] {f : Plane → E}
    {p : ℝ} (hp : 4 / 3 ≤ p) (hp₂ : p ≤ 2) {m : ℕ} (hm : 1 ≤ m)
    (hf : ∀ x ∈ B2, ‖f x‖ ≤ 100 * ‖w (1 + gap (m ^ 4)) x‖⁻¹) :
    eLpNorm f (ENNReal.ofReal p) (volume.restrict B2) ≤ (M * (m : ℝ≥0∞)) ^ (3 : ℕ) := by
  have hp' : 0 < p := by linarith
  have he : 1 / p ≤ 3 / 4 := by rw [div_le_iff₀ hp']; linarith
  have hm' : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hm
  have hb : 1 ≤ M * (m : ℝ≥0∞) := by calc
      (1 : ℝ≥0∞) = 1 * 1 := by simp
      _ ≤ _ := by gcongr; exact M_ge_one
  have hi := upperIntegral hp' hp₂ (one_le_pow₀ hm) hf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le]
  calc
    _ ≤ ((M * (m : ℝ≥0∞)) ^ (4 : ℕ)) ^ (1 / p) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      apply hi.trans
      push_cast
      rw [mul_pow]
      gcongr
      calc
        M = M * 1 := (mul_one _).symm
        _ ≤ M * M ^ (3 : ℕ) := by gcongr; exact one_le_pow₀ M_ge_one
        _ = _ := by rw [← pow_succ']
    _ ≤ ((M * (m : ℝ≥0∞)) ^ (4 : ℕ)) ^ (3 / 4 : ℝ) :=
      ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ hb) he
    _ = _ := by
      rw [← ENNReal.rpow_natCast _ 4, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast _ 3]
      norm_num

lemma w2p_upper {p : ℝ} (hp : 4 / 3 ≤ p) (hp₂ : p ≤ 2) {m : ℕ} (hm : 1 ≤ m) :
    w2pNorm (map (1 + gap (m ^ 4))) p ≤ 3 * (M * (m : ℝ≥0∞)) ^ (3 : ℕ) := by
  unfold w2pNorm
  let K := (M * (m : ℝ≥0∞)) ^ (3 : ℕ)
  let h := fun x (hx : x ∈ B2) => point_bounds (gap_pos (m ^ 4)) (gap_le_one (m ^ 4)) hx
  calc
    _ ≤ K + K + K :=
      add_le_add (add_le_add (upperLp hp hp₂ hm (fun x hx => (h x hx).1))
        (upperLp hp hp₂ hm (fun x hx => (h x hx).2.1)))
        (upperLp hp hp₂ hm (fun x hx => (h x hx).2.2))
    _ = _ := by change K + K + K = 3 * K; ring

lemma mass_rpow_lower {v : ℝ≥0∞} (hv : v ≠ 0) (hvt : v ≠ ⊤) :
    ∃ Q : ℝ, ∀ q ≥ Q, 0 < q → ENNReal.ofReal (1 / 2) ≤ v ^ (1 / q : ℝ) := by
  have hv' : 0 < v.toReal := ENNReal.toReal_pos hv hvt
  have hc : ContinuousAt (fun t : ℝ => v.toReal ^ t) 0 :=
    Real.continuousAt_const_rpow hv'.ne'
  have ht : Tendsto (fun q : ℝ => v.toReal ^ (1 / q : ℝ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero, one_div] using
      hc.tendsto.comp tendsto_inv_atTop_zero
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (ht (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  refine ⟨Q, fun q hq hqp => ?_⟩
  have h := ENNReal.ofReal_le_ofReal (le_of_lt (hQ q hq))
  rw [← ENNReal.ofReal_rpow_of_nonneg hv'.le (by positivity : 0 ≤ 1 / q),
    ENNReal.ofReal_toReal hvt] at h
  exact h

-- For fixed n, choose the output exponent large enough to detect a large gradient near the boundary.
lemma large_gradient {n : ℕ} (hn : 2 ≤ n) :
    ∃ Q : ℝ, ∀ q ≥ Q, 0 < q →
      ENNReal.ofReal (((n : ℝ) - 1) * Real.log 2 / 4) ≤
        eLpNorm (fderiv ℝ (map (1 + gap n))) (ENNReal.ofReal q) (volume.restrict B2) := by
  let a : ℝ := 1 + gap n
  let T : ℝ := ((n : ℝ) - 1) * Real.log 2 / 2
  let x : Plane := coords ((1 - gap n : ℝ) : ℂ)
  have ha : 1 ≤ a := le_add_of_nonneg_right (gap_pos n).le
  have hx : x ∈ B2 := by
    change dist x 0 < 1
    rw [dist_zero_right]
    change ‖coords ((1 - gap n : ℝ) : ℂ)‖ < 1
    rw [coords.norm_map, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (gap_le_one n))]
    linarith [gap_pos n]
  have hw : w a x = ((2 * gap n : ℝ) : ℂ) := by
    dsimp [w, a, x]
    rw [coords.symm_apply_apply, ← Complex.ofReal_sub]
    congr 1
    ring
  have hl : Real.log (2 * gap n) = -(((n : ℝ) - 1) * Real.log 2) := by
    rw [Real.log_mul (by norm_num) (gap_pos n).ne', gap, Real.log_inv, Real.log_pow]
    ring
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnpos : 0 < (n : ℝ) - 1 := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hval : T < ‖Complex.log (w a x)‖ := by
    have h := Complex.abs_re_le_norm (Complex.log (w a x))
    rw [Complex.log_re, hw, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) (gap_pos n)), hl, abs_neg,
      abs_of_pos (mul_pos hnpos hlog), ← hw] at h
    have he : ((n : ℝ) - 1) * Real.log 2 = 2 * T := by dsimp [T]; ring
    linarith
  have hwc : ContinuousAt (w a) x := (w_hasFDeriv a x).continuousAt
  have hc : ContinuousAt (fun y => ‖Complex.log (w a y)‖) x :=
    (((Complex.hasDerivAt_log (w_slit ha hx)).continuousAt.comp hwc)).norm
  have hN : B2 ∩ {y : Plane | T < ‖Complex.log (w a y)‖} ∈ 𝓝 x :=
    inter_mem (Metric.isOpen_ball.mem_nhds hx) (hc.tendsto (Ioi_mem_nhds hval))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.1 hN
  let S : Set Plane := Metric.ball x r
  have hSB : S ⊆ B2 := fun y hy => (hs hy).1
  have hμ : volume S ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hμt : volume S ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨Q, hQ⟩ := mass_rpow_lower hμ hμt
  refine ⟨Q, fun q hq hq' => ?_⟩
  have hcast : ENNReal.ofReal (T / 2) = ENNReal.ofReal T * ENNReal.ofReal (1 / 2) := by
    rw [show T / 2 = T * (1 / 2) by ring, ENNReal.ofReal_mul hT.le]
  rw [show ((n : ℝ) - 1) * Real.log 2 / 4 = T / 2 by dsimp [T]; ring]
  rw [hcast, eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq').ne'
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq'.le]
  have hcomp : ENNReal.ofReal T ^ q * volume S ≤
      ∫⁻ y in B2, ‖fderiv ℝ (map a) y‖ₑ ^ q ∂volume := by
    rw [← setLIntegral_const]
    apply le_trans _ (lintegral_mono' (Measure.restrict_mono hSB le_rfl) le_rfl)
    apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
    intro y hy
    have hty := (hs hy).2
    apply ENNReal.rpow_le_rpow _ hq'.le
    rw [← ofReal_norm, fderiv_map ha (hSB hy), liftMul_norm, norm_neg]
    exact ENNReal.ofReal_le_ofReal (le_of_lt hty)
  calc
    _ ≤ ENNReal.ofReal T * (volume S) ^ (1 / q : ℝ) := by gcongr; exact hQ q hq hq'
    _ = (ENNReal.ofReal T ^ q * volume S) ^ (1 / q : ℝ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show q * (1 / q) = 1 by field_simp, ENNReal.rpow_one]
    _ ≤ _ := ENNReal.rpow_le_rpow hcomp (by positivity)

end Mo395932

open Mo395932 OMA.S_mo_395932 MeasureTheory Set
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395932.main) := by
  intro H
  obtain ⟨p₀, hp₀, C, hC⟩ := H 2 le_rfl
  let A : ℝ := max 0 C * (3 * M.toReal ^ 3)
  let L : ℝ := Real.log 2 / 8
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (A / L))
  have hm₂ : (2 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm₁ : (1 : ℕ) ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hmA : A < (m : ℝ) * L :=
    (div_lt_iff₀ hL).mp ((le_max_right _ _).trans_lt hm)
  let n : ℕ := m ^ 4
  have hn₂ : 2 ≤ n := by
    have h : (2 : ℝ) ≤ (m : ℝ) ^ 4 := by
      calc
        (2 : ℝ) ≤ 2 ^ (4 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hm₂.le _
    exact_mod_cast h
  obtain ⟨Q, hQ⟩ := large_gradient hn₂
  let q := max Q (max 4 (4 / (2 - p₀)))
  have hq₄ : 4 ≤ q := (le_max_left _ _).trans (le_max_right _ _)
  have hq : 0 < q := by linarith
  have hq' : 4 / (2 - p₀) ≤ q := (le_max_right _ _).trans (le_max_right _ _)
  let p := 2 * q / (q + 2)
  have hd : 0 < q + 2 := by linarith
  have hp₄ : 4 / 3 ≤ p := by dsimp [p]; rw [le_div_iff₀ hd]; linarith
  have hp₂ : p < 2 := by dsimp [p]; rw [div_lt_iff₀ hd]; linarith
  have hp₀' : p₀ < p := by
    have h := (div_le_iff₀ (sub_pos.mpr hp₀)).mp hq'
    dsimp [p]
    rw [lt_div_iff₀ hd]
    nlinarith
  have hpq : 2 * p / (2 - p) = q := by
    have he : 2 * p = q * (2 - p) := by dsimp [p]; field_simp; ring
    exact (div_eq_iff (sub_ne_zero.mpr hp₂.ne')).mpr he
  let a : ℝ := 1 + gap n
  have ha : 1 ≤ a := le_add_of_nonneg_right (gap_pos n).le
  have hupper : w2pNorm (map a) p ≤ 3 * (M * (m : ℝ≥0∞)) ^ (3 : ℕ) :=
    w2p_upper hp₄ hp₂.le hm₁
  have hfinite : 3 * (M * (m : ℝ≥0∞)) ^ (3 : ℕ) < ⊤ := by
    apply ENNReal.mul_lt_top (by norm_num)
    apply ENNReal.pow_lt_top
    exact ENNReal.mul_lt_top M_ne_top.lt_top (by simp)
  have hins := hC p ⟨max_lt (by linarith) hp₀', hp₂⟩ (map a) (map_contDiff ha)
    (hupper.trans_lt hfinite) (conformal ha)
  rw [hpq] at hins
  have hlow := hQ q (le_max_left _ _) hq
  have hh : ENNReal.ofReal (((n : ℝ) - 1) * Real.log 2 / 4) ≤
      ENNReal.ofReal C * (3 * (M * (m : ℝ≥0∞)) ^ (3 : ℕ)) :=
    (hlow.trans hins).trans (by gcongr)
  have hh' := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite).ne hh
  have hn₂' : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
  have hnonneg : 0 ≤ ((n : ℝ) - 1) * Real.log 2 / 4 :=
    div_nonneg (mul_nonneg (by linarith) hlog.le) (by norm_num)
  have hcval : (ENNReal.ofReal C).toReal = max 0 C := by
    by_cases hc : 0 ≤ C
    · rw [ENNReal.toReal_ofReal hc, max_eq_right hc]
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hc), ENNReal.toReal_zero,
        max_eq_left (le_of_not_ge hc)]
  rw [ENNReal.toReal_ofReal hnonneg, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_mul] at hh'
  have hreal : ((n : ℝ) - 1) * Real.log 2 / 4 ≤ A * (m : ℝ) ^ 3 := by
    simpa [A, hcval, mul_pow, mul_assoc] using hh'
  have hsmall : A * (m : ℝ) ^ 3 < (n : ℝ) * L := by
    calc
      _ < ((m : ℝ) * L) * (m : ℝ) ^ 3 :=
        mul_lt_mul_of_pos_right hmA (by positivity)
      _ = _ := by dsimp [n]; push_cast; ring
  have hlarge : (n : ℝ) * L ≤ ((n : ℝ) - 1) * Real.log 2 / 4 := by
    dsimp [L]
    nlinarith
  exact (hsmall.trans_le hlarge).not_ge hreal
