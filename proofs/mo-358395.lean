import OMAStatements.S_mo_358395

namespace OMA.P358395

open OMA.S_mo_358395
open scoped Matrix

/-! ### Part 1: Analyticity and tail bounds for `Real.arctan` -/

private lemma arctan_eq_log_im (x : ℝ) :
    Real.arctan x = (Complex.log (1 + Complex.I * (x : ℂ))).im := by
  have hre : (0 : ℝ) < (1 + Complex.I * (x : ℂ)).re := by simp
  have hne : (1 + Complex.I * (x : ℂ)) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  have habs : |Complex.arg (1 + Complex.I * (x : ℂ))| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have htan : Real.tan (Complex.arg (1 + Complex.I * (x : ℂ))) = x := by
    rw [Complex.tan_arg]
    simp
  rw [Complex.log_im, ← Real.arctan_tan (abs_lt.mp habs).1 (abs_lt.mp habs).2, htan]

private lemma analyticAt_arctan (x : ℝ) : AnalyticAt ℝ Real.arctan x := by
  have hfun : Real.arctan = fun t : ℝ => (Complex.log (1 + Complex.I * (t : ℂ))).im :=
    funext arctan_eq_log_im
  rw [hfun]
  refine AnalyticAt.im_ofReal (f := fun z : ℂ => Complex.log (1 + Complex.I * z)) ?_
  have hlin : AnalyticAt ℂ (fun z : ℂ => 1 + Complex.I * z) (x : ℂ) :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  refine hlin.clog ?_
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))

private lemma arctan_le_self_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.arctan t ≤ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hcont : ContinuousOn Real.arctan (Set.Icc 0 t) :=
      Real.continuous_arctan.continuousOn
    have hderiv : ∀ c ∈ Set.Ioo 0 t,
        HasDerivAt Real.arctan (1 / (1 + c ^ 2)) c := fun c _ => Real.hasDerivAt_arctan c
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan _ ht_pos hcont hderiv
    rw [Real.arctan_zero, sub_zero, sub_zero] at hc
    have hle : 1 / (1 + c ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by nlinarith) (by positivity)
    rw [hc] at hle
    exact (div_le_one ht_pos).mp hle

private lemma abs_arctan_div_pi_sub_half_of_pos {u : ℝ} (hu : 0 < u) :
    |Real.arctan u / Real.pi - 1 / 2| ≤ 1 / (u * Real.pi) := by
  have hinv := Real.arctan_inv_of_pos hu
  have hsub : Real.arctan u / Real.pi - 1 / 2 = -(Real.arctan u⁻¹ / Real.pi) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show Real.arctan u = Real.pi / 2 - Real.arctan u⁻¹ by linarith]
    field_simp
    ring
  rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (Real.arctan_nonneg.mpr (inv_nonneg.mpr hu.le))
    Real.pi_pos.le)]
  have hle := arctan_le_self_of_nonneg (inv_nonneg.mpr hu.le)
  calc Real.arctan u⁻¹ / Real.pi ≤ u⁻¹ / Real.pi := div_le_div_of_nonneg_right hle Real.pi_pos.le
    _ = 1 / (u * Real.pi) := by ring

private lemma abs_arctan_div_pi_sub {u : ℝ} (hu : u ≠ 0) :
    |Real.arctan u / Real.pi - (if 0 < u then (1 / 2 : ℝ) else -1 / 2)| ≤ 1 / (|u| * Real.pi) := by
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · rw [if_neg (not_lt.mpr hneg.le), abs_of_neg hneg]
    have h := abs_arctan_div_pi_sub_half_of_pos (neg_pos.mpr hneg)
    have h_eq : Real.arctan u / Real.pi - (-1 / 2) = -(Real.arctan (-u) / Real.pi - 1 / 2) := by
      rw [← neg_neg u, Real.arctan_neg]; ring
    rw [h_eq, abs_neg]
    exact h
  · rw [if_pos hpos, abs_of_pos hpos]
    exact abs_arctan_div_pi_sub_half_of_pos hpos

/-! ### Part 2: Elementary `arctan` kernel and derivatives -/

private noncomputable def basis (c k x : ℝ) : ℝ :=
  1 / (1 + k ^ 2 * (x - c) ^ 2) ^ 2

private noncomputable def phi (p c k x : ℝ) : ℝ :=
  ((p - c) * (x - c) + 1 / k ^ 2) * Real.arctan (k * (x - c)) / (2 * k)

private noncomputable def phiD (p c k x : ℝ) : ℝ :=
  (p - c) * Real.arctan (k * (x - c)) / (2 * k) +
    ((p - c) * (x - c) + 1 / k ^ 2) / (2 * (1 + k ^ 2 * (x - c) ^ 2))

private noncomputable def phi0 (p c k x : ℝ) : ℝ :=
  phi p c k x - phi p c k 0 - phiD p c k 0 * x

private noncomputable def phi0D (p c k x : ℝ) : ℝ :=
  phiD p c k x - phiD p c k 0

private lemma basis_pos (c k x : ℝ) : 0 < basis c k x := by
  unfold basis
  positivity

private lemma hasDerivAt_phi (p c k x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (phi p c k) (phiD p c k x) x := by
  unfold phi phiD
  have hden : 1 + k ^ 2 * (x - c) ^ 2 ≠ 0 := by positivity
  have hlin : HasDerivAt (fun t : ℝ => (p - c) * (t - c) + 1 / k ^ 2) (p - c) x := by
    have := ((hasDerivAt_id x).sub_const c).const_mul (p - c)
    simpa using this.add_const (1 / k ^ 2)
  have harg : HasDerivAt (fun t : ℝ => k * (t - c)) k x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul k
  have harctan : HasDerivAt (fun t : ℝ => Real.arctan (k * (t - c)))
      (1 / (1 + (k * (x - c)) ^ 2) * k) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_arctan (k * (x - c))).comp x harg
  have hprod := (hlin.mul harctan).div_const (2 * k)
  refine hprod.congr_deriv ?_
  field_simp

private lemma hasDerivAt_phi0 (p c k x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (phi0 p c k) (phi0D p c k x) x := by
  unfold phi0 phi0D
  have h1 := (hasDerivAt_phi p c k x hk).sub_const (phi p c k 0)
  have h2 := h1.fun_sub ((hasDerivAt_id x).const_mul (phiD p c k 0))
  simpa using h2

private lemma hasDerivAt_phiD (p c k x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (phiD p c k) ((p - x) * basis c k x) x := by
  unfold phiD basis
  have hden : 1 + k ^ 2 * (x - c) ^ 2 ≠ 0 := by positivity
  have hden2 : 2 * (1 + k ^ 2 * (x - c) ^ 2) ≠ 0 := by positivity
  have harg : HasDerivAt (fun t : ℝ => k * (t - c)) k x := by
    simpa using ((hasDerivAt_id x).sub_const c).const_mul k
  have hterm1 : HasDerivAt (fun t : ℝ => (p - c) * Real.arctan (k * (t - c)) / (2 * k))
      ((p - c) * (1 / (1 + (k * (x - c)) ^ 2) * k) / (2 * k)) x :=
    (((Real.hasDerivAt_arctan (k * (x - c))).comp x harg).const_mul (p - c)).div_const (2 * k)
  have hnum : HasDerivAt (fun t : ℝ => (p - c) * (t - c) + 1 / k ^ 2) (p - c) x := by
    simpa using (((hasDerivAt_id x).sub_const c).const_mul (p - c)).add_const (1 / k ^ 2)
  have hd_inner : HasDerivAt (fun t : ℝ => 2 * (1 + k ^ 2 * (t - c) ^ 2))
      (2 * (k ^ 2 * (2 * (x - c)))) x := by
    have hsq : HasDerivAt (fun t : ℝ => (t - c) ^ 2) (2 * (x - c) ^ 1 * 1) x :=
      ((hasDerivAt_id x).sub_const c).pow 2
    have := (((hsq.const_mul (k ^ 2)).const_add 1).const_mul 2)
    simpa [mul_assoc] using this
  have hterm2 := hnum.div hd_inner hden2
  refine (hterm1.add hterm2).congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_phi0D (p c k x : ℝ) (hk : k ≠ 0) :
    HasDerivAt (phi0D p c k) ((p - x) * basis c k x) x := by
  unfold phi0D
  simpa using (hasDerivAt_phiD p c k x hk).sub_const (phiD p c k 0)

private lemma analyticAt_phi0 (p c k x : ℝ) : AnalyticAt ℝ (phi0 p c k) x := by
  unfold phi0 phi
  have hlin : AnalyticAt ℝ (fun t : ℝ => (p - c) * (t - c) + 1 / k ^ 2) x :=
    ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).add analyticAt_const)
  have harg : AnalyticAt ℝ (fun t : ℝ => k * (t - c)) x :=
    analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have harc : AnalyticAt ℝ (fun t : ℝ => Real.arctan (k * (t - c))) x :=
    AnalyticAt.comp (g := Real.arctan) (analyticAt_arctan (k * (x - c))) harg
  have h1 : AnalyticAt ℝ (fun t : ℝ =>
      ((p - c) * (t - c) + 1 / k ^ 2) * Real.arctan (k * (t - c)) / (2 * k)) x :=
    (hlin.mul harc).div_const
  exact (h1.sub analyticAt_const).fun_sub (analyticAt_const.mul analyticAt_id)

/-! ### Part 3: Explicit 5-parameter choices, centers, and limit matrix -/

private noncomputable def c1 (p : ℝ) : ℝ := p / 2

private noncomputable def c2 (p a0 a1 : ℝ) : ℝ := p + (1 - p) * a1 / (2 * (a0 + a1))

private noncomputable def c3 (p a0 a1 : ℝ) : ℝ := (p + 1) / 2 + (1 - p) * a1 / (2 * (a0 + a1))

private def vec5 (x0 x1 x2 x3 x4 : ℝ) : Fin 5 → ℝ :=
  fun i => match i with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4

private noncomputable def center (p a0 a1 : ℝ) : Fin 5 → ℝ :=
  vec5 0 (c1 p) (c2 p a0 a1) (c3 p a0 a1) 1

private noncomputable def dGap (p a0 a1 : ℝ) : ℝ :=
  min (p / 2) (min (c2 p a0 a1 - p) (1 - c3 p a0 a1))

private noncomputable def yMin (p a0 a1 b0 b1 : ℝ) : ℝ :=
  min (b0 / p) (min (4 * a0 / p) (min a0 (min a1 (b1 / (1 - p)))))

private noncomputable def yMax (p a0 a1 b0 b1 : ℝ) : ℝ :=
  max (b0 / p) (max (4 * a0 / p) (max a0 (max a1 (b1 / (1 - p)))))

private noncomputable def epsTol (p a0 a1 b0 b1 : ℝ) : ℝ :=
  min (1 / 1000) (yMin p a0 a1 b0 b1 / (20 * yMax p a0 a1 b0 b1))

private noncomputable def bBound (p : ℝ) : ℝ :=
  8 / (p ^ 2 * (1 - p))

private noncomputable def kParam (p a0 a1 b0 b1 : ℝ) : ℝ :=
  max 1 (30 * bBound p / ((dGap p a0 a1) ^ 5 * epsTol p a0 a1 b0 b1))

private noncomputable def colScale (p a0 a1 k : ℝ) : Fin 5 → ℝ :=
  vec5 1 (2 * k / Real.pi) (2 * k / (Real.pi * (c2 p a0 a1 - p)))
    (2 * k / (Real.pi * (c3 p a0 a1 - p))) 1

private noncomputable def rhsVec (p a0 a1 b0 b1 : ℝ) : Fin 5 → ℝ :=
  vec5 (b0 / p) (a0 * p) (a0 - a1) a0 (b1 / (1 - p))

private noncomputable def yStar (p a0 a1 b0 b1 : ℝ) : Fin 5 → ℝ :=
  vec5 (b0 / p) (4 * a0 / p) a0 a1 (b1 / (1 - p))

private noncomputable def matA (p a0 a1 k : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j =>
    let s := colScale p a0 a1 k j
    let c := center p a0 a1 j
    match i with
    | 0 => s * basis c k 0
    | 1 => s * phi0 p c k p
    | 2 => s * phi0D p c k 1
    | 3 => s * phi0 p c k 1
    | 4 => s * basis c k 1

private noncomputable def matA0 (p a0 a1 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i => match i with
    | 0 => vec5 1 0 0 0 0
    | 1 => vec5 0 ((p / 2) ^ 2) 0 0 0
    | 2 => vec5 0 (p / 2) (-1) (-1) 0
    | 3 => vec5 0 ((1 - p / 2) * (p / 2)) (-(1 - c2 p a0 a1)) (-(1 - c3 p a0 a1)) 0
    | 4 => vec5 0 0 0 0 1

private noncomputable def matB0 (p a0 a1 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let delta := c3 p a0 a1 - c2 p a0 a1
  let cc2 := c2 p a0 a1
  let cc3 := c3 p a0 a1
  Matrix.of fun i => match i with
    | 0 => vec5 1 0 0 0 0
    | 1 => vec5 0 (4 / p ^ 2) 0 0 0
    | 2 => vec5 0 ((4 / p ^ 2) * ((1 - p / 2) * (p / 2) - (p / 2) * (1 - cc3)) / delta)
        ((1 - cc3) / delta) (-1 / delta) 0
    | 3 => vec5 0 ((4 / p ^ 2) * ((p / 2) * (1 - cc2) - (1 - p / 2) * (p / 2)) / delta)
        (-(1 - cc2) / delta) (1 / delta) 0
    | 4 => vec5 0 0 0 0 1

private noncomputable def matM (p a0 a1 b0 b1 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  matB0 p a0 a1 * matA p a0 a1 (kParam p a0 a1 b0 b1)

private noncomputable def xSol (p a0 a1 b0 b1 : ℝ) : Fin 5 → ℝ :=
  (matM p a0 a1 b0 b1).det⁻¹ •
    ((matM p a0 a1 b0 b1).adjugate *ᵥ (matB0 p a0 a1 *ᵥ rhsVec p a0 a1 b0 b1))

private noncomputable def weights (p a0 a1 b0 b1 : ℝ) (j : Fin 5) : ℝ :=
  colScale p a0 a1 (kParam p a0 a1 b0 b1) j * xSol p a0 a1 b0 b1 j

private noncomputable def fFam (p a0 a1 b0 b1 x : ℝ) : ℝ :=
  -a0 * x + ∑ j : Fin 5,
    weights p a0 a1 b0 b1 j * phi0 p (center p a0 a1 j) (kParam p a0 a1 b0 b1) x

/-! ### Part 4: Positivity and exact algebra for `matA0`, `matB0`, and `dGap` -/

private lemma c2_gt_p {p a0 a1 : ℝ} (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    p < c2 p a0 a1 := by
  unfold c2
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hpos : 0 < (1 - p) * a1 / (2 * (a0 + a1)) := by positivity
  linarith

private lemma c3_sub_c2 {p a0 a1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) :
    c3 p a0 a1 - c2 p a0 a1 = (1 - p) / 2 := by
  unfold c2 c3
  have hsum : a0 + a1 ≠ 0 := by linarith
  field_simp
  ring

private lemma c3_lt_one {p a0 a1 : ℝ} (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    c3 p a0 a1 < 1 := by
  unfold c3
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hsum : 0 < 2 * (a0 + a1) := by linarith
  exact sub_pos.mp (by
    have : 1 - ((p + 1) / 2 + (1 - p) * a1 / (2 * (a0 + a1))) =
        (1 - p) * a0 / (2 * (a0 + a1)) := by
      field_simp; ring
    rw [this]; positivity)

private lemma one_sub_c3 {p a0 a1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) :
    1 - c3 p a0 a1 = (1 - p) * a0 / (2 * (a0 + a1)) := by
  unfold c3
  have hsum : a0 + a1 ≠ 0 := by linarith
  field_simp
  ring

private lemma c3_sub_p {p a0 a1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1) :
    c3 p a0 a1 - p = (1 - p) * (a0 + 2 * a1) / (2 * (a0 + a1)) := by
  unfold c3
  have hsum : a0 + a1 ≠ 0 := by linarith
  field_simp
  ring

private lemma dGap_pos {p a0 a1 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    0 < dGap p a0 a1 := by
  unfold dGap
  have h1 : 0 < p / 2 := by linarith
  have h2 : 0 < c2 p a0 a1 - p := sub_pos.mpr (c2_gt_p hp1 ha0 ha1)
  have h3 : 0 < 1 - c3 p a0 a1 := sub_pos.mpr (c3_lt_one hp1 ha0 ha1)
  exact lt_min h1 (lt_min h2 h3)

private lemma dGap_le_half {p a0 a1 : ℝ} (hp1 : p < 1) : dGap p a0 a1 ≤ 1 / 2 := by
  unfold dGap
  exact (min_le_left _ _).trans (by linarith)

private lemma yMin_pos {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    0 < yMin p a0 a1 b0 b1 := by
  unfold yMin
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min ha0 (lt_min ha1 (by positivity))))

private lemma yMin_le_yMax (p a0 a1 b0 b1 : ℝ) :
    yMin p a0 a1 b0 b1 ≤ yMax p a0 a1 b0 b1 := by
  unfold yMin yMax
  exact (min_le_left _ _).trans (le_max_left _ _)

private lemma epsTol_pos {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    0 < epsTol p a0 a1 b0 b1 := by
  unfold epsTol
  have hym : 0 < yMin p a0 a1 b0 b1 := yMin_pos hp0 hp1 ha0 ha1 hb0 hb1
  have hyM : 0 < yMax p a0 a1 b0 b1 := lt_of_lt_of_le hym (yMin_le_yMax p a0 a1 b0 b1)
  exact lt_min (by norm_num) (by positivity)

private lemma bBound_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < bBound p := by
  unfold bBound
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  positivity

private lemma kParam_ge_one (p a0 a1 b0 b1 : ℝ) : 1 ≤ kParam p a0 a1 b0 b1 :=
  le_max_left _ _

private lemma matB0_mul_matA0 {p a0 a1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    matB0 p a0 a1 * matA0 p a0 a1 = 1 := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hsum_ne : a0 + a1 ≠ 0 := (add_pos ha0 ha1).ne'
  have hdelta_ne : c3 p a0 a1 - c2 p a0 a1 ≠ 0 := by
    rw [c3_sub_c2 (p := p) ha0 ha1]; exact div_ne_zero h1p_ne two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_five]
     dsimp [matB0, matA0, vec5]
     simp only [Matrix.one_apply]
     norm_num
     try (field_simp; ring))

private lemma matA0_mul_matB0 {p a0 a1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    matA0 p a0 a1 * matB0 p a0 a1 = 1 := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hsum_ne : a0 + a1 ≠ 0 := (add_pos ha0 ha1).ne'
  have hdelta_ne : c3 p a0 a1 - c2 p a0 a1 ≠ 0 := by
    rw [c3_sub_c2 (p := p) ha0 ha1]; exact div_ne_zero h1p_ne two_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_five]
     dsimp [matB0, matA0, vec5]
     simp only [Matrix.one_apply]
     norm_num
     try (field_simp; ring))

private lemma matB0_mulVec_rhsVec {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) :
    matB0 p a0 a1 *ᵥ rhsVec p a0 a1 b0 b1 = yStar p a0 a1 b0 b1 := by
  have hp_ne : p ≠ 0 := hp0.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have hsum_ne : a0 + a1 ≠ 0 := (add_pos ha0 ha1).ne'
  have hdelta : c3 p a0 a1 - c2 p a0 a1 = (1 - p) / 2 := c3_sub_c2 (p := p) ha0 ha1
  ext i
  fin_cases i <;>
    (rw [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
     dsimp [matB0, rhsVec, yStar, vec5]
     try rw [hdelta]
     try unfold c2
     try unfold c3
     try (field_simp; ring))

private lemma abs_matB0_le {p a0 a1 : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (i j : Fin 5) : |matB0 p a0 a1 i j| ≤ bBound p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hbB : 0 < bBound p := bBound_pos hp0 hp1
  have hdelta : c3 p a0 a1 - c2 p a0 a1 = (1 - p) / 2 := c3_sub_c2 (p := p) ha0 ha1
  have hcc2_0 : 0 < c2 p a0 a1 := lt_trans hp0 (c2_gt_p hp1 ha0 ha1)
  have hcc2_1 : c2 p a0 a1 < 1 := by
    have := c3_lt_one hp1 ha0 ha1
    linarith [c3_sub_c2 (p := p) ha0 ha1, h1p]
  have hcc3_0 : 0 < c3 p a0 a1 := by
    have := hcc2_0
    linarith [c3_sub_c2 (p := p) ha0 ha1, h1p]
  have hcc3_1 : c3 p a0 a1 < 1 := c3_lt_one hp1 ha0 ha1
  have hp2_le1 : p ^ 2 ≤ 1 := by nlinarith
  have h1_le : 1 ≤ bBound p := by
    unfold bBound
    have hp2 : p ^ 2 * (1 - p) ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h4_le : 4 / p ^ 2 ≤ bBound p := by
    unfold bBound
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2_le : 2 / (1 - p) ≤ bBound p := by
    unfold bBound
    rw [div_le_div_iff₀ h1p (by positivity)]
    nlinarith
  have hd_pos : 0 < (1 - p) / 2 := by positivity
  fin_cases i <;> fin_cases j <;> dsimp [matB0, vec5] <;> try rw [hdelta]
  all_goals first
    | (rw [abs_zero]; exact hbB.le)
    | (rw [abs_one]; exact h1_le)
    | (rw [abs_of_pos (by positivity)]; exact h4_le)
    | (rw [abs_div, abs_neg, abs_one, abs_of_pos hd_pos]
       calc (1 : ℝ) / ((1 - p) / 2) = 2 / (1 - p) := by field_simp
         _ ≤ bBound p := h2_le)
    | (rw [abs_div, abs_one, abs_of_pos hd_pos]
       calc (1 : ℝ) / ((1 - p) / 2) = 2 / (1 - p) := by field_simp
         _ ≤ bBound p := h2_le)
    | (rw [abs_div, abs_of_pos hd_pos]
       have hnum : |1 - c3 p a0 a1| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
       calc |1 - c3 p a0 a1| / ((1 - p) / 2) ≤ 1 / ((1 - p) / 2) :=
             div_le_div_of_nonneg_right hnum hd_pos.le
         _ = 2 / (1 - p) := by field_simp
         _ ≤ bBound p := h2_le)
    | (rw [abs_div, abs_neg, abs_of_pos hd_pos]
       have hnum : |1 - c2 p a0 a1| ≤ 1 := by rw [abs_of_pos (by linarith)]; linarith
       calc |1 - c2 p a0 a1| / ((1 - p) / 2) ≤ 1 / ((1 - p) / 2) :=
             div_le_div_of_nonneg_right hnum hd_pos.le
         _ = 2 / (1 - p) := by field_simp
         _ ≤ bBound p := h2_le)
    | (rw [abs_div, abs_of_pos hd_pos, abs_mul, abs_of_pos (by positivity : 0 < 4 / p ^ 2)]
       have hnum : |(1 - p / 2) * (p / 2) - p / 2 * (1 - c3 p a0 a1)| ≤ 1 := by
         have h1 : 0 ≤ p / 2 * (1 - c3 p a0 a1) := by positivity
         have h2 : p / 2 * (1 - c3 p a0 a1) ≤ 1 / 2 := by nlinarith
         have h3 : 0 ≤ (1 - p / 2) * (p / 2) := by nlinarith
         have h4 : (1 - p / 2) * (p / 2) ≤ 1 / 2 := by nlinarith
         exact abs_le.mpr ⟨by linarith, by linarith⟩
       calc 4 / p ^ 2 * |(1 - p / 2) * (p / 2) - p / 2 * (1 - c3 p a0 a1)| / ((1 - p) / 2)
           ≤ 4 / p ^ 2 * 1 / ((1 - p) / 2) := by
             refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) hd_pos.le
         _ = bBound p := by unfold bBound; field_simp; ring)
    | (rw [abs_div, abs_of_pos hd_pos, abs_mul, abs_of_pos (by positivity : 0 < 4 / p ^ 2)]
       have hnum : |p / 2 * (1 - c2 p a0 a1) - (1 - p / 2) * (p / 2)| ≤ 1 := by
         have h1 : 0 ≤ p / 2 * (1 - c2 p a0 a1) := by positivity
         have h2 : p / 2 * (1 - c2 p a0 a1) ≤ 1 / 2 := by nlinarith
         have h3 : 0 ≤ (1 - p / 2) * (p / 2) := by nlinarith
         have h4 : (1 - p / 2) * (p / 2) ≤ 1 / 2 := by nlinarith
         exact abs_le.mpr ⟨by linarith, by linarith⟩
       calc 4 / p ^ 2 * |p / 2 * (1 - c2 p a0 a1) - (1 - p / 2) * (p / 2)| / ((1 - p) / 2)
           ≤ 4 / p ^ 2 * 1 / ((1 - p) / 2) := by
             refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by positivity)) hd_pos.le
         _ = bBound p := by unfold bBound; field_simp; ring)

/-! ### Part 5: Uniform `O(1/K)` error bounds for `matA - matA0` -/

private lemma abs_phi_le_edge {p c k x : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hk : 1 ≤ k) :
    |phi p c k x| ≤ 2 / k := by
  unfold phi
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h1 : |(p - c) * (x - c) + 1 / k ^ 2| ≤ 2 := by
    have hpc : |p - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hxc : |x - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hm : |(p - c) * (x - c)| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (p - c), abs_nonneg (x - c)]
    have hk2 : 1 / k ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    calc |(p - c) * (x - c) + 1 / k ^ 2|
        ≤ |(p - c) * (x - c)| + |1 / k ^ 2| := abs_add_le _ _
      _ ≤ 1 + 1 := add_le_add hm (by rw [abs_of_nonneg (by positivity)]; exact hk2)
      _ = 2 := by norm_num
  have harc : |Real.arctan (k * (x - c))| ≤ 2 := by
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le.trans hpi
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)]
  calc |(p - c) * (x - c) + 1 / k ^ 2| * |Real.arctan (k * (x - c))| / (2 * k)
      ≤ 2 * 2 / (2 * k) := div_le_div_of_nonneg_right
        (mul_le_mul h1 harc (abs_nonneg _) zero_le_two) (by positivity)
    _ = 2 / k := by ring

private lemma abs_phiD_edge_at {p c k x : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxc : x = c ∨ 1 ≤ |x - c|) (hk : 1 ≤ k) :
    |phiD p c k x| ≤ 2 / k := by
  unfold phiD
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hpc : |p - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have harc : |Real.arctan (k * (x - c))| ≤ 2 := by
    have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    exact (abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩).le.trans hpi
  have ht1 : |(p - c) * Real.arctan (k * (x - c)) / (2 * k)| ≤ 1 / k := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)]
    calc |p - c| * |Real.arctan (k * (x - c))| / (2 * k)
        ≤ 1 * 2 / (2 * k) := div_le_div_of_nonneg_right
          (mul_le_mul hpc harc (abs_nonneg _) zero_le_one) (by positivity)
      _ = 1 / k := by ring
  have ht2 : |((p - c) * (x - c) + 1 / k ^ 2) / (2 * (1 + k ^ 2 * (x - c) ^ 2))| ≤ 1 / k := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (1 + k ^ 2 * (x - c) ^ 2))]
    rcases hxc with rfl | hge1
    · simp only [sub_self, mul_zero, zero_add, sq, mul_one, add_zero]
      rw [abs_of_nonneg (by positivity)]
      calc 1 / (k * k) / 2 = 1 / (2 * k ^ 2) := by ring
        _ ≤ 1 / k := div_le_div_of_nonneg_left zero_le_one hk_pos (by nlinarith)
    · have hnum : |(p - c) * (x - c) + 1 / k ^ 2| ≤ 2 := by
        have hxc1 : |x - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hm : |(p - c) * (x - c)| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (p - c), abs_nonneg (x - c)]
        have hk2 : 1 / k ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
        calc |(p - c) * (x - c) + 1 / k ^ 2|
            ≤ |(p - c) * (x - c)| + |1 / k ^ 2| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add hm (by rw [abs_of_nonneg (by positivity)]; exact hk2)
          _ = 2 := by norm_num
      have hden : 2 * k ^ 2 ≤ 2 * (1 + k ^ 2 * (x - c) ^ 2) := by
        have hsq : 1 ≤ (x - c) ^ 2 := by
          rw [← sq_abs]; exact one_le_pow₀ hge1
        nlinarith
      calc |(p - c) * (x - c) + 1 / k ^ 2| / (2 * (1 + k ^ 2 * (x - c) ^ 2))
          ≤ 2 / (2 * k ^ 2) := div_le_div₀ zero_le_two hnum (by positivity) hden
        _ = 1 / k ^ 2 := by ring
        _ ≤ 1 / k := div_le_div_of_nonneg_left zero_le_one hk_pos (by nlinarith)
  exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

private lemma abs_scaled_phi_sub_lim {p c k x d : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : 0 < d) (hd_le : d ≤ |x - c|) (hk : 1 ≤ k) :
    |(2 * k / Real.pi) * phi p c k x -
      (p - c) * (x - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2)| ≤ 2 / (k * d) := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hxc_ne : x - c ≠ 0 := abs_pos.mp (lt_of_lt_of_le hd hd_le)
  have harg_ne : k * (x - c) ≠ 0 := mul_ne_zero hk_pos.ne' hxc_ne
  have h_eq : (2 * k / Real.pi) * phi p c k x =
      ((p - c) * (x - c) + 1 / k ^ 2) * (Real.arctan (k * (x - c)) / Real.pi) := by
    unfold phi
    field_simp
  have h_pos_iff : 0 < k * (x - c) ↔ c < x := by
    rw [mul_pos_iff_of_pos_left hk_pos, sub_pos]
  have harc_err := abs_arctan_div_pi_sub harg_ne
  simp only [h_pos_iff] at harc_err
  have harc_bnd : |Real.arctan (k * (x - c)) / Real.pi| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hpi_pos]
    have hlt := abs_lt.mpr ⟨Real.neg_pi_div_two_lt_arctan (k * (x - c)),
      Real.arctan_lt_pi_div_two (k * (x - c))⟩
    calc |Real.arctan (k * (x - c))| / Real.pi ≤ (Real.pi / 2) / Real.pi :=
          div_le_div_of_nonneg_right hlt.le hpi_pos.le
      _ = 1 / 2 := by field_simp
  have harc_lim_bnd : |(if c < x then (1 / 2 : ℝ) else -1 / 2)| ≤ 1 / 2 := by
    split_ifs <;> norm_num
  have hpc_xc : |(p - c) * (x - c)| ≤ 1 := by
    have hpc : |p - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hxc : |x - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul]; nlinarith [abs_nonneg (p - c), abs_nonneg (x - c)]
  have h_id : ((p - c) * (x - c) + 1 / k ^ 2) * (Real.arctan (k * (x - c)) / Real.pi) -
      (p - c) * (x - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2) =
      (p - c) * (x - c) * (Real.arctan (k * (x - c)) / Real.pi -
        (if c < x then (1 / 2 : ℝ) else -1 / 2)) +
      (1 / k ^ 2) * (Real.arctan (k * (x - c)) / Real.pi) := by ring
  rw [h_eq, h_id]
  have h1 : |(p - c) * (x - c) * (Real.arctan (k * (x - c)) / Real.pi -
      (if c < x then (1 / 2 : ℝ) else -1 / 2))| ≤ 1 / (k * d) := by
    rw [abs_mul]
    have hkdx : 1 / (|k * (x - c)| * Real.pi) ≤ 1 / (k * d) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      rw [abs_mul, abs_of_pos hk_pos]
      have h1_pi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      calc k * d = k * d * 1 := by ring
        _ ≤ k * |x - c| * Real.pi :=
          mul_le_mul (mul_le_mul_of_nonneg_left hd_le hk_pos.le) h1_pi zero_le_one (by positivity)
    calc |(p - c) * (x - c)| * |Real.arctan (k * (x - c)) / Real.pi -
          (if c < x then (1 / 2 : ℝ) else -1 / 2)|
        ≤ 1 * (1 / (|k * (x - c)| * Real.pi)) :=
          mul_le_mul hpc_xc harc_err (abs_nonneg _) zero_le_one
      _ ≤ 1 / (k * d) := by simpa using hkdx
  have h2 : |(1 / k ^ 2) * (Real.arctan (k * (x - c)) / Real.pi)| ≤ 1 / (k * d) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / k ^ 2)]
    have hdk : d ≤ 1 := hd_le.trans (abs_le.mpr ⟨by linarith, by linarith⟩)
    calc (1 / k ^ 2) * |Real.arctan (k * (x - c)) / Real.pi|
        ≤ (1 / k ^ 2) * (1 / 2) := mul_le_mul_of_nonneg_left harc_bnd (by positivity)
      _ ≤ 1 / k := by
        have : 1 / k ^ 2 * (1 / 2) ≤ 1 / k ^ 2 := by nlinarith [show (0 : ℝ) ≤ 1 / k ^ 2 by positivity]
        exact this.trans (div_le_div_of_nonneg_left zero_le_one hk_pos (by nlinarith))
      _ ≤ 1 / (k * d) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  calc |((p - c) * (x - c)) * (Real.arctan (k * (x - c)) / Real.pi -
        (if c < x then (1 / 2 : ℝ) else -1 / 2)) +
        (1 / k ^ 2) * (Real.arctan (k * (x - c)) / Real.pi)|
      ≤ |(p - c) * (x - c) * (Real.arctan (k * (x - c)) / Real.pi -
          (if c < x then (1 / 2 : ℝ) else -1 / 2))| +
        |(1 / k ^ 2) * (Real.arctan (k * (x - c)) / Real.pi)| := abs_add_le _ _
    _ ≤ 1 / (k * d) + 1 / (k * d) := add_le_add h1 h2
    _ = 2 / (k * d) := by ring

private lemma abs_scaled_phiD_sub_lim {p c k x d : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : 0 < d) (hd_le : d ≤ |x - c|) (hk : 1 ≤ k) :
    |(2 * k / Real.pi) * phiD p c k x -
      (p - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2)| ≤ 2 / (k * d ^ 2) := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ge : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hxc_ne : x - c ≠ 0 := abs_pos.mp (lt_of_lt_of_le hd hd_le)
  have harg_ne : k * (x - c) ≠ 0 := mul_ne_zero hk_pos.ne' hxc_ne
  have h_eq : (2 * k / Real.pi) * phiD p c k x =
      (p - c) * (Real.arctan (k * (x - c)) / Real.pi) +
      (k / Real.pi) * ((p - c) * (x - c) + 1 / k ^ 2) / (1 + k ^ 2 * (x - c) ^ 2) := by
    unfold phiD
    field_simp
  have h_pos_iff : 0 < k * (x - c) ↔ c < x := by
    rw [mul_pos_iff_of_pos_left hk_pos, sub_pos]
  have harc_err := abs_arctan_div_pi_sub harg_ne
  simp only [h_pos_iff] at harc_err
  have hpc : |p - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h_d1 : d ≤ 1 := hd_le.trans (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h1 : |(p - c) * (Real.arctan (k * (x - c)) / Real.pi -
      (if c < x then (1 / 2 : ℝ) else -1 / 2))| ≤ 1 / (k * d ^ 2) := by
    rw [abs_mul]
    have hkdx : 1 / (|k * (x - c)| * Real.pi) ≤ 1 / (k * d ^ 2) := by
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      rw [abs_mul, abs_of_pos hk_pos]
      have h1_pi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
      calc k * d ^ 2 = k * (d * d) * 1 := by ring
        _ ≤ k * |x - c| * Real.pi := by
          have hd2 : d * d ≤ |x - c| := (mul_le_of_le_one_right hd.le h_d1).trans hd_le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hd2 hk_pos.le) h1_pi zero_le_one (by positivity)
    calc |p - c| * |Real.arctan (k * (x - c)) / Real.pi -
          (if c < x then (1 / 2 : ℝ) else -1 / 2)|
        ≤ 1 * (1 / (|k * (x - c)| * Real.pi)) :=
          mul_le_mul hpc harc_err (abs_nonneg _) zero_le_one
      _ ≤ 1 / (k * d ^ 2) := by simpa using hkdx
  have h2 : |(k / Real.pi) * ((p - c) * (x - c) + 1 / k ^ 2) / (1 + k ^ 2 * (x - c) ^ 2)|
      ≤ 1 / (k * d ^ 2) := by
    have hnum : |(p - c) * (x - c) + 1 / k ^ 2| ≤ 2 := by
      have hxc : |x - c| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hm : |(p - c) * (x - c)| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (p - c), abs_nonneg (x - c)]
      have hk2 : 1 / k ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
      calc |(p - c) * (x - c) + 1 / k ^ 2|
          ≤ |(p - c) * (x - c)| + |1 / k ^ 2| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add hm (by rw [abs_of_nonneg (by positivity)]; exact hk2)
        _ = 2 := by norm_num
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < k / Real.pi),
      abs_of_pos (by positivity : 0 < 1 + k ^ 2 * (x - c) ^ 2)]
    have hden : k ^ 2 * d ^ 2 ≤ 1 + k ^ 2 * (x - c) ^ 2 := by
      have hsq : d ^ 2 ≤ (x - c) ^ 2 := by
        rw [← sq_abs (x - c)]
        exact pow_le_pow_left₀ hd.le hd_le 2
      nlinarith
    calc (k / Real.pi) * |(p - c) * (x - c) + 1 / k ^ 2| / (1 + k ^ 2 * (x - c) ^ 2)
        ≤ (k / Real.pi) * 2 / (k ^ 2 * d ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by positivity))
            (by positivity) hden
      _ = (2 / Real.pi) / (k * d ^ 2) := by field_simp
      _ ≤ 1 / (k * d ^ 2) := div_le_div_of_nonneg_right
        ((div_le_one hpi_pos).mpr hpi_ge) (by positivity)
  have h_id : (p - c) * (Real.arctan (k * (x - c)) / Real.pi) +
      (k / Real.pi) * ((p - c) * (x - c) + 1 / k ^ 2) / (1 + k ^ 2 * (x - c) ^ 2) -
      (p - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2) =
      (p - c) * (Real.arctan (k * (x - c)) / Real.pi -
        (if c < x then (1 / 2 : ℝ) else -1 / 2)) +
      (k / Real.pi) * ((p - c) * (x - c) + 1 / k ^ 2) / (1 + k ^ 2 * (x - c) ^ 2) := by ring
  rw [h_eq, h_id]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma abs_scaled_phi0_sub_lim {p c k x d : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 < c) (hc1 : c < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hd : 0 < d) (hd_c : d ≤ c) (hd_xc : d ≤ |x - c|)
    (hk : 1 ≤ k) :
    |(2 * k / Real.pi) * phi0 p c k x -
      ((p - c) * (x - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2) -
        (p - c) * (-c) * (-1 / 2) - (p - c) * (-1 / 2) * x)| ≤ 6 / (k * d ^ 2) := by
  have hd_le1 : d ≤ 1 := hd_c.trans hc1.le
  have h1 := abs_scaled_phi_sub_lim hp0 hp1 hc0.le hc1.le hx0 hx1 hd hd_xc hk
  have h2 := abs_scaled_phi_sub_lim hp0 hp1 hc0.le hc1.le le_rfl zero_le_one hd
    (by simpa [abs_of_pos hc0] using hd_c) hk
  simp only [zero_sub, not_lt.mpr hc0.le, ↓reduceIte] at h2
  have h3 := abs_scaled_phiD_sub_lim hp0 hp1 hc0.le hc1.le le_rfl zero_le_one hd
    (by simpa [abs_of_pos hc0] using hd_c) hk
  simp only [not_lt.mpr hc0.le, ↓reduceIte] at h3
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h2' : 2 / (k * d) ≤ 2 / (k * d ^ 2) :=
    div_le_div_of_nonneg_left zero_le_two (by positivity)
      (mul_le_mul_of_nonneg_left (by nlinarith) hk_pos.le)
  have h3x : |((2 * k / Real.pi) * phiD p c k 0 - (p - c) * (-1 / 2)) * x| ≤ 2 / (k * d ^ 2) := by
    rw [abs_mul, abs_of_nonneg hx0]
    calc |(2 * k / Real.pi) * phiD p c k 0 - (p - c) * (-1 / 2)| * x
        ≤ (2 / (k * d ^ 2)) * 1 := mul_le_mul h3 hx1 hx0 (by positivity)
      _ = 2 / (k * d ^ 2) := mul_one _
  have h_id : (2 * k / Real.pi) * phi0 p c k x -
      ((p - c) * (x - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2) -
        (p - c) * (-c) * (-1 / 2) - (p - c) * (-1 / 2) * x) =
      ((2 * k / Real.pi) * phi p c k x -
        (p - c) * (x - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2)) -
      ((2 * k / Real.pi) * phi p c k 0 - (p - c) * (-c) * (-1 / 2)) -
      (((2 * k / Real.pi) * phiD p c k 0 - (p - c) * (-1 / 2)) * x) := by
    unfold phi0; ring
  rw [h_id]
  have t1 := abs_sub
    ((2 * k / Real.pi) * phi p c k x - (p - c) * (x - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2))
    ((2 * k / Real.pi) * phi p c k 0 - (p - c) * (-c) * (-1 / 2))
  have t2 := abs_sub
    (((2 * k / Real.pi) * phi p c k x - (p - c) * (x - c) * (if c < x then (1 / 2 : ℝ) else -1 / 2)) -
      ((2 * k / Real.pi) * phi p c k 0 - (p - c) * (-c) * (-1 / 2)))
    (((2 * k / Real.pi) * phiD p c k 0 - (p - c) * (-1 / 2)) * x)
  exact (t2.trans (add_le_add (t1.trans (add_le_add (h1.trans h2') (h2.trans h2'))) h3x)).trans_eq
    (by ring)

private lemma abs_basis_err_at {x c k d : ℝ} (hd : 0 < d) (hk : 1 ≤ k) (hc : d ≤ |x - c|) :
    (2 * k / Real.pi) * basis c k x ≤ 1 / (k * d ^ 4) := by
  unfold basis
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hpi : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hden : k ^ 4 * d ^ 4 ≤ (1 + k ^ 2 * (x - c) ^ 2) ^ 2 := by
    have hkd : k ^ 2 * d ^ 2 ≤ 1 + k ^ 2 * (x - c) ^ 2 := by
      have : d ^ 2 ≤ (x - c) ^ 2 := by rw [← sq_abs (x - c)]; exact pow_le_pow_left₀ hd.le hc 2
      nlinarith
    calc k ^ 4 * d ^ 4 = (k ^ 2 * d ^ 2) ^ 2 := by ring
      _ ≤ (1 + k ^ 2 * (x - c) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hkd 2
  have hk3 : k ≤ k ^ 3 := by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * k ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hk) hk_pos.le
      _ = k ^ 3 := by ring
  calc (2 * k / Real.pi) * (1 / (1 + k ^ 2 * (x - c) ^ 2) ^ 2)
      ≤ (2 * k / 2) * (1 / (k ^ 4 * d ^ 4)) := by
        refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) zero_lt_two hpi)
          (div_le_div_of_nonneg_left zero_le_one (by positivity) hden) (by positivity) (by positivity)
    _ = 1 / (k ^ 3 * d ^ 4) := by field_simp
    _ ≤ 1 / (k * d ^ 4) := div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_right hk3 (by positivity))

private lemma abs_phi0_edge {p c k x : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (h0c : 0 = c ∨ 1 ≤ |(0 : ℝ) - c|) (hk : 1 ≤ k) :
    |phi0 p c k x| ≤ 6 / k := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h1 := abs_phi_le_edge hp0 hp1 hc0 hc1 hx0 hx1 hk
  have h2 := abs_phi_le_edge hp0 hp1 hc0 hc1 le_rfl zero_le_one hk
  have h3 := abs_phiD_edge_at hp0 hp1 hc0 hc1 le_rfl zero_le_one h0c hk
  unfold phi0
  have t1 := abs_sub (phi p c k x) (phi p c k 0)
  have t2 := abs_sub (phi p c k x - phi p c k 0) (phiD p c k 0 * x)
  have h3x : |phiD p c k 0 * x| ≤ 2 / k := by
    rw [abs_mul, abs_of_nonneg hx0]
    exact (mul_le_mul h3 hx1 hx0 (by positivity)).trans_eq (mul_one _)
  exact (t2.trans (add_le_add (t1.trans (add_le_add h1 h2)) h3x)).trans_eq (by ring)

private lemma abs_phi0D_edge {p c k x : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxc : x = c ∨ 1 ≤ |x - c|)
    (h0c : 0 = c ∨ 1 ≤ |(0 : ℝ) - c|) (hk : 1 ≤ k) :
    |phi0D p c k x| ≤ 6 / k := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h1 := abs_phiD_edge_at hp0 hp1 hc0 hc1 hx0 hx1 hxc hk
  have h2 := abs_phiD_edge_at hp0 hp1 hc0 hc1 le_rfl zero_le_one h0c hk
  unfold phi0D
  have h_4 : |phiD p c k x - phiD p c k 0| ≤ 4 / k :=
    ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
  exact h_4.trans (div_le_div_of_nonneg_right (by norm_num) hk_pos.le)

private lemma abs_basis_edge_off {k : ℝ} (hk : 1 ≤ k) :
    basis 1 k 0 ≤ 6 / k := by
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  unfold basis
  have h1 : 1 / (1 + k ^ 2 * (0 - 1 : ℝ) ^ 2) ^ 2 ≤ 1 / k ^ 4 := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    have : k ^ 2 ≤ 1 + k ^ 2 * (0 - 1 : ℝ) ^ 2 := by nlinarith
    calc k ^ 4 = (k ^ 2) ^ 2 := by ring
      _ ≤ (1 + k ^ 2 * (0 - 1 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
  have hk4 : k ≤ k ^ 4 := by
    calc k = k * 1 := (mul_one k).symm
      _ ≤ k * k ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hk) hk_pos.le
      _ = k ^ 4 := by ring
  have h1k : 1 / k ^ 4 ≤ 1 / k := div_le_div_of_nonneg_left zero_le_one hk_pos hk4
  exact (h1.trans h1k).trans (div_le_div_of_nonneg_right (by norm_num) hk_pos.le)

private lemma abs_matA_sub_matA0 {p a0 a1 k : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hk : 1 ≤ k)
    (i j : Fin 5) :
    |matA p a0 a1 k i j - matA0 p a0 a1 i j| ≤ 6 / (k * (dGap p a0 a1) ^ 5) := by
  set d := dGap p a0 a1
  have hd : 0 < d := dGap_pos hp0 hp1 ha0 ha1
  have hd_half : d ≤ 1 / 2 := dGap_le_half hp1
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have h1_le_d5 : (1 : ℝ) ≤ 1 / d ^ 5 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ hd.le (hd_half.trans (by norm_num))
  have h6_bound : 6 / k ≤ 6 / (k * d ^ 5) := by
    calc 6 / k = (6 / k) * 1 := by ring
      _ ≤ (6 / k) * (1 / d ^ 5) := mul_le_mul_of_nonneg_left h1_le_d5 (by positivity)
      _ = 6 / (k * d ^ 5) := by ring
  have hd2_bound : 6 / (k * d ^ 2) ≤ 6 / (k * d ^ 5) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le (hd_half.trans (by norm_num))
      (by norm_num)) hk_pos.le
  have hd3_bound : 6 / (k * d ^ 3) ≤ 6 / (k * d ^ 5) := by
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le (hd_half.trans (by norm_num))
      (by norm_num)) hk_pos.le
  have hd4_bound : 1 / (k * d ^ 4) ≤ 6 / (k * d ^ 5) := by
    refine div_le_div₀ (by norm_num) (by norm_num) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hd 4]) hk_pos.le
  have hcc1_0 : 0 < c1 p := by unfold c1; linarith
  have hcc1_p : c1 p < p := by unfold c1; linarith
  have hcc1_1 : c1 p < 1 := hcc1_p.trans hp1
  have hcc2_p : p < c2 p a0 a1 := c2_gt_p hp1 ha0 ha1
  have hcc2_0 : 0 < c2 p a0 a1 := hp0.trans hcc2_p
  have hcc2_1 : c2 p a0 a1 < 1 := by
    have := c3_lt_one hp1 ha0 ha1
    linarith [c3_sub_c2 (p := p) ha0 ha1, sub_pos.mpr hp1]
  have hcc3_p : p < c3 p a0 a1 := by
    have := hcc2_p
    linarith [c3_sub_c2 (p := p) ha0 ha1, sub_pos.mpr hp1]
  have hcc3_0 : 0 < c3 p a0 a1 := hp0.trans hcc3_p
  have hcc3_1 : c3 p a0 a1 < 1 := c3_lt_one hp1 ha0 ha1
  have hd_p2 : d ≤ p / 2 := min_le_left _ _
  have hd_c2p : d ≤ c2 p a0 a1 - p := (min_le_right _ _).trans (min_le_left _ _)
  have hd_1c3 : d ≤ 1 - c3 p a0 a1 := (min_le_right _ _).trans (min_le_right _ _)
  have hd_c1 : d ≤ c1 p := by unfold c1; exact hd_p2
  have hd_1c1 : d ≤ 1 - c1 p := by unfold c1; linarith
  have hd_c2 : d ≤ c2 p a0 a1 := hd_c2p.trans (by linarith)
  have hd_1c2 : d ≤ 1 - c2 p a0 a1 := by linarith [c3_sub_c2 (p := p) ha0 ha1, sub_pos.mpr hp1]
  have hd_c3 : d ≤ c3 p a0 a1 := by linarith [c3_sub_c2 (p := p) ha0 ha1, sub_pos.mpr hp1]
  have hd_c3p : d ≤ c3 p a0 a1 - p := by linarith [c3_sub_c2 (p := p) ha0 ha1, sub_pos.mpr hp1]
  have h_div_d5 : ∀ {x cp : ℝ}, d ≤ cp → |x| ≤ 6 / (k * d ^ 2) →
      |x| / cp ≤ 6 / (k * d ^ 5) := fun hcp hx =>
    (div_le_div₀ (by positivity) hx hd hcp).trans_eq (by ring) |>.trans hd3_bound
  fin_cases i <;> fin_cases j <;> dsimp [matA, matA0, colScale, center, vec5]
  · simp [basis]; positivity
  · rw [sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (basis_pos _ _ _).le)]
    exact (abs_basis_err_at hd hk (by simpa [abs_of_pos hcc1_0] using hd_c1)).trans hd4_bound
  · rw [sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (basis_pos _ _ _).le),
      show (2 * k / (Real.pi * (c2 p a0 a1 - p))) * basis (c2 p a0 a1) k 0 =
        ((2 * k / Real.pi) * basis (c2 p a0 a1) k 0) / (c2 p a0 a1 - p) by
          simp only [div_eq_mul_inv, mul_inv]; ring]
    calc ((2 * k / Real.pi) * basis (c2 p a0 a1) k 0) / (c2 p a0 a1 - p)
        ≤ (1 / (k * d ^ 4)) / d :=
          div_le_div₀ (by positivity)
            (abs_basis_err_at hd hk (by rw [abs_sub_comm]; simpa [abs_of_pos hcc2_0] using hd_c2))
            hd hd_c2p
      _ = 1 / (k * d ^ 5) := by field_simp
      _ ≤ 6 / (k * d ^ 5) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · rw [sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (basis_pos _ _ _).le),
      show (2 * k / (Real.pi * (c3 p a0 a1 - p))) * basis (c3 p a0 a1) k 0 =
        ((2 * k / Real.pi) * basis (c3 p a0 a1) k 0) / (c3 p a0 a1 - p) by
          simp only [div_eq_mul_inv, mul_inv]; ring]
    calc ((2 * k / Real.pi) * basis (c3 p a0 a1) k 0) / (c3 p a0 a1 - p)
        ≤ (1 / (k * d ^ 4)) / d :=
          div_le_div₀ (by positivity)
            (abs_basis_err_at hd hk (by rw [abs_sub_comm]; simpa [abs_of_pos hcc3_0] using hd_c3))
            hd hd_c3p
      _ = 1 / (k * d ^ 5) := by field_simp
      _ ≤ 6 / (k * d ^ 5) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · rw [sub_zero, one_mul, abs_of_nonneg (basis_pos _ _ _).le]
    exact (abs_basis_edge_off hk).trans h6_bound
  · rw [sub_zero, one_mul]
    exact (abs_phi0_edge hp0.le hp1.le le_rfl zero_le_one hp0.le hp1.le (Or.inl rfl) hk).trans h6_bound
  · have h := abs_scaled_phi0_sub_lim hp0.le hp1.le hcc1_0 hcc1_1 hp0.le hp1.le hd hd_c1
      (by unfold c1; rw [abs_of_pos (by linarith)]; linarith [hd_p2]) hk
    simp only [if_pos hcc1_p] at h
    rw [show (p - c1 p) * (p - c1 p) * (1 / 2 : ℝ) - (p - c1 p) * -c1 p * (-1 / 2) -
        (p - c1 p) * (-1 / 2) * p = (p / 2) ^ 2 by unfold c1; ring] at h
    exact h.trans hd2_bound
  · have h := abs_scaled_phi0_sub_lim hp0.le hp1.le hcc2_0 hcc2_1 hp0.le hp1.le hd hd_c2
      (by rw [abs_of_neg (sub_neg.mpr hcc2_p), neg_sub]; exact hd_c2p) hk
    simp only [if_neg (not_lt.mpr hcc2_p.le)] at h
    rw [show (p - c2 p a0 a1) * (p - c2 p a0 a1) * (-1 / 2 : ℝ) -
        (p - c2 p a0 a1) * -c2 p a0 a1 * (-1 / 2) -
        (p - c2 p a0 a1) * (-1 / 2) * p = 0 by ring, sub_zero] at h
    rw [sub_zero, show (2 * k / (Real.pi * (c2 p a0 a1 - p))) * phi0 p (c2 p a0 a1) k p =
        ((2 * k / Real.pi) * phi0 p (c2 p a0 a1) k p) / (c2 p a0 a1 - p) by
          simp only [div_eq_mul_inv, mul_inv]; ring,
      abs_div, abs_of_pos (sub_pos.mpr hcc2_p)]
    exact h_div_d5 hd_c2p h
  · have h := abs_scaled_phi0_sub_lim hp0.le hp1.le hcc3_0 hcc3_1 hp0.le hp1.le hd hd_c3
      (by rw [abs_of_neg (sub_neg.mpr hcc3_p), neg_sub]; exact hd_c3p) hk
    simp only [if_neg (not_lt.mpr hcc3_p.le)] at h
    rw [show (p - c3 p a0 a1) * (p - c3 p a0 a1) * (-1 / 2 : ℝ) -
        (p - c3 p a0 a1) * -c3 p a0 a1 * (-1 / 2) -
        (p - c3 p a0 a1) * (-1 / 2) * p = 0 by ring, sub_zero] at h
    rw [sub_zero, show (2 * k / (Real.pi * (c3 p a0 a1 - p))) * phi0 p (c3 p a0 a1) k p =
        ((2 * k / Real.pi) * phi0 p (c3 p a0 a1) k p) / (c3 p a0 a1 - p) by
          simp only [div_eq_mul_inv, mul_inv]; ring,
      abs_div, abs_of_pos (sub_pos.mpr hcc3_p)]
    exact h_div_d5 hd_c3p h
  · rw [sub_zero, one_mul]
    exact (abs_phi0_edge hp0.le hp1.le zero_le_one le_rfl hp0.le hp1.le
      (Or.inr (by norm_num)) hk).trans h6_bound
  · rw [sub_zero, one_mul]
    exact (abs_phi0D_edge hp0.le hp1.le le_rfl zero_le_one zero_le_one le_rfl
      (Or.inr (by norm_num)) (Or.inl rfl) hk).trans h6_bound
  · have h1 := abs_scaled_phiD_sub_lim hp0.le hp1.le hcc1_0.le hcc1_1.le zero_le_one le_rfl hd
      (by rw [abs_of_pos (sub_pos.mpr hcc1_1)]; exact hd_1c1) hk
    have h0 := abs_scaled_phiD_sub_lim hp0.le hp1.le hcc1_0.le hcc1_1.le le_rfl zero_le_one hd
      (by simpa [abs_of_pos hcc1_0] using hd_c1) hk
    simp only [if_pos hcc1_1, if_neg (not_lt.mpr hcc1_0.le)] at h1 h0
    rw [show (2 * k / Real.pi) * phi0D p (c1 p) k 1 - p / 2 =
        ((2 * k / Real.pi) * phiD p (c1 p) k 1 - (p - c1 p) * (1 / 2)) -
        ((2 * k / Real.pi) * phiD p (c1 p) k 0 - (p - c1 p) * (-1 / 2)) by
          unfold phi0D c1; ring]
    have h4 : |((2 * k / Real.pi) * phiD p (c1 p) k 1 - (p - c1 p) * (1 / 2)) -
        ((2 * k / Real.pi) * phiD p (c1 p) k 0 - (p - c1 p) * (-1 / 2))| ≤ 4 / (k * d ^ 2) :=
      ((abs_sub _ _).trans (add_le_add h1 h0)).trans_eq (by ring)
    exact (h4.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))).trans hd2_bound
  · have h1 := abs_scaled_phiD_sub_lim hp0.le hp1.le hcc2_0.le hcc2_1.le zero_le_one le_rfl hd
      (by rw [abs_of_pos (sub_pos.mpr hcc2_1)]; exact hd_1c2) hk
    have h0 := abs_scaled_phiD_sub_lim hp0.le hp1.le hcc2_0.le hcc2_1.le le_rfl zero_le_one hd
      (by simpa [abs_of_pos hcc2_0] using hd_c2) hk
    simp only [if_pos hcc2_1, if_neg (not_lt.mpr hcc2_0.le)] at h1 h0
    rw [show (2 * k / (Real.pi * (c2 p a0 a1 - p))) * phi0D p (c2 p a0 a1) k 1 - (-1) =
        (((2 * k / Real.pi) * phiD p (c2 p a0 a1) k 1 - (p - c2 p a0 a1) * (1 / 2)) -
        ((2 * k / Real.pi) * phiD p (c2 p a0 a1) k 0 - (p - c2 p a0 a1) * (-1 / 2))) /
          (c2 p a0 a1 - p) by
          unfold phi0D; field_simp [(sub_pos.mpr hcc2_p).ne']; ring,
      abs_div, abs_of_pos (sub_pos.mpr hcc2_p)]
    have h4 : |((2 * k / Real.pi) * phiD p (c2 p a0 a1) k 1 - (p - c2 p a0 a1) * (1 / 2)) -
        ((2 * k / Real.pi) * phiD p (c2 p a0 a1) k 0 - (p - c2 p a0 a1) * (-1 / 2))| ≤
          6 / (k * d ^ 2) := by
      calc _ ≤ 2 / (k * d ^ 2) + 2 / (k * d ^ 2) := (abs_sub _ _).trans (add_le_add h1 h0)
        _ = 4 / (k * d ^ 2) := by ring
        _ ≤ 6 / (k * d ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h_div_d5 hd_c2p h4
  · have h1 := abs_scaled_phiD_sub_lim hp0.le hp1.le hcc3_0.le hcc3_1.le zero_le_one le_rfl hd
      (by rw [abs_of_pos (sub_pos.mpr hcc3_1)]; exact hd_1c3) hk
    have h0 := abs_scaled_phiD_sub_lim hp0.le hp1.le hcc3_0.le hcc3_1.le le_rfl zero_le_one hd
      (by simpa [abs_of_pos hcc3_0] using hd_c3) hk
    simp only [if_pos hcc3_1, if_neg (not_lt.mpr hcc3_0.le)] at h1 h0
    rw [show (2 * k / (Real.pi * (c3 p a0 a1 - p))) * phi0D p (c3 p a0 a1) k 1 - (-1) =
        (((2 * k / Real.pi) * phiD p (c3 p a0 a1) k 1 - (p - c3 p a0 a1) * (1 / 2)) -
        ((2 * k / Real.pi) * phiD p (c3 p a0 a1) k 0 - (p - c3 p a0 a1) * (-1 / 2))) /
          (c3 p a0 a1 - p) by
          unfold phi0D; field_simp [(sub_pos.mpr hcc3_p).ne']; ring,
      abs_div, abs_of_pos (sub_pos.mpr hcc3_p)]
    have h4 : |((2 * k / Real.pi) * phiD p (c3 p a0 a1) k 1 - (p - c3 p a0 a1) * (1 / 2)) -
        ((2 * k / Real.pi) * phiD p (c3 p a0 a1) k 0 - (p - c3 p a0 a1) * (-1 / 2))| ≤
          6 / (k * d ^ 2) := by
      calc _ ≤ 2 / (k * d ^ 2) + 2 / (k * d ^ 2) := (abs_sub _ _).trans (add_le_add h1 h0)
        _ = 4 / (k * d ^ 2) := by ring
        _ ≤ 6 / (k * d ^ 2) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact h_div_d5 hd_c3p h4
  · rw [sub_zero, one_mul]
    exact (abs_phi0D_edge hp0.le hp1.le zero_le_one le_rfl zero_le_one le_rfl
      (Or.inl rfl) (Or.inr (by norm_num)) hk).trans h6_bound
  · rw [sub_zero, one_mul]
    exact (abs_phi0_edge hp0.le hp1.le le_rfl zero_le_one zero_le_one le_rfl (Or.inl rfl) hk).trans
      h6_bound
  · have h := abs_scaled_phi0_sub_lim hp0.le hp1.le hcc1_0 hcc1_1 zero_le_one le_rfl hd hd_c1
      (by rw [abs_of_pos (sub_pos.mpr hcc1_1)]; exact hd_1c1) hk
    simp only [if_pos hcc1_1] at h
    rw [show (p - c1 p) * (1 - c1 p) * (1 / 2 : ℝ) - (p - c1 p) * -c1 p * (-1 / 2) -
        (p - c1 p) * (-1 / 2) * 1 = (1 - p / 2) * (p / 2) by unfold c1; ring] at h
    exact h.trans hd2_bound
  · have h := abs_scaled_phi0_sub_lim hp0.le hp1.le hcc2_0 hcc2_1 zero_le_one le_rfl hd hd_c2
      (by rw [abs_of_pos (sub_pos.mpr hcc2_1)]; exact hd_1c2) hk
    simp only [if_pos hcc2_1] at h
    rw [show (p - c2 p a0 a1) * (1 - c2 p a0 a1) * (1 / 2 : ℝ) -
        (p - c2 p a0 a1) * -c2 p a0 a1 * (-1 / 2) -
        (p - c2 p a0 a1) * (-1 / 2) * 1 = (p - c2 p a0 a1) * (1 - c2 p a0 a1) by ring] at h
    rw [show (2 * k / (Real.pi * (c2 p a0 a1 - p))) * phi0 p (c2 p a0 a1) k 1 -
        -(1 - c2 p a0 a1) =
        ((2 * k / Real.pi) * phi0 p (c2 p a0 a1) k 1 - (p - c2 p a0 a1) * (1 - c2 p a0 a1)) /
          (c2 p a0 a1 - p) by
          field_simp [(sub_pos.mpr hcc2_p).ne']; ring,
      abs_div, abs_of_pos (sub_pos.mpr hcc2_p)]
    exact h_div_d5 hd_c2p h
  · have h := abs_scaled_phi0_sub_lim hp0.le hp1.le hcc3_0 hcc3_1 zero_le_one le_rfl hd hd_c3
      (by rw [abs_of_pos (sub_pos.mpr hcc3_1)]; exact hd_1c3) hk
    simp only [if_pos hcc3_1] at h
    rw [show (p - c3 p a0 a1) * (1 - c3 p a0 a1) * (1 / 2 : ℝ) -
        (p - c3 p a0 a1) * -c3 p a0 a1 * (-1 / 2) -
        (p - c3 p a0 a1) * (-1 / 2) * 1 = (p - c3 p a0 a1) * (1 - c3 p a0 a1) by ring] at h
    rw [show (2 * k / (Real.pi * (c3 p a0 a1 - p))) * phi0 p (c3 p a0 a1) k 1 -
        -(1 - c3 p a0 a1) =
        ((2 * k / Real.pi) * phi0 p (c3 p a0 a1) k 1 - (p - c3 p a0 a1) * (1 - c3 p a0 a1)) /
          (c3 p a0 a1 - p) by
          field_simp [(sub_pos.mpr hcc3_p).ne']; ring,
      abs_div, abs_of_pos (sub_pos.mpr hcc3_p)]
    exact h_div_d5 hd_c3p h
  · rw [sub_zero, one_mul]
    exact (abs_phi0_edge hp0.le hp1.le zero_le_one le_rfl zero_le_one le_rfl
      (Or.inr (by norm_num)) hk).trans h6_bound
  · rw [sub_zero, one_mul, abs_of_nonneg (basis_pos _ _ _).le]
    have hbas : basis 0 k 1 = basis 1 k 0 := by unfold basis; ring_nf
    rw [hbas]
    exact (abs_basis_edge_off hk).trans h6_bound
  · rw [sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (basis_pos _ _ _).le)]
    exact (abs_basis_err_at hd hk (by rw [abs_of_pos (sub_pos.mpr hcc1_1)]; exact hd_1c1)).trans
      hd4_bound
  · rw [sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (basis_pos _ _ _).le),
      show (2 * k / (Real.pi * (c2 p a0 a1 - p))) * basis (c2 p a0 a1) k 1 =
        ((2 * k / Real.pi) * basis (c2 p a0 a1) k 1) / (c2 p a0 a1 - p) by
          simp only [div_eq_mul_inv, mul_inv]; ring]
    calc ((2 * k / Real.pi) * basis (c2 p a0 a1) k 1) / (c2 p a0 a1 - p)
        ≤ (1 / (k * d ^ 4)) / d :=
          div_le_div₀ (by positivity)
            (abs_basis_err_at hd hk (by rw [abs_of_pos (sub_pos.mpr hcc2_1)]; exact hd_1c2)) hd
            hd_c2p
      _ = 1 / (k * d ^ 5) := by field_simp
      _ ≤ 6 / (k * d ^ 5) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · rw [sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (basis_pos _ _ _).le),
      show (2 * k / (Real.pi * (c3 p a0 a1 - p))) * basis (c3 p a0 a1) k 1 =
        ((2 * k / Real.pi) * basis (c3 p a0 a1) k 1) / (c3 p a0 a1 - p) by
          simp only [div_eq_mul_inv, mul_inv]; ring]
    calc ((2 * k / Real.pi) * basis (c3 p a0 a1) k 1) / (c3 p a0 a1 - p)
        ≤ (1 / (k * d ^ 4)) / d :=
          div_le_div₀ (by positivity)
            (abs_basis_err_at hd hk (by rw [abs_of_pos (sub_pos.mpr hcc3_1)]; exact hd_1c3)) hd
            hd_c3p
      _ = 1 / (k * d ^ 5) := by field_simp
      _ ≤ 6 / (k * d ^ 5) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · simp [basis]; positivity

/-! ### Part 6: Diagonal-dominance inversion and positivity of `xSol` -/

private lemma abs_matM_sub_one_le {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (i j : Fin 5) :
    |matM p a0 a1 b0 b1 i j - (1 : Matrix (Fin 5) (Fin 5) ℝ) i j| ≤ epsTol p a0 a1 b0 b1 := by
  have h1 : matB0 p a0 a1 * matA0 p a0 a1 = 1 := matB0_mul_matA0 hp0 hp1 ha0 ha1
  have hdiff : matM p a0 a1 b0 b1 - 1 =
      matB0 p a0 a1 * (matA p a0 a1 (kParam p a0 a1 b0 b1) - matA0 p a0 a1) := by
    unfold matM
    rw [Matrix.mul_sub, h1]
  rw [show matM p a0 a1 b0 b1 i j - (1 : Matrix (Fin 5) (Fin 5) ℝ) i j =
      (matM p a0 a1 b0 b1 - 1) i j from rfl, hdiff, Matrix.mul_apply]
  have hk1 : 1 ≤ kParam p a0 a1 b0 b1 := kParam_ge_one p a0 a1 b0 b1
  have hd : 0 < dGap p a0 a1 := dGap_pos hp0 hp1 ha0 ha1
  have heps : 0 < epsTol p a0 a1 b0 b1 := epsTol_pos hp0 hp1 ha0 ha1 hb0 hb1
  have hbB : 0 < bBound p := bBound_pos hp0 hp1
  have hterm : ∀ r : Fin 5,
      |matB0 p a0 a1 i r * (matA p a0 a1 (kParam p a0 a1 b0 b1) r j - matA0 p a0 a1 r j)| ≤
        epsTol p a0 a1 b0 b1 / 5 := by
    intro r
    rw [abs_mul]
    have hb_le := abs_matB0_le hp0 hp1 ha0 ha1 i r
    have ha_le := abs_matA_sub_matA0 hp0 hp1 ha0 ha1 hk1 r j
    have hk_ge : 30 * bBound p / ((dGap p a0 a1) ^ 5 * epsTol p a0 a1 b0 b1) ≤
        kParam p a0 a1 b0 b1 := le_max_right _ _
    have ha_eps : 6 / (kParam p a0 a1 b0 b1 * (dGap p a0 a1) ^ 5) ≤
        epsTol p a0 a1 b0 b1 / (5 * bBound p) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 30 * bBound p ≤ kParam p a0 a1 b0 b1 * ((dGap p a0 a1) ^ 5 * epsTol p a0 a1 b0 b1) :=
        (div_le_iff₀ (by positivity)).mp hk_ge
      linarith
    calc |matB0 p a0 a1 i r| * |matA p a0 a1 (kParam p a0 a1 b0 b1) r j - matA0 p a0 a1 r j|
        ≤ bBound p * (epsTol p a0 a1 b0 b1 / (5 * bBound p)) :=
          mul_le_mul hb_le (ha_le.trans ha_eps) (abs_nonneg _) hbB.le
      _ = epsTol p a0 a1 b0 b1 / 5 := by field_simp
  calc |∑ r : Fin 5, matB0 p a0 a1 i r *
        (matA p a0 a1 (kParam p a0 a1 b0 b1) r j - matA0 p a0 a1 r j)|
      ≤ ∑ r : Fin 5, |matB0 p a0 a1 i r *
        (matA p a0 a1 (kParam p a0 a1 b0 b1) r j - matA0 p a0 a1 r j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin 5, epsTol p a0 a1 b0 b1 / 5 := Finset.sum_le_sum fun r _ => hterm r
    _ = epsTol p a0 a1 b0 b1 := by simp; ring

private lemma det_gt_half_of_near_one {M : Matrix (Fin 5) (Fin 5) ℝ}
    (hM : ∀ i j : Fin 5, |M i j - (1 : Matrix (Fin 5) (Fin 5) ℝ) i j| ≤ 1 / 1000) :
    (1 / 2 : ℝ) < M.det := by
  rw [Matrix.det_apply]
  have h1_mem : (1 : Equiv.Perm (Fin 5)) ∈ (Finset.univ : Finset (Equiv.Perm (Fin 5))) :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase Finset.univ _ h1_mem]
  have h_diag : (999 / 1000 : ℝ) ^ 5 ≤
      Equiv.Perm.sign (1 : Equiv.Perm (Fin 5)) • ∏ i : Fin 5, M ((1 : Equiv.Perm (Fin 5)) i) i := by
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    have hi : ∀ i : Fin 5, (999 / 1000 : ℝ) ≤ M i i := fun i => by
      have := (abs_le.mp (hM i i)).1
      simp only [Matrix.one_apply_eq] at this
      linarith
    calc (999 / 1000 : ℝ) ^ 5 = ∏ _i : Fin 5, (999 / 1000 : ℝ) := by
          rw [Finset.prod_const, Finset.card_fin]
      _ ≤ ∏ i : Fin 5, M i i := Finset.prod_le_prod (fun _ _ => by norm_num) (fun i _ => hi i)
  have h_off : ∀ σ ∈ (Finset.univ.erase (1 : Equiv.Perm (Fin 5))),
      -(((1 / 1000 : ℝ) ^ 2) * (1001 / 1000 : ℝ) ^ 3) ≤
        Equiv.Perm.sign σ • ∏ i : Fin 5, M (σ i) i := by
    intro σ hσ
    have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    obtain ⟨i1, hi1⟩ : ∃ i1 : Fin 5, σ i1 ≠ i1 := by
      by_contra hall
      push Not at hall
      exact hσ_ne (Equiv.ext hall)
    let i2 : Fin 5 := σ i1
    have hi2 : σ i2 ≠ i2 := fun heq => hi1 (σ.injective heq)
    have h12 : i1 ≠ i2 := hi1.symm
    let S2 : Finset (Fin 5) := {i1, i2}
    have hS2 : S2 ⊆ Finset.univ := Finset.subset_univ _
    have h_abs_all : ∀ i : Fin 5, |M (σ i) i| ≤ 1001 / 1000 := fun i => by
      have h := (abs_le.mp (hM (σ i) i)).2
      have hl := (abs_le.mp (hM (σ i) i)).1
      by_cases he : σ i = i
      · rw [he] at h hl ⊢; simp only [Matrix.one_apply_eq] at h hl
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [Matrix.one_apply_ne he] at h hl
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h_abs_1 : |M (σ i1) i1| ≤ 1 / 1000 := by
      have h := hM (σ i1) i1
      simpa [Matrix.one_apply_ne hi1] using h
    have h_abs_2 : |M (σ i2) i2| ≤ 1 / 1000 := by
      have h := hM (σ i2) i2
      simpa [Matrix.one_apply_ne hi2] using h
    have h_prod : |∏ i : Fin 5, M (σ i) i| ≤ (1 / 1000 : ℝ) ^ 2 * (1001 / 1000 : ℝ) ^ 3 := by
      rw [Finset.abs_prod, ← Finset.prod_sdiff hS2]
      have hS2_prod : ∏ i ∈ S2, |M (σ i) i| = |M (σ i1) i1| * |M (σ i2) i2| := by
        simp [S2, Finset.prod_pair h12]
      have h_rest_card : (Finset.univ \ S2).card = 3 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        simp [S2, Finset.card_pair h12]
      have h_rest_prod : ∏ i ∈ Finset.univ \ S2, |M (σ i) i| ≤ (1001 / 1000 : ℝ) ^ 3 := by
        calc ∏ i ∈ Finset.univ \ S2, |M (σ i) i|
            ≤ ∏ _i ∈ Finset.univ \ S2, (1001 / 1000 : ℝ) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h_abs_all i)
          _ = (1001 / 1000 : ℝ) ^ (Finset.univ \ S2).card := Finset.prod_const _
          _ = (1001 / 1000 : ℝ) ^ 3 := by rw [h_rest_card]
      rw [hS2_prod]
      calc (∏ i ∈ Finset.univ \ S2, |M (σ i) i|) * (|M (σ i1) i1| * |M (σ i2) i2|)
          ≤ (1001 / 1000 : ℝ) ^ 3 * ((1 / 1000 : ℝ) * (1 / 1000 : ℝ)) :=
            mul_le_mul h_rest_prod (mul_le_mul h_abs_1 h_abs_2 (abs_nonneg _) (by norm_num))
              (by positivity) (by positivity)
        _ = (1 / 1000 : ℝ) ^ 2 * (1001 / 1000 : ℝ) ^ 3 := by ring
    have h_sign : |Equiv.Perm.sign σ • ∏ i : Fin 5, M (σ i) i| =
        |∏ i : Fin 5, M (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact (abs_le.mp (h_sign ▸ h_prod)).1
  have h_sum_off : -(119 : ℝ) * ((1 / 1000 : ℝ) ^ 2 * (1001 / 1000 : ℝ) ^ 3) ≤
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 5)),
        Equiv.Perm.sign σ • ∏ i : Fin 5, M (σ i) i := by
    have hcard : (Finset.univ.erase (1 : Equiv.Perm (Fin 5))).card = 119 := by
      rw [Finset.card_erase_of_mem h1_mem, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num
    calc -(119 : ℝ) * ((1 / 1000 : ℝ) ^ 2 * (1001 / 1000 : ℝ) ^ 3)
        = ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 5)),
            -((1 / 1000 : ℝ) ^ 2 * (1001 / 1000 : ℝ) ^ 3) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum h_off
  linarith [show (1 / 2 : ℝ) < (999 / 1000 : ℝ) ^ 5 -
      119 * ((1 / 1000 : ℝ) ^ 2 * (1001 / 1000 : ℝ) ^ 3) by norm_num]

private lemma matM_det_gt_half {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    (1 / 2 : ℝ) < (matM p a0 a1 b0 b1).det := by
  refine det_gt_half_of_near_one fun i j => ?_
  exact (abs_matM_sub_one_le hp0 hp1 ha0 ha1 hb0 hb1 i j).trans (min_le_left _ _)

private lemma matA_mulVec_xSol {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    matA p a0 a1 (kParam p a0 a1 b0 b1) *ᵥ xSol p a0 a1 b0 b1 = rhsVec p a0 a1 b0 b1 := by
  set M := matM p a0 a1 b0 b1
  have hdet_pos : 0 < M.det := lt_trans (by norm_num) (matM_det_gt_half hp0 hp1 ha0 ha1 hb0 hb1)
  have hM_mul : M *ᵥ xSol p a0 a1 b0 b1 = matB0 p a0 a1 *ᵥ rhsVec p a0 a1 b0 b1 := by
    unfold xSol
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet_pos.ne', one_smul]
  calc matA p a0 a1 (kParam p a0 a1 b0 b1) *ᵥ xSol p a0 a1 b0 b1
      = (matA0 p a0 a1 * matB0 p a0 a1) *ᵥ
          (matA p a0 a1 (kParam p a0 a1 b0 b1) *ᵥ xSol p a0 a1 b0 b1) := by
        rw [matA0_mul_matB0 hp0 hp1 ha0 ha1, Matrix.one_mulVec]
    _ = matA0 p a0 a1 *ᵥ (M *ᵥ xSol p a0 a1 b0 b1) := by
        simp only [M, matM, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = matA0 p a0 a1 *ᵥ (matB0 p a0 a1 *ᵥ rhsVec p a0 a1 b0 b1) := by rw [hM_mul]
    _ = rhsVec p a0 a1 b0 b1 := by
        rw [Matrix.mulVec_mulVec, matA0_mul_matB0 hp0 hp1 ha0 ha1, Matrix.one_mulVec]

private lemma xSol_pos {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (i : Fin 5) : 0 < xSol p a0 a1 b0 b1 i := by
  set M := matM p a0 a1 b0 b1
  set y := yStar p a0 a1 b0 b1
  set x := xSol p a0 a1 b0 b1
  set eps := epsTol p a0 a1 b0 b1
  have hdet_pos : 0 < M.det := lt_trans (by norm_num) (matM_det_gt_half hp0 hp1 ha0 ha1 hb0 hb1)
  have hMx : M *ᵥ x = y := by
    have hM_mul : M *ᵥ x = matB0 p a0 a1 *ᵥ rhsVec p a0 a1 b0 b1 := by
      change M *ᵥ xSol p a0 a1 b0 b1 = _
      unfold xSol
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet_pos.ne', one_smul]
    rwa [matB0_mulVec_rhsVec hp0 hp1 ha0 ha1] at hM_mul
  have hy_le : ∀ j : Fin 5, y j ≤ yMax p a0 a1 b0 b1 := fun j => by
    fin_cases j <;> dsimp [y, yStar, yMax, vec5] <;> first
      | exact le_max_left _ _
      | exact (le_max_left _ _).trans (le_max_right _ _)
      | exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      | exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
          (le_max_right _ _)
      | exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          (le_max_right _ _)))
  have hy_ge : ∀ j : Fin 5, yMin p a0 a1 b0 b1 ≤ y j := fun j => by
    fin_cases j <;> dsimp [y, yStar, yMin, vec5] <;> first
      | exact min_le_left _ _
      | exact (min_le_right _ _).trans (min_le_left _ _)
      | exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      | exact (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
          (min_le_left _ _)
      | exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_right _ _)))
  have hy_pos : ∀ j : Fin 5, 0 < y j := fun j =>
    lt_of_lt_of_le (yMin_pos hp0 hp1 ha0 ha1 hb0 hb1) (hy_ge j)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun r => |x r|)
    ⟨0, Finset.mem_univ _⟩
  have heps_1 : eps ≤ 1 / 1000 := min_le_left _ _
  have heps_2 : eps ≤ yMin p a0 a1 b0 b1 / (20 * yMax p a0 a1 b0 b1) := min_le_right _ _
  have hx_row_err : ∀ r : Fin 5, |x r - y r| ≤ 5 * eps * |x i0| := fun r => by
    have hrow : y r = x r + ∑ j : Fin 5, (M r j - (1 : Matrix (Fin 5) (Fin 5) ℝ) r j) * x j := by
      have := congrFun hMx r
      simp only [Matrix.mulVec, dotProduct] at this
      rw [← this]
      have h1x : x r = ∑ j : Fin 5, (1 : Matrix (Fin 5) (Fin 5) ℝ) r j * x j := by
        simp [Matrix.one_apply]
      rw [h1x, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hdiff : x r - y r =
        -(∑ j : Fin 5, (M r j - (1 : Matrix (Fin 5) (Fin 5) ℝ) r j) * x j) := by linarith
    rw [hdiff, abs_neg]
    calc |∑ j : Fin 5, (M r j - (1 : Matrix (Fin 5) (Fin 5) ℝ) r j) * x j|
        ≤ ∑ j : Fin 5, |(M r j - (1 : Matrix (Fin 5) (Fin 5) ℝ) r j) * x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin 5, eps * |x i0| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_matM_sub_one_le hp0 hp1 ha0 ha1 hb0 hb1 r j)
            (hi0 j (Finset.mem_univ j)) (abs_nonneg _) (epsTol_pos hp0 hp1 ha0 ha1 hb0 hb1).le
      _ = 5 * eps * |x i0| := by simp; ring
  have hxmax : |x i0| ≤ 2 * yMax p a0 a1 b0 b1 := by
    have h0 := hx_row_err i0
    have hy0 : |y i0| ≤ yMax p a0 a1 b0 b1 := by
      rw [abs_of_pos (hy_pos i0)]; exact hy_le i0
    have hxi : |x i0| ≤ |y i0| + 5 * eps * |x i0| := by
      have := abs_add_le (x i0 - y i0) (y i0)
      rw [sub_add_cancel] at this
      linarith
    have h5e : 5 * eps ≤ 1 / 2 := by linarith
    nlinarith [abs_nonneg (x i0)]
  have herr_i := hx_row_err i
  have hYM_pos : 0 < yMax p a0 a1 b0 b1 :=
    lt_of_lt_of_le (yMin_pos hp0 hp1 ha0 ha1 hb0 hb1) (yMin_le_yMax p a0 a1 b0 b1)
  have h_bound : 5 * eps * |x i0| ≤ yMin p a0 a1 b0 b1 / 2 := by
    calc 5 * eps * |x i0| ≤ 5 * eps * (2 * yMax p a0 a1 b0 b1) :=
          mul_le_mul_of_nonneg_left hxmax
            (mul_nonneg (by norm_num) (epsTol_pos hp0 hp1 ha0 ha1 hb0 hb1).le)
      _ = 10 * yMax p a0 a1 b0 b1 * eps := by ring
      _ ≤ 10 * yMax p a0 a1 b0 b1 * (yMin p a0 a1 b0 b1 / (20 * yMax p a0 a1 b0 b1)) :=
          mul_le_mul_of_nonneg_left heps_2 (by positivity)
      _ = yMin p a0 a1 b0 b1 / 2 := by field_simp; ring
  have h_min_pos : 0 < yMin p a0 a1 b0 b1 := yMin_pos hp0 hp1 ha0 ha1 hb0 hb1
  have hxi_ge : yMin p a0 a1 b0 b1 / 2 ≤ x i := by
    have := (abs_le.mp (herr_i.trans h_bound)).1
    linarith [hy_ge i]
  linarith

private lemma weights_pos {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1)
    (j : Fin 5) : 0 < weights p a0 a1 b0 b1 j := by
  unfold weights
  have hx := xSol_pos hp0 hp1 ha0 ha1 hb0 hb1 j
  have hk := lt_of_lt_of_le zero_lt_one (kParam_ge_one p a0 a1 b0 b1)
  have hc2p : 0 < c2 p a0 a1 - p := sub_pos.mpr (c2_gt_p hp1 ha0 ha1)
  have hc3p : 0 < c3 p a0 a1 - p := by
    rw [c3_sub_p ha0 ha1]; have := sub_pos.mpr hp1; positivity
  have hpi := Real.pi_pos
  fin_cases j <;> dsimp [colScale, vec5] <;> positivity

/-! ### Part 7: Analyticity, derivatives, convexity/concavity, and continuity of `fFam` -/

private lemma fFam_analyticOnNhd (p a0 a1 b0 b1 : ℝ) :
    AnalyticOnNhd ℝ (fFam p a0 a1 b0 b1) Set.univ := by
  intro x _
  unfold fFam
  refine (analyticAt_const.mul analyticAt_id).add ?_
  exact Finset.analyticAt_sum (𝕜 := ℝ) (Finset.univ : Finset (Fin 5)) fun j _ =>
    analyticAt_const.mul (analyticAt_phi0 p (center p a0 a1 j) (kParam p a0 a1 b0 b1) x)

private lemma fFam_hasDerivAt (p a0 a1 b0 b1 x : ℝ) :
    HasDerivAt (fFam p a0 a1 b0 b1)
      (-a0 + ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        phi0D p (center p a0 a1 j) (kParam p a0 a1 b0 b1) x) x := by
  unfold fFam
  have hk : kParam p a0 a1 b0 b1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (kParam_ge_one p a0 a1 b0 b1)).ne'
  have h1 : HasDerivAt (fun t : ℝ => -a0 * t) (-a0) x := by
    simpa using (hasDerivAt_id x).const_mul (-a0)
  have h2 : HasDerivAt (fun t : ℝ => ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        phi0 p (center p a0 a1 j) (kParam p a0 a1 b0 b1) t)
      (∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        phi0D p (center p a0 a1 j) (kParam p a0 a1 b0 b1) x) x := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (hasDerivAt_phi0 p (center p a0 a1 j) (kParam p a0 a1 b0 b1) x hk).const_mul _
  exact h1.add h2

private lemma fFam_deriv_eq (p a0 a1 b0 b1 x : ℝ) :
    deriv (fFam p a0 a1 b0 b1) x =
      -a0 + ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        phi0D p (center p a0 a1 j) (kParam p a0 a1 b0 b1) x :=
  (fFam_hasDerivAt p a0 a1 b0 b1 x).deriv

private lemma fFam_hasDerivAt2 (p a0 a1 b0 b1 x : ℝ) :
    HasDerivAt (deriv (fFam p a0 a1 b0 b1))
      ((p - x) * ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        basis (center p a0 a1 j) (kParam p a0 a1 b0 b1) x) x := by
  have hfun : deriv (fFam p a0 a1 b0 b1) = fun t : ℝ =>
      -a0 + ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        phi0D p (center p a0 a1 j) (kParam p a0 a1 b0 b1) t :=
    funext (fFam_deriv_eq p a0 a1 b0 b1)
  rw [hfun]
  have hk : kParam p a0 a1 b0 b1 ≠ 0 := (lt_of_lt_of_le zero_lt_one (kParam_ge_one p a0 a1 b0 b1)).ne'
  have h2 : HasDerivAt (fun t : ℝ => ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        phi0D p (center p a0 a1 j) (kParam p a0 a1 b0 b1) t)
      (∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        ((p - x) * basis (center p a0 a1 j) (kParam p a0 a1 b0 b1) x)) x := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (hasDerivAt_phi0D p (center p a0 a1 j) (kParam p a0 a1 b0 b1) x hk).const_mul _
  have h1 := h2.const_add (-a0)
  refine h1.congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma fFam_properties {p a0 a1 b0 b1 : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (ha0 : 0 < a0) (ha1 : 0 < a1) (hb0 : 0 < b0) (hb1 : 0 < b1) :
    AnalyticOnNhd ℝ (fFam p a0 a1 b0 b1) Set.univ ∧
    fFam p a0 a1 b0 b1 0 = 0 ∧
    fFam p a0 a1 b0 b1 p = 0 ∧
    fFam p a0 a1 b0 b1 1 = 0 ∧
    ConvexOn ℝ (Set.Icc 0 p) (fFam p a0 a1 b0 b1) ∧
    ConcaveOn ℝ (Set.Icc p 1) (fFam p a0 a1 b0 b1) ∧
    deriv (fFam p a0 a1 b0 b1) 0 = -a0 ∧
    deriv (fFam p a0 a1 b0 b1) 1 = -a1 ∧
    deriv (deriv (fFam p a0 a1 b0 b1)) 0 = b0 ∧
    deriv (deriv (fFam p a0 a1 b0 b1)) 1 = -b1 := by
  have hAx := matA_mulVec_xSol hp0 hp1 ha0 ha1 hb0 hb1
  have hrow0 := congrFun hAx 0
  have hrow1 := congrFun hAx 1
  have hrow2 := congrFun hAx 2
  have hrow3 := congrFun hAx 3
  have hrow4 := congrFun hAx 4
  simp only [Matrix.mulVec, dotProduct, matA, Matrix.of_apply, rhsVec, vec5]
    at hrow0 hrow1 hrow2 hrow3 hrow4
  have hw_eq : ∀ j : Fin 5, colScale p a0 a1 (kParam p a0 a1 b0 b1) j * xSol p a0 a1 b0 b1 j =
      weights p a0 a1 b0 b1 j := fun _ => rfl
  have hsum0 : ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
      basis (center p a0 a1 j) (kParam p a0 a1 b0 b1) 0 = b0 / p :=
    (Finset.sum_congr rfl fun j _ => by unfold weights; ring).trans hrow0
  have hsum1 : ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
      phi0 p (center p a0 a1 j) (kParam p a0 a1 b0 b1) p = a0 * p :=
    (Finset.sum_congr rfl fun j _ => by unfold weights; ring).trans hrow1
  have hsum2 : ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
      phi0D p (center p a0 a1 j) (kParam p a0 a1 b0 b1) 1 = a0 - a1 :=
    (Finset.sum_congr rfl fun j _ => by unfold weights; ring).trans hrow2
  have hsum3 : ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
      phi0 p (center p a0 a1 j) (kParam p a0 a1 b0 b1) 1 = a0 :=
    (Finset.sum_congr rfl fun j _ => by unfold weights; ring).trans hrow3
  have hsum4 : ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
      basis (center p a0 a1 j) (kParam p a0 a1 b0 b1) 1 = b1 / (1 - p) :=
    (Finset.sum_congr rfl fun j _ => by unfold weights; ring).trans hrow4
  have han : AnalyticOnNhd ℝ (fFam p a0 a1 b0 b1) Set.univ := fFam_analyticOnNhd p a0 a1 b0 b1
  have hcont : Continuous (fFam p a0 a1 b0 b1) := han.continuous
  have hdiff1 : Differentiable ℝ (fFam p a0 a1 b0 b1) := fun x =>
    (fFam_hasDerivAt p a0 a1 b0 b1 x).differentiableAt
  have hdiff2 : Differentiable ℝ (deriv (fFam p a0 a1 b0 b1)) := fun x =>
    (fFam_hasDerivAt2 p a0 a1 b0 b1 x).differentiableAt
  have hf2_eq : ∀ x : ℝ, deriv (deriv (fFam p a0 a1 b0 b1)) x =
      (p - x) * ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
        basis (center p a0 a1 j) (kParam p a0 a1 b0 b1) x := fun x =>
    (fFam_hasDerivAt2 p a0 a1 b0 b1 x).deriv
  have hh_nonneg : ∀ x : ℝ, 0 ≤ ∑ j : Fin 5, weights p a0 a1 b0 b1 j *
      basis (center p a0 a1 j) (kParam p a0 a1 b0 b1) x := fun x =>
    Finset.sum_nonneg fun j _ => mul_nonneg
      (weights_pos hp0 hp1 ha0 ha1 hb0 hb1 j).le (basis_pos _ _ _).le
  refine ⟨han, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [fFam, phi0]
  · unfold fFam; rw [hsum1]; ring
  · unfold fFam; rw [hsum3]; ring
  · refine convexOn_of_deriv2_nonneg (convex_Icc 0 p) hcont.continuousOn
      hdiff1.differentiableOn hdiff2.differentiableOn fun x hx => ?_
    change 0 ≤ deriv (deriv (fFam p a0 a1 b0 b1)) x
    rw [hf2_eq]
    exact mul_nonneg (sub_nonneg.mpr (interior_subset hx).2) (hh_nonneg x)
  · refine concaveOn_of_deriv2_nonpos (convex_Icc p 1) hcont.continuousOn
      hdiff1.differentiableOn hdiff2.differentiableOn fun x hx => ?_
    change deriv (deriv (fFam p a0 a1 b0 b1)) x ≤ 0
    rw [hf2_eq]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx).1) (hh_nonneg x)
  · rw [fFam_deriv_eq]; simp [phi0D]
  · rw [fFam_deriv_eq, hsum2]; ring
  · rw [hf2_eq, hsum0, sub_zero]; field_simp
  · rw [hf2_eq, hsum4]; have : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'; field_simp; ring

private lemma continuousOn_det_5 {α : Type*} [TopologicalSpace α] {S : Set α}
    (N : α → Matrix (Fin 5) (Fin 5) ℝ)
    (hN : ∀ i j : Fin 5, ContinuousOn (fun q => N q i j) S) :
    ContinuousOn (fun q => (N q).det) S := by
  have h_eq : (fun q => (N q).det) =
      fun q => ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 5, N q (σ i) i := by
    ext q
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [h_eq]
  refine continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul ?_
  exact continuousOn_finsetProd _ fun i _ => hN (σ i) i

private lemma fFam_continuousOn :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
        fFam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ
        Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  let S : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) ×ˢ Set.univ
  have hp : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.1) S := continuous_fst.continuousOn
  have ha0 : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.2.1) S :=
    (continuous_fst.comp continuous_snd).continuousOn
  have ha1 : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.1) S :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hb0 : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.2.1) S :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).continuousOn
  have hb1 : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.2.2.1) S :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).continuousOn
  have hx : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => q.2.2.2.2.2) S :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp continuous_snd)))).continuousOn
  have hq : ∀ q ∈ S,
      0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2.1 ∧ 0 < q.2.2.2.2.1 := by
    intro q hqs
    rcases hqs with ⟨⟨hp0, hp1⟩, ha0p, ha1p, hb0p, hb1p, -⟩
    exact ⟨hp0, hp1, ha0p, ha1p, hb0p, hb1p⟩
  have h1p_ne : ∀ q ∈ S, 1 - q.1 ≠ 0 := fun q hqs => (sub_pos.mpr (hq q hqs).2.1).ne'
  have hp_ne : ∀ q ∈ S, q.1 ≠ 0 := fun q hqs => (hq q hqs).1.ne'
  have hsum_ne : ∀ q ∈ S, 2 * (q.2.1 + q.2.2.1) ≠ 0 := fun q hqs =>
    by linarith [(hq q hqs).2.2.1, (hq q hqs).2.2.2.1]
  have hc1_cont : ContinuousOn (fun q => c1 q.1) S := hp.div_const 2
  have hc2_cont : ContinuousOn (fun q => c2 q.1 q.2.1 q.2.2.1) S :=
    hp.add (((continuousOn_const.sub hp).mul ha1).div ((ha0.add ha1).const_mul 2) hsum_ne)
  have hc3_cont : ContinuousOn (fun q => c3 q.1 q.2.1 q.2.2.1) S :=
    ((hp.add continuousOn_const).div_const 2).add
      (((continuousOn_const.sub hp).mul ha1).div ((ha0.add ha1).const_mul 2) hsum_ne)
  have hcenter_cont : ∀ j : Fin 5, ContinuousOn (fun q => center q.1 q.2.1 q.2.2.1 j) S := by
    intro j; fin_cases j <;> dsimp [center, vec5]
    · exact continuousOn_const
    · exact hc1_cont
    · exact hc2_cont
    · exact hc3_cont
    · exact continuousOn_const
  have cmin : ∀ {f g : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ},
      ContinuousOn f S → ContinuousOn g S → ContinuousOn (fun q => min (f q) (g q)) S :=
    fun hf hg q hq' => (hf q hq').min (hg q hq')
  have cmax : ∀ {f g : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ},
      ContinuousOn f S → ContinuousOn g S → ContinuousOn (fun q => max (f q) (g q)) S :=
    fun hf hg q hq' => (hf q hq').max (hg q hq')
  have hd_cont : ContinuousOn (fun q => dGap q.1 q.2.1 q.2.2.1) S :=
    cmin (hp.div_const 2) (cmin (hc2_cont.sub hp) (continuousOn_const.sub hc3_cont))
  have hym_cont : ContinuousOn (fun q => yMin q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) S :=
    cmin (hb0.div hp hp_ne) (cmin ((ha0.const_mul 4).div hp hp_ne)
      (cmin ha0 (cmin ha1 (hb1.div (continuousOn_const.sub hp) h1p_ne))))
  have hyM_cont : ContinuousOn (fun q => yMax q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) S :=
    cmax (hb0.div hp hp_ne) (cmax ((ha0.const_mul 4).div hp hp_ne)
      (cmax ha0 (cmax ha1 (hb1.div (continuousOn_const.sub hp) h1p_ne))))
  have heps_cont : ContinuousOn (fun q => epsTol q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) S :=
    cmin continuousOn_const (hym_cont.div (hyM_cont.const_mul 20) fun q hqs => by
      have hm := yMin_pos (hq q hqs).1 (hq q hqs).2.1 (hq q hqs).2.2.1 (hq q hqs).2.2.2.1
        (hq q hqs).2.2.2.2.1 (hq q hqs).2.2.2.2.2
      have hM := lt_of_lt_of_le hm (yMin_le_yMax _ _ _ _ _)
      positivity)
  have hbB_cont : ContinuousOn (fun q => bBound q.1) S :=
    continuousOn_const.div ((hp.pow 2).mul (continuousOn_const.sub hp)) fun q hqs => by
      have := sub_pos.mpr (hq q hqs).2.1
      have := (hq q hqs).1
      positivity
  have hk_cont : ContinuousOn (fun q => kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) S :=
    cmax continuousOn_const ((hbB_cont.const_mul 30).div ((hd_cont.pow 5).mul heps_cont)
      fun q hqs => by
        have hd := dGap_pos (hq q hqs).1 (hq q hqs).2.1 (hq q hqs).2.2.1 (hq q hqs).2.2.2.1
        have he := epsTol_pos (hq q hqs).1 (hq q hqs).2.1 (hq q hqs).2.2.1 (hq q hqs).2.2.2.1
          (hq q hqs).2.2.2.2.1 (hq q hqs).2.2.2.2.2
        positivity)
  have hk_ne : ∀ q ∈ S, kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 ≠ 0 := fun q _ =>
    (lt_of_lt_of_le zero_lt_one (kParam_ge_one _ _ _ _ _)).ne'
  have hcol_cont : ∀ j : Fin 5,
      ContinuousOn (fun q => colScale q.1 q.2.1 q.2.2.1
        (kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) j) S := by
    intro j; fin_cases j <;> dsimp [colScale, vec5]
    · exact continuousOn_const
    · exact (hk_cont.const_mul 2).div_const Real.pi
    · exact (hk_cont.const_mul 2).div ((hc2_cont.sub hp).const_mul Real.pi) fun q hqs => by
        have := sub_pos.mpr (c2_gt_p (hq q hqs).2.1 (hq q hqs).2.2.1 (hq q hqs).2.2.2.1)
        exact mul_ne_zero Real.pi_ne_zero this.ne'
    · exact (hk_cont.const_mul 2).div ((hc3_cont.sub hp).const_mul Real.pi) fun q hqs => by
        have h1p := sub_pos.mpr (hq q hqs).2.1
        have ha0p := (hq q hqs).2.2.1
        have ha1p := (hq q hqs).2.2.2.1
        rw [c3_sub_p ha0p ha1p]
        exact mul_ne_zero Real.pi_ne_zero (by positivity)
    · exact continuousOn_const
  have hbasis_cont : ∀ (c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ),
      ContinuousOn c S → ContinuousOn y S →
      ContinuousOn (fun q => basis (c q) (kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) (y q)) S := by
    intro c y hc hy
    unfold basis
    refine continuousOn_const.div
      (((continuousOn_const.add ((hk_cont.pow 2).mul ((hy.sub hc).pow 2))).pow 2)) fun q _ => by
        positivity
  have hphi_cont : ∀ (c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ),
      ContinuousOn c S → ContinuousOn y S →
      ContinuousOn (fun q => phi q.1 (c q) (kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) (y q)) S := by
    intro c y hc hy
    unfold phi
    have h1 := ((hp.sub hc).mul (hy.sub hc)).add
      ((continuousOn_const (c := (1 : ℝ))).div (hk_cont.pow 2)
        fun q hqs => pow_ne_zero 2 (hk_ne q hqs))
    have h2 := Real.continuous_arctan.continuousOn.comp (hk_cont.mul (hy.sub hc)) (Set.mapsTo_univ _ _)
    exact (h1.mul h2).div (hk_cont.const_mul 2) fun q hqs => mul_ne_zero two_ne_zero (hk_ne q hqs)
  have hphiD_cont : ∀ (c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ),
      ContinuousOn c S → ContinuousOn y S →
      ContinuousOn (fun q => phiD q.1 (c q) (kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) (y q)) S := by
    intro c y hc hy
    unfold phiD
    have h2 := Real.continuous_arctan.continuousOn.comp (hk_cont.mul (hy.sub hc)) (Set.mapsTo_univ _ _)
    have ht1 := ((hp.sub hc).mul h2).div (hk_cont.const_mul 2)
      fun q hqs => mul_ne_zero two_ne_zero (hk_ne q hqs)
    have hnum := ((hp.sub hc).mul (hy.sub hc)).add
      ((continuousOn_const (c := (1 : ℝ))).div (hk_cont.pow 2)
        fun q hqs => pow_ne_zero 2 (hk_ne q hqs))
    have ht2 := hnum.div
      (((continuousOn_const (c := (1 : ℝ))).add ((hk_cont.pow 2).mul ((hy.sub hc).pow 2))).const_mul 2)
      fun q _ => mul_ne_zero two_ne_zero
        (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
    exact ht1.add ht2
  have hphi0_cont : ∀ (c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ),
      ContinuousOn c S → ContinuousOn y S →
      ContinuousOn (fun q => phi0 q.1 (c q) (kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) (y q)) S := by
    intro c y hc hy
    unfold phi0
    exact ((hphi_cont c y hc hy).sub (hphi_cont c _ hc continuousOn_const)).sub
      ((hphiD_cont c _ hc continuousOn_const).mul hy)
  have hphi0D_cont : ∀ (c : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ),
      ContinuousOn c S → ContinuousOn y S →
      ContinuousOn (fun q => phi0D q.1 (c q) (kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) (y q)) S := by
    intro c y hc hy
    unfold phi0D
    exact (hphiD_cont c y hc hy).sub (hphiD_cont c _ hc continuousOn_const)
  have hA_cont : ∀ i j : Fin 5,
      ContinuousOn (fun q => matA q.1 q.2.1 q.2.2.1
        (kParam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) i j) S := by
    intro i j
    fin_cases i <;> simp [matA]
    · exact (hcol_cont j).mul (hbasis_cont _ _ (hcenter_cont j) continuousOn_const)
    · exact (hcol_cont j).mul (hphi0_cont _ _ (hcenter_cont j) hp)
    · exact (hcol_cont j).mul (hphi0D_cont _ _ (hcenter_cont j) continuousOn_const)
    · exact (hcol_cont j).mul (hphi0_cont _ _ (hcenter_cont j) continuousOn_const)
    · exact (hcol_cont j).mul (hbasis_cont _ _ (hcenter_cont j) continuousOn_const)
  have hB0_cont : ∀ i j : Fin 5, ContinuousOn (fun q => matB0 q.1 q.2.1 q.2.2.1 i j) S := by
    intro i j
    have hdelta_cont : ContinuousOn (fun q => c3 q.1 q.2.1 q.2.2.1 - c2 q.1 q.2.1 q.2.2.1) S :=
      hc3_cont.sub hc2_cont
    have hdelta_ne : ∀ q ∈ S, c3 q.1 q.2.1 q.2.2.1 - c2 q.1 q.2.1 q.2.2.1 ≠ 0 := fun q hqs => by
      rw [c3_sub_c2 (hq q hqs).2.2.1 (hq q hqs).2.2.2.1]
      exact div_ne_zero (h1p_ne q hqs) two_ne_zero
    fin_cases i <;> fin_cases j <;> dsimp [matB0, vec5]
    all_goals first
      | exact continuousOn_const
      | exact continuousOn_const.div (hp.pow 2) (fun q hqs => pow_ne_zero 2 (hp_ne q hqs))
      | exact (continuousOn_const.div hdelta_cont hdelta_ne)
      | exact ((continuousOn_const.neg).div hdelta_cont hdelta_ne)
      | exact ((continuousOn_const.sub hc3_cont).div hdelta_cont hdelta_ne)
      | exact (((continuousOn_const.sub hc2_cont).neg).div hdelta_cont hdelta_ne)
      | exact (((continuousOn_const.div (hp.pow 2) fun q hqs => pow_ne_zero 2 (hp_ne q hqs)).mul
          (((continuousOn_const.sub (hp.div_const 2)).mul (hp.div_const 2)).sub
            ((hp.div_const 2).mul (continuousOn_const.sub hc3_cont))))).div
          hdelta_cont hdelta_ne
      | exact (((continuousOn_const.div (hp.pow 2) fun q hqs => pow_ne_zero 2 (hp_ne q hqs)).mul
          (((hp.div_const 2).mul (continuousOn_const.sub hc2_cont)).sub
            ((continuousOn_const.sub (hp.div_const 2)).mul (hp.div_const 2))))).div
          hdelta_cont hdelta_ne
  have hM_cont : ∀ i j : Fin 5,
      ContinuousOn (fun q => matM q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 i j) S := by
    intro i j
    simp only [matM, Matrix.mul_apply]
    exact continuousOn_finsetSum _ fun r _ => (hB0_cont i r).mul (hA_cont r j)
  have hdet_cont :
      ContinuousOn (fun q => (matM q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1).det) S :=
    continuousOn_det_5 _ hM_cont
  have hadj_cont : ∀ i j : Fin 5,
      ContinuousOn (fun q => (matM q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1).adjugate i j) S := by
    intro i j
    have h_eq : (fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
          (matM q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1).adjugate i j) =
        fun q : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
          ((matM q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1).updateRow j
            (Pi.single i 1)).det := by
      ext q
      exact Matrix.adjugate_apply _ i j
    rw [h_eq]
    refine continuousOn_det_5 _ fun r s => ?_
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact continuousOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hM_cont r s
  have hrhs_cont : ∀ j : Fin 5,
      ContinuousOn (fun q => rhsVec q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 j) S := by
    intro j; fin_cases j <;> dsimp [rhsVec, vec5]
    · exact hb0.div hp hp_ne
    · exact ha0.mul hp
    · exact ha0.sub ha1
    · exact ha0
    · exact hb1.div (continuousOn_const.sub hp) h1p_ne
  have hxSol_cont : ∀ i : Fin 5,
      ContinuousOn (fun q => xSol q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 i) S := by
    intro i
    simp only [xSol, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine (hdet_cont.inv₀ fun q hqs => ?_).mul ?_
    · exact (lt_trans (by norm_num) (matM_det_gt_half (hq q hqs).1 (hq q hqs).2.1
        (hq q hqs).2.2.1 (hq q hqs).2.2.2.1 (hq q hqs).2.2.2.2.1 (hq q hqs).2.2.2.2.2)).ne'
    · exact continuousOn_finsetSum _ fun j _ =>
        (hadj_cont i j).mul (continuousOn_finsetSum _ fun r _ => (hB0_cont j r).mul (hrhs_cont r))
  have hw_cont : ∀ j : Fin 5,
      ContinuousOn (fun q => weights q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 j) S := by
    intro j
    exact (hcol_cont j).mul (hxSol_cont j)
  unfold fFam
  refine (ha0.neg.mul hx).add ?_
  exact continuousOn_finsetSum _ fun j _ => (hw_cont j).mul (hphi0_cont _ _ (hcenter_cont j) hx)

end OMA.P358395

open OMA.P358395 OMA.S_mo_358395 in
theorem OMA.solution : type_of% @OMA.S_mo_358395.main := by
  refine ⟨fFam, ?_, fFam_continuousOn⟩
  intro p a0 a1 b0 b1 hp0 hp1 ha0 ha1 hb0 hb1
  exact fFam_properties hp0 hp1 ha0 ha1 hb0 hb1
