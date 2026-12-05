import OMAStatements.S_mo_267356

open OMA.S_mo_267356

private noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

private lemma ζ_ne_zero : ζ ≠ 0 := Complex.exp_ne_zero _

private lemma ζ_pow_two : ζ ^ 2 = Complex.exp (4 * Real.pi * Complex.I / 8) := by
  simp only [ζ, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma ζ_pow_three : ζ ^ 3 = Complex.exp (6 * Real.pi * Complex.I / 8) := by
  simp only [ζ, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma ζ_pow_five : ζ ^ 5 = Complex.exp (10 * Real.pi * Complex.I / 8) := by
  simp only [ζ, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma ζ_pow_eight : ζ ^ 8 = 1 := by
  have h : ζ ^ 8 = Complex.exp (2 * Real.pi * Complex.I) := by
    simp only [ζ, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

private lemma linear_ne_zero {z : ℂ} (hz : 0 < z.im) (a b : ℝ) (ha : a ≠ 0) :
    (a : ℂ) * z + (b : ℂ) ≠ 0 := by
  intro h
  have him : ((a : ℂ) * z + (b : ℂ)).im = 0 := by rw [h]; simp
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero] at him
  exact mul_ne_zero ha (ne_of_gt hz) him

private lemma im_div_linear {z : ℂ} (hz : 0 < z.im) (c : ℝ) :
    0 < (z / ((c : ℂ) * z + 1)).im := by
  have hne : (c : ℂ) * z + 1 ≠ 0 := by
    by_cases hc : c = 0
    · simp [hc]
    · simpa using linear_ne_zero hz c 1 hc
  rw [Complex.div_im]
  have hnum : z.im * ((c : ℂ) * z + 1).re - z.re * ((c : ℂ) * z + 1).im = z.im := by
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    ring
  rw [← sub_div, hnum]
  exact div_pos hz (Complex.normSq_pos.mpr hne)

private lemma im_T {z : ℂ} (hz : 0 < z.im) : 0 < (z + 1).im := by
  simpa using hz

private lemma im_Tinv {z : ℂ} (hz : 0 < z.im) : 0 < (z - 1).im := by
  simpa using hz

private lemma im_R {z : ℂ} (hz : 0 < z.im) : 0 < (z / (4 * z + 1)).im := by
  simpa using im_div_linear hz 4

private lemma im_Rinv {z : ℂ} (hz : 0 < z.im) : 0 < (z / (-4 * z + 1)).im := by
  simpa using im_div_linear hz (-4)

private lemma f_Tinv {f : ℂ → ℂ}
    (hT : ∀ z : ℂ, 0 < z.im → f (z + 1) = ζ * f z)
    {z : ℂ} (hz : 0 < z.im) :
    f (z - 1) = ζ⁻¹ * f z := by
  have h := hT (z - 1) (im_Tinv hz)
  rw [sub_add_cancel] at h
  rw [h, inv_mul_cancel_left₀ ζ_ne_zero]

private lemma f_Rinv {f : ℂ → ℂ}
    (hR : ∀ z : ℂ, 0 < z.im → f (z / (4 * z + 1)) = ζ * f z)
    {z : ℂ} (hz : 0 < z.im) :
    f (z / (-4 * z + 1)) = ζ⁻¹ * f z := by
  set u := z / (-4 * z + 1)
  have hu : 0 < u.im := im_Rinv hz
  have hden : -4 * z + 1 ≠ 0 := by simpa using linear_ne_zero hz (-4) 1 (by norm_num)
  have hRu : u / (4 * u + 1) = z := by
    have h1 : 4 * u + 1 = 1 / (-4 * z + 1) := by
      dsimp only [u]
      rw [mul_div_assoc', div_add_one hden]
      congr 1; ring
    rw [h1]
    dsimp only [u]
    rw [div_div_div_cancel_right₀ hden, div_one]
  have h := hR u hu
  rw [hRu] at h
  rw [h, inv_mul_cancel_left₀ ζ_ne_zero]

private lemma f_S {f : ℂ → ℂ}
    (hT : ∀ z : ℂ, 0 < z.im → f (z + 1) = ζ * f z)
    (hR : ∀ z : ℂ, 0 < z.im → f (z / (4 * z + 1)) = ζ * f z)
    {z : ℂ} (hz : 0 < z.im) :
    f ((z - 1) / (4 * z - 3)) = f z := by
  have h1 : (z - 1) / (4 * z - 3) = (z - 1) / (4 * (z - 1) + 1) := by ring
  rw [h1, hR (z - 1) (im_Tinv hz), f_Tinv hT hz, mul_inv_cancel_left₀ ζ_ne_zero]

private lemma im_S {z : ℂ} (hz : 0 < z.im) : 0 < ((z - 1) / (4 * z - 3)).im := by
  have h1 : (z - 1) / (4 * z - 3) = (z - 1) / (4 * (z - 1) + 1) := by ring
  rw [h1]
  exact im_R (im_Tinv hz)

private lemma R_div {z c : ℂ} (h1 : c * z + 1 ≠ 0) :
    (z / (c * z + 1)) / (4 * (z / (c * z + 1)) + 1) = z / ((c + 4) * z + 1) := by
  have hden : 4 * (z / (c * z + 1)) + 1 = ((c + 4) * z + 1) / (c * z + 1) := by
    rw [mul_div_assoc', div_add_one h1]
    congr 1; ring
  rw [hden, div_div_div_cancel_right₀ h1]

private lemma S_mobius {a b c d z : ℂ} (h1 : c * z + d ≠ 0) :
    ((a * z + b) / (c * z + d) - 1) / (4 * ((a * z + b) / (c * z + d)) - 3) =
      ((a - c) * z + (b - d)) / ((4 * a - 3 * c) * z + (4 * b - 3 * d)) := by
  have hnum : (a * z + b) / (c * z + d) - 1 = ((a - c) * z + (b - d)) / (c * z + d) := by
    rw [div_sub_one h1]
    congr 1; ring
  have hden : 4 * ((a * z + b) / (c * z + d)) - 3 =
      ((4 * a - 3 * c) * z + (4 * b - 3 * d)) / (c * z + d) := by
    rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]
    ring
  rw [hnum, hden, div_div_div_cancel_right₀ h1]

theorem OMA.solution : type_of% @OMA.S_mo_267356.main := by
  intro f hT hR z hz
  change ∀ z : ℂ, 0 < z.im → f (z + 1) = ζ * f z at hT
  change ∀ z : ℂ, 0 < z.im → f (z / (4 * z + 1)) = ζ * f z at hR
  have hz3 : 0 < (3 * z).im := by
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) hz
  have hz_div3 : 0 < (z / 3).im := by
    have : (z / 3).im = z.im / 3 := by
      rw [div_eq_mul_inv]
      simp [Complex.mul_im, div_eq_mul_inv]
    rw [this]; positivity
  have hz1_div3 : 0 < ((z + 1) / 3).im := by
    have : ((z + 1) / 3).im = z.im / 3 := by
      rw [div_eq_mul_inv]
      simp [Complex.mul_im, div_eq_mul_inv]
    rw [this]; positivity
  have hz2_div3 : 0 < ((z + 2) / 3).im := by
    have : ((z + 2) / 3).im = z.im / 3 := by
      rw [div_eq_mul_inv]
      simp [Complex.mul_im, div_eq_mul_inv]
    rw [this]; positivity
  have hζ8 : ζ ^ 8 = 1 := ζ_pow_eight
  constructor
  · -- Part 1: heckeG f (z + 1) = ζ^3 * heckeG f z
    simp only [heckeG, ← ζ_pow_two, ← ζ_pow_three, ← ζ_pow_five]
    have h1 : f (3 * (z + 1)) = ζ ^ 3 * f (3 * z) := by
      have eq1 : 3 * (z + 1) = ((3 * z + 1) + 1) + 1 := by ring
      rw [eq1, hT _ (im_T (im_T hz3)), hT _ (im_T hz3), hT _ hz3]
      ring
    have h2 : f (((z + 1) + 1) / 3) = f ((z + 2) / 3) := by congr 1; ring
    have h3 : f (((z + 1) + 2) / 3) = ζ * f (z / 3) := by
      have eq3 : ((z + 1) + 2) / 3 = z / 3 + 1 := by ring
      rw [eq3, hT _ hz_div3]
    rw [h1, h2, h3]
    calc
      ζ ^ 3 * f (3 * z) + f ((z + 1) / 3) + ζ ^ 5 * f ((z + 2) / 3) + ζ ^ 2 * (ζ * f (z / 3))
          = ζ ^ 3 * f (3 * z) + ζ ^ 8 * f ((z + 1) / 3) + ζ ^ 5 * f ((z + 2) / 3) +
              ζ ^ 2 * (ζ * f (z / 3)) := by rw [hζ8, one_mul]
      _ = ζ ^ 3 * (f (3 * z) + f (z / 3) + ζ ^ 5 * f ((z + 1) / 3) + ζ ^ 2 * f ((z + 2) / 3)) := by
          ring
  · -- Part 2: heckeG f (z / (4 * z + 1)) = ζ^3 * heckeG f z
    simp only [heckeG, ← ζ_pow_two, ← ζ_pow_three, ← ζ_pow_five]
    set w := z / (4 * z + 1)
    have hden4 : 4 * z + 1 ≠ 0 := by simpa using linear_ne_zero hz 4 1 (by norm_num)
    -- Term 1: f (3 * w) = f ((z + 1) / 3)
    have hterm1 : f (3 * w) = f ((z + 1) / 3) := by
      set u := (z + 1) / 3
      have hu : 0 < u.im := hz1_div3
      have hden_eq : -4 * u + 1 = -(4 * z + 1) / 3 := by dsimp only [u]; ring
      have heq : 3 * w = u / (-4 * u + 1) + 1 := by
        rw [hden_eq]
        dsimp only [w, u]
        rw [div_div_div_cancel_right₀ (by norm_num : (3 : ℂ) ≠ 0)]
        apply mul_right_cancel₀ hden4
        rw [mul_assoc, div_mul_cancel₀ _ hden4, add_mul, div_neg, neg_mul,
          div_mul_cancel₀ _ hden4]
        ring
      rw [heq, hT _ (im_Rinv hu), f_Rinv hR hu, mul_inv_cancel_left₀ ζ_ne_zero]
    -- Term 2: f (w / 3) = ζ ^ 3 * f (z / 3)
    have hterm2 : f (w / 3) = ζ ^ 3 * f (z / 3) := by
      set u0 := z / 3
      have hu0 : 0 < u0.im := hz_div3
      set u1 := u0 / (4 * u0 + 1)
      have hu1 : 0 < u1.im := im_R hu0
      set u2 := u1 / (4 * u1 + 1)
      have hu2 : 0 < u2.im := im_R hu1
      set u3 := u2 / (4 * u2 + 1)
      have hd1 : 4 * u0 + 1 ≠ 0 := by simpa using linear_ne_zero hu0 4 1 (by norm_num)
      have hd2 : 8 * u0 + 1 ≠ 0 := by simpa using linear_ne_zero hu0 8 1 (by norm_num)
      have hu2_eq : u2 = u0 / (8 * u0 + 1) := by
        dsimp only [u2, u1]
        simpa [show (4 : ℂ) + 4 = 8 by norm_num] using R_div hd1
      have hu3_eq : u3 = u0 / (12 * u0 + 1) := by
        dsimp only [u3]
        rw [hu2_eq]
        simpa [show (8 : ℂ) + 4 = 12 by norm_num] using R_div hd2
      have heq : w / 3 = u3 := by
        rw [hu3_eq]
        dsimp only [w, u0]
        rw [div_right_comm]
        congr 1; ring
      rw [heq]
      dsimp only [u3, u2, u1]
      rw [hR _ hu2, hR _ hu1, hR _ hu0]
      ring
    -- Term 3: f ((w + 1) / 3) = f ((z + 2) / 3)
    have hterm3 : f ((w + 1) / 3) = f ((z + 2) / 3) := by
      set u0 := (z + 2) / 3
      have hu0 : 0 < u0.im := hz2_div3
      set u1 := (u0 - 1) / (4 * u0 - 3)
      have hu1 : 0 < u1.im := im_S hu0
      set u2 := (u1 - 1) / (4 * u1 - 3)
      have hu2 : 0 < u2.im := im_S hu1
      set u3 := (u2 - 1) / (4 * u2 - 3)
      have hd1 : (4 : ℂ) * u0 + (-3 : ℂ) ≠ 0 := by
        simpa using linear_ne_zero hu0 4 (-3) (by norm_num)
      have hd2 : (-8 : ℂ) * u0 + (5 : ℂ) ≠ 0 := by
        simpa using linear_ne_zero hu0 (-8) 5 (by norm_num)
      have hu1_eq : u1 = (1 * u0 + (-1)) / (4 * u0 + (-3)) := by dsimp only [u1]; ring
      have hu2_eq : u2 = (-3 * u0 + 2) / (-8 * u0 + 5) := by
        dsimp only [u2]
        rw [hu1_eq, S_mobius hd1]
        ring
      have hu3_eq : u3 = (5 * u0 + (-3)) / (12 * u0 + (-7)) := by
        dsimp only [u3]
        rw [hu2_eq, S_mobius hd2]
        ring
      have heq : (w + 1) / 3 = u3 := by
        rw [hu3_eq]
        have hnum : 5 * u0 + (-3) = (5 * z + 1) / 3 := by dsimp only [u0]; ring
        have hden : 12 * u0 + (-7) = 4 * z + 1 := by dsimp only [u0]; ring
        rw [hnum, hden]
        dsimp only [w]
        rw [div_add_one hden4, div_right_comm]
        congr 1; ring
      rw [heq]
      dsimp only [u3, u2, u1]
      rw [f_S hT hR hu2, f_S hT hR hu1, f_S hT hR hu0]
    -- Term 4: f ((w + 2) / 3) = ζ * f (3 * z)
    have hterm4 : f ((w + 2) / 3) = ζ * f (3 * z) := by
      set u0 := 3 * z
      have hu0 : 0 < u0.im := hz3
      set u1 := u0 + 1
      have hu1 : 0 < u1.im := im_T hu0
      set u2 := u1 / (-4 * u1 + 1)
      have hu2 : 0 < u2.im := im_Rinv hu1
      have hd2 : -4 * u1 + 1 = -3 * (4 * z + 1) := by dsimp only [u1, u0]; ring
      have hne3 : -3 * (4 * z + 1) ≠ 0 := mul_ne_zero (by norm_num) hden4
      have heq : (w + 2) / 3 = u2 + 1 := by
        dsimp only [w, u2]
        rw [hd2, div_add_one hne3]
        have hlhs : z / (4 * z + 1) + 2 = (9 * z + 2) / (4 * z + 1) := by
          rw [eq_div_iff hden4, add_mul, div_mul_cancel₀ _ hden4]
          ring
        rw [hlhs, div_div, div_eq_div_iff (mul_ne_zero hden4 (by norm_num)) hne3]
        dsimp only [u1, u0]; ring
      rw [heq]
      dsimp only [u2, u1]
      rw [hT _ hu2, f_Rinv hR hu1, hT _ hu0]
      rw [mul_inv_cancel_left₀ ζ_ne_zero]
    rw [hterm1, hterm2, hterm3, hterm4]
    calc
      f ((z + 1) / 3) + ζ ^ 3 * f (z / 3) + ζ ^ 5 * f ((z + 2) / 3) + ζ ^ 2 * (ζ * f (3 * z))
          = ζ ^ 8 * f ((z + 1) / 3) + ζ ^ 3 * f (z / 3) + ζ ^ 5 * f ((z + 2) / 3) +
              ζ ^ 2 * (ζ * f (3 * z)) := by rw [hζ8, one_mul]
      _ = ζ ^ 3 * (f (3 * z) + f (z / 3) + ζ ^ 5 * f ((z + 1) / 3) + ζ ^ 2 * f ((z + 2) / 3)) := by
          ring
