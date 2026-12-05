import OMAStatements.S_mo_408739

open OMA.S_mo_408739

private theorem length_of_sq (v : ℝ × ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : v.1 ^ 2 + v.2 ^ 2 = r ^ 2) : stepLength v = r := by
  unfold stepLength
  rw [h, Real.sqrt_sq hr]

private theorem exp_half_le_cosh (r : ℝ) : Real.exp r / 2 ≤ Real.cosh r := by
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-r)]

private theorem cosh_le_exp_abs (r : ℝ) : Real.cosh r ≤ Real.exp |r| := by
  rw [Real.cosh_eq]
  linarith [Real.exp_le_exp.mpr (le_abs_self r), Real.exp_le_exp.mpr (neg_le_abs r)]

private theorem cosh_sub_sinh_eq_exp (r : ℝ) :
    Real.cosh r - Real.sinh r = Real.exp (-r) := by
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

private theorem projection_le_time (T x y : ℝ) (hT : 0 ≤ T)
    (h : x ^ 2 + y ^ 2 + 1 = T ^ 2) : (3 * x + 4 * y) / 5 ≤ T := by
  have hsquare : (3 * x + 4 * y) ^ 2 ≤ (5 * T) ^ 2 := by
    nlinarith only [sq_nonneg (4 * x - 3 * y), h]
  by_contra! hlt
  have hproduct : 0 < (3 * x + 4 * y - 5 * T) * (3 * x + 4 * y + 5 * T) :=
    mul_pos (by linarith) (by linarith)
  nlinarith only [hproduct, hsquare]

private theorem arbitrarily_far (R : ℝ) :
    ∃ moves : List (ℝ × ℝ), transportedSum moves = (0, 0) ∧
      Real.cosh R < (endpoint moves).1 := by
  let s := |R| + 2
  have hs : 0 < s := by dsimp [s]; positivity
  let a : ℝ × ℝ := (3 * s, 0)
  let b : ℝ × ℝ := (0, 4 * s)
  let c : ℝ × ℝ := (-(3 * s), -(4 * s))
  let T := Real.cosh (4 * s) * Real.cosh (3 * s)
  let x := Real.cosh (4 * s) * Real.sinh (3 * s)
  let y := Real.sinh (4 * s)
  have ha : stepLength a = 3 * s := length_of_sq _ _ (by positivity) (by dsimp [a]; ring)
  have hb : stepLength b = 4 * s := length_of_sq _ _ (by positivity) (by dsimp [b]; ring)
  have hc : stepLength c = 5 * s := length_of_sq _ _ (by positivity) (by dsimp [c]; ring)
  have hfirst : step origin a = (Real.cosh (3 * s), Real.sinh (3 * s), 0) := by
    have ha0 : (3 : ℝ) * s ≠ 0 := by positivity
    simp only [step, ha, if_neg ha0]
    simp [origin, a, div_self ha0]
  have hsecond : step (Real.cosh (3 * s), Real.sinh (3 * s), 0) b = (T, x, y) := by
    have hb0 : (4 : ℝ) * s ≠ 0 := by positivity
    simp only [step, hb, if_neg hb0]
    simp [b, T, x, y, div_self hb0]
  have hthird : (step (T, x, y) c).1 =
      T * Real.cosh (5 * s) - ((3 * x + 4 * y) / 5) * Real.sinh (5 * s) := by
    unfold step
    rw [hc, if_neg (show (5 : ℝ) * s ≠ 0 by positivity)]
    dsimp only [c]
    field_simp [hs.ne']; ring
  have hT : 0 < T := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hLorentz : x ^ 2 + y ^ 2 + 1 = T ^ 2 := by
    have h₃ : Real.sinh (3 * s) ^ 2 = Real.cosh (3 * s) ^ 2 - 1 := by
      linarith only [Real.cosh_sq_sub_sinh_sq (3 * s)]
    have h₄ : Real.sinh (4 * s) ^ 2 = Real.cosh (4 * s) ^ 2 - 1 := by
      linarith only [Real.cosh_sq_sub_sinh_sq (4 * s)]
    dsimp [T, x, y]
    rw [mul_pow, h₃, h₄]
    ring
  have hstep : T * Real.exp (-(5 * s)) ≤ (step (T, x, y) c).1 := by
    have hprojection := projection_le_time T x y hT.le hLorentz
    have hsin : 0 ≤ Real.sinh (5 * s) := Real.sinh_nonneg_iff.mpr (by positivity)
    rw [hthird, ← cosh_sub_sinh_eq_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hprojection hsin]
  have hTlower : Real.exp (7 * s) / 4 ≤ T := by
    calc
      _ = (Real.exp (4 * s) / 2) * (Real.exp (3 * s) / 2) := by
        rw [show 7 * s = 4 * s + 3 * s by ring, Real.exp_add]
        ring
      _ ≤ T := mul_le_mul (exp_half_le_cosh _) (exp_half_le_cosh _)
        (by positivity) (Real.cosh_pos _).le
  have hlower : Real.exp (2 * s) / 4 ≤ (step (T, x, y) c).1 := by
    calc
      _ = (Real.exp (7 * s) / 4) * Real.exp (-(5 * s)) := by
        rw [show 2 * s = 7 * s + -(5 * s) by ring, Real.exp_add]
        ring
      _ ≤ T * Real.exp (-(5 * s)) := mul_le_mul_of_nonneg_right hTlower (Real.exp_pos _).le
      _ ≤ _ := hstep
  have he : 4 < Real.exp (2 * s - |R|) := by
    have habs := abs_nonneg R
    dsimp [s]
    linarith only [Real.add_one_le_exp (2 * (|R| + 2) - |R|), habs]
  have hfar : Real.cosh R < Real.exp (2 * s) / 4 := by
    calc
      Real.cosh R ≤ Real.exp |R| := cosh_le_exp_abs R
      _ < Real.exp |R| * Real.exp (2 * s - |R|) / 4 := by
        nlinarith only [mul_lt_mul_of_pos_left he (Real.exp_pos |R|)]
      _ = Real.exp (2 * s) / 4 := by
        rw [← Real.exp_add, show |R| + (2 * s - |R|) = 2 * s by ring]
  refine ⟨[a, b, c], ?_, ?_⟩
  · simp [transportedSum, a, b, c]
  · change Real.cosh R < (step (step (step origin a) b) c).1
    rw [hfirst, hsecond]
    exact lt_of_lt_of_le hfar hlower

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408739.main) := by
  rintro ⟨bound, hbound⟩
  obtain ⟨moves, hsum, hfar⟩ := arbitrarily_far (bound 0)
  have h := hbound moves
  rw [hsum] at h
  simp [stepLength] at h
  exact (not_lt_of_ge h) hfar
